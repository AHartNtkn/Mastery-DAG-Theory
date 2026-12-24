"""Offline assessment scopes and exact costs from checked C2 executions."""
from __future__ import annotations

from array import array
from bisect import bisect_left
from collections import Counter, defaultdict
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from copy import copy
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cache, lru_cache
from graphlib import CycleError, TopologicalSorter
from itertools import chain, product
from threading import Lock
from types import MappingProxyType

from ..c123 import c1, c2
from .linkage import BinaryImage, LinkedImage, Module, link

Donors = tuple[frozenset[int], frozenset[int]]


def raw_key(raw: c1.Incidence) -> c1.Incidence:
    nodes = list(dict.fromkeys(raw.entries))
    renaming = {node: i for i, node in enumerate(nodes)}
    for node in nodes:
        for target in raw.links[node]:
            if target is not None and target not in renaming:
                renaming[target] = len(nodes)
                nodes.append(target)
    canonical = c1.Incidence(
        tuple(raw.labels[node] for node in nodes),
        tuple(tuple(renaming.get(target) for target in raw.links[node]) for node in nodes),
        tuple(renaming[node] for node in raw.entries), raw.vocabulary,
    )
    return raw if raw == canonical else canonical


@dataclass(frozen=True, slots=True)
class Invocation:
    """A checked whole-factor occurrence, with an exclusive stop tick."""
    head: Hashable
    binding: Hashable
    start: int
    stop: int


class _Invocations(Sequence):
    """Store absolute invocation offsets separately from shared bindings."""

    __slots__ = ("_heads", "_bindings", "_offsets")

    def __init__(self, calls):
        self._heads = tuple(call.head for call in calls)
        self._bindings = tuple(call.binding for call in calls)
        self._offsets = array("I", (offset for call in calls
                                   for offset in (call.start, call.stop))).tobytes()

    def __len__(self):
        return len(self._bindings)

    def __iter__(self):
        offsets = iter(memoryview(self._offsets).cast("I"))
        for head, binding in zip(self._heads, self._bindings):
            yield Invocation(head, binding, next(offsets), next(offsets))

    def __getitem__(self, index):
        if isinstance(index, slice):
            return tuple(self[i] for i in range(*index.indices(len(self))))
        offsets = memoryview(self._offsets).cast("I")
        return Invocation(self._heads[index], self._bindings[index],
                          offsets[2 * index], offsets[2 * index + 1])

    def __eq__(self, other):
        return isinstance(other, (tuple, _Invocations)) and tuple(self) == tuple(other)


@dataclass(frozen=True, slots=True)
class TraceRecord:
    raw: c1.Incidence
    head: Hashable
    binding: Hashable
    replay: c2.Replay
    keys: Sequence[Hashable]
    measures: Mapping[Hashable, int]
    invocations: Sequence[Invocation]
    machine: c2.Machine
    probe_ticks: Mapping[Hashable, tuple[tuple[int, int], ...]]
    clock: int

    @property
    def ticks(self) -> int:
        return self.replay.ticks


@dataclass(frozen=True, slots=True, eq=False)
class _DirectedTable:
    table: c2.Table
    saved_hash: int

    def __hash__(self):
        return self.saved_hash

    def __eq__(self, other):
        return self is other or isinstance(other, _DirectedTable) and self.table == other.table


@dataclass(frozen=True, slots=True, eq=False)
class _Chunk(Sequence):
    """Key runs belonging to one activation, with shared nested activations."""
    ticks: int
    parts: tuple
    counts: Mapping
    invocation: Invocation | None
    root_calls: _Invocations | None = None

    def __len__(self):
        return self.ticks

    def __iter__(self):
        for part in self.parts:
            yield from (part.chunk if isinstance(part, _ChildChunk) else part)

    def __getitem__(self, index):
        if isinstance(index, slice):
            first, stop, stride = index.indices(self.ticks)
            if stride == 1:
                return tuple(self._slice(first, stop))
            return tuple(self)[index]
        if index < 0:
            index += self.ticks
        for part in self.parts:
            row = part.chunk if isinstance(part, _ChildChunk) else part
            if 0 <= index < len(row):
                return row[index]
            index -= len(row)
        raise IndexError(index)

    def _slice(self, first, stop):
        position = 0
        for part in self.parts:
            row = part.chunk if isinstance(part, _ChildChunk) else part
            end = position + len(row)
            if position >= stop:
                return
            if first < end:
                low, high = max(0, first - position), stop - position
                if isinstance(row, _Chunk):
                    yield from row._slice(low, high)
                else:
                    yield from row[low:high]
            position = end


@dataclass(frozen=True, slots=True)
class _ChildChunk:
    offset: int
    chunk: _Chunk


@dataclass(frozen=True, slots=True)
class _CaptureSummary:
    keys: _Chunk
    calls: tuple[Invocation, ...]
    visits: Mapping
    measures: Mapping


class _ProbeVisits(Mapping):
    """Store indexed probe occurrences without a Python tuple per visit."""

    def __init__(self, visits):
        self._rows = {key: array("I", chain.from_iterable(rows)).tobytes()
                      for key, rows in visits.items()}

    def __len__(self):
        return len(self._rows)

    def __iter__(self):
        return iter(self._rows)

    def __contains__(self, key):
        return key in self._rows

    def __getitem__(self, key):
        words = iter(memoryview(self._rows[key]).cast("I"))
        return tuple(zip(words, words))


class _ChunkBuilder:
    def __init__(self, first=0, cursor=0):
        self.first, self.cursor = first, cursor
        self.parts, self.run = [], []
        self.path = {}
        self.counts = Counter()
        self.measures = Counter({"loop-trips": 0})
        self.visits = defaultdict(list)
        self.calls = []

    def resume(self, pc):
        if pc in self.path:
            self.measures["loop-trips"] += 1
            while next(reversed(self.path)) != pc:
                self.path.popitem()

    def flush(self):
        if self.run:
            self.counts.update(self.run)
            self.parts.append(tuple(self.run))
            self.run.clear()

    def merge(self, child, first, cursor):
        self.flush()
        offset, probe_offset = first - self.first, cursor - self.cursor
        self.parts.append(_ChildChunk(offset, child.keys))
        self.measures.update(child.measures)
        self.calls.extend(Invocation(call.head, call.binding, call.start + offset,
                                     call.stop + offset) for call in child.calls)
        for key, visits in child.visits.items():
            self.visits[key].extend((tick + offset, probe + probe_offset) for tick, probe in visits)

    def finish(self, ticks, invocation=None, *, root=False):
        self.flush()
        calls = tuple(self.calls) if invocation is None else (*self.calls, invocation)
        keys = _Chunk(ticks, tuple(self.parts), MappingProxyType(dict(self.counts)),
                      invocation, _Invocations(calls) if root else None)
        return _CaptureSummary(keys, calls, self.visits, self.measures)


def _key_segments(record):
    """Count keys separately for each set of enclosing certified calls."""
    def visit(chunk, calls, offset):
        if (item := chunk.invocation) is not None:
            calls = (*calls, Invocation(item.head, item.binding,
                                        offset + item.start, offset + item.stop))
        if chunk.counts:
            yield calls, chunk.counts
        for part in chunk.parts:
            if isinstance(part, _ChildChunk):
                yield from visit(part.chunk, calls, offset + part.offset)

    if isinstance(record.keys, _Chunk) and record.invocations is record.keys.root_calls:
        yield from visit(record.keys, (), 0)
    else:
        cuts = sorted({0, record.ticks, *(item.start for item in record.invocations),
                       *(item.stop for item in record.invocations)})
        for first, stop in zip(cuts, cuts[1:]):
            yield (tuple(item for item in record.invocations if item.start <= first < item.stop),
                   Counter(record.keys[first:stop]))


def _distinct_keys(record):
    if not isinstance(record.keys, _Chunk):
        return set(record.keys)
    keys, seen = set(), set()
    pending = [record.keys]
    while pending:
        chunk = pending.pop()
        if chunk not in seen:
            seen.add(chunk)
            keys.update(chunk.counts)
            pending.extend(part.chunk for part in chunk.parts if isinstance(part, _ChildChunk))
    return keys


def _load_size(counts, law):
    """Measure the visits remaining in one assessment."""
    if law == "L2":
        size = Fraction()
        for count in counts.values():
            if count:
                segment = count.bit_length()
                start = 1 << (segment - 1)
                size += segment + Fraction(count - start, start)
        return size
    return sum(counts.values())


class _CaptureObserver:
    def __init__(self, checker, latch_counts):
        self.checker = checker
        self.latch_counts = latch_counts
        self.frames = [_ChunkBuilder()]
        self.sites = checker.linked.sites
        self.tables = tuple(_DirectedTable(table, hash(table))
                            for table in checker.linked.image.tables)
        self.step_keys, self.probe_keys = checker._step_keys, checker._probe_keys

    def step(self, at, pc, op, tick, probes):
        frame = self.frames[-1]
        if op == c2._CALL:
            frame.path[at] = None
            frame = _ChunkBuilder(tick, len(probes))
            self.frames.append(frame)
        elif op not in (c2._STOP, c2._RET):
            frame.path[at] = None
            frame.resume(pc)
            if self.latch_counts and pc <= at:
                frame.measures["back-edge", self.sites[at], self.sites[pc]] += 1

        if op in (c2._PROBE, c2._PROBE_LITERAL):
            _, table, row, col, response = probes[-1]
            data = table, row, col, response
            key = self.probe_keys.get(data)
            if key is None:
                key = ("probe", self.tables[table], row, col, response)
                self.probe_keys[data] = key
            frame.visits[key].append((tick - frame.first, len(probes) - frame.cursor - 1))
        else:
            key = self.step_keys.get((at, pc))
            if key is None:
                key = ("step", self.sites[at], None if op == c2._STOP else self.sites[pc])
                self.step_keys[at, pc] = key
        frame.run.append(key)

    def merge(self, child, at, first, cursor):
        frame = self.frames[-1]
        frame.path[at] = None
        frame.merge(child, first, cursor)
        frame.resume(at + 1)

    def close(self, identity, tick):
        at, entry, envelope, _, _ = identity
        frame = self.frames.pop()
        ticks = tick - frame.first
        invocation = None
        if at not in self.checker.public_sites:
            head, binding = self.checker._binding(entry, envelope)
            invocation = Invocation(head, binding, 0, ticks)
        summary = frame.finish(ticks, invocation)
        self.merge(summary, at, frame.first, frame.cursor)
        return summary


def capture(machine, raw, *, head, binding, accepts, sites=None, factors=None, clock=None,
            latch_counts=False, keep_trace=True):
    """Check linked submission and trace. The factor checker certifies whole invocations."""
    if factors is not None and type(factors) is not _FactorChecker:
        raise ValueError("factor coverage requires a linked invocation checker")
    raw = raw_key(raw)
    observer = None
    if factors is None:
        replay, invocations = machine.run(raw, trace=True), ()
    else:
        trusted = factors.machine(machine.limits)
        if machine.image.canonical_bytes != trusted.image.canonical_bytes:
            raise ValueError("machine does not match invocation checker image")
        if sites is not None and tuple(sites) != factors.linked.sites:
            raise ValueError("sites do not match checked relocation")
        machine, sites = trusted, factors.linked.sites
        if keep_trace:
            replay, invocations = factors.verify(raw, machine.limits)
        else:
            observer = _CaptureObserver(factors, latch_counts)
            replay = factors._stream(raw, machine.limits, observer)
    clock = machine._tick_limit if clock is None else clock
    if not 0 < clock <= machine._tick_limit:
        raise ValueError("task clock must fit the execution meter")
    if (replay.reason is not None or replay.submission is None or replay.ticks > clock
            or accepts(raw, replay.submission) is not True):
        raise ValueError(f"route failed checked submission in {replay.ticks} ticks: {replay.reason}")
    if observer is not None:
        summary = observer.frames[0].finish(replay.ticks, root=True)
        measures = {"ticks": replay.ticks, "cells": replay.paper, **summary.measures,
                    "probe-cells": len({key[1:4] for key in summary.visits})}
        probes = factors._probe_events
        replay = replace(replay, probes=tuple(probes.setdefault(event, event) for event in replay.probes))
        return TraceRecord(raw, head, binding, replay, summary.keys, MappingProxyType(measures),
                           summary.keys.root_calls, machine, _ProbeVisits(summary.visits), clock)
    code = machine.image.code
    if sites is None:
        namespace = machine.image.canonical_bytes
        sites = tuple((namespace, pc) for pc in range(len(code)))
    if len(sites) != len(code) or len(set(sites)) != len(sites):
        raise ValueError("every linked instruction requires a distinct stable site")
    measures = Counter({"ticks": replay.ticks, "cells": replay.paper, "loop-trips": 0})
    # Erase each closed cycle within an activation, independently of code layout.
    paths = [(None, {})]
    keys = []
    step_keys = {}
    probe_keys = {}
    probes = defaultdict(list)
    cells = set()
    tables = tuple(_DirectedTable(table, hash(table)) for table in machine.image.tables)
    probe_number = 0
    for index, event in enumerate(replay.trace):
        inst = code[event.pc]
        site = sites[event.pc]
        successor = (sites[event.next_pc]
                     if inst.op != c2.Op.STOP and event.next_pc < len(sites) else None)
        if inst.op == c2.Op.CALL:
            paths[-1][1].setdefault(event.pc, None)
            paths.append((event.pc + 1, {}))
        elif inst.op != c2.Op.STOP:
            if inst.op == c2.Op.RETURN:
                while len(paths) > 1:
                    resume, _ = paths.pop()
                    if resume == event.next_pc:
                        break
            else:
                paths[-1][1].setdefault(event.pc, None)
            path = paths[-1][1]
            if event.next_pc in path:
                measures["loop-trips"] += 1
                while next(reversed(path)) != event.next_pc:
                    path.popitem()
        if (latch_counts and inst.op not in (c2.Op.CALL, c2.Op.RETURN, c2.Op.STOP)
                and event.next_pc <= event.pc):
            measures["back-edge", site, successor] += 1
        if inst.op == c2.Op.PROBE:
            pc, table, row, col, response = replay.probes[probe_number]
            if pc != event.pc:
                raise ValueError("inconsistent C2 probe profile")
            key = probe_keys.setdefault((table, row, col, response),
                                        ("probe", tables[table], row, col, response))
            probes[key].append((index, probe_number))
            cells.add((tables[table], row, col))
            probe_number += 1
        else:
            key = step_keys.setdefault((event.pc, event.next_pc), ("step", site, successor))
        keys.append(key)
    measures["probe-cells"] = len(cells)
    if any(not 0 <= item.start < item.stop <= replay.ticks for item in invocations):
        raise ValueError("factor outside the checked execution")
    return TraceRecord(
        raw, head, binding, replay if keep_trace else replace(replay, trace=(), final_paper=None),
        tuple(keys), MappingProxyType(dict(measures)),
        invocations, machine, MappingProxyType({key: tuple(rows) for key, rows in probes.items()}),
        clock,
    )


@dataclass(frozen=True, slots=True)
class ProbeWitness:
    record: int
    tick: int
    replacement: c2.Pair | None


class _SingleProbe:
    """Replace one observation in the unchanged C2 dispatch loop."""

    def __init__(self, tables, occurrence, row, col, replacement):
        self.tables = tables
        self.occurrence = occurrence
        self.row = row
        self.col = col
        self.replacement = replacement
        self.visits = 0

    def __getitem__(self, descriptor):
        visit = self.visits
        self.visits += 1
        if visit != self.occurrence:
            return self.tables[descriptor]
        pair = (None if self.replacement is None else
                tuple(c2._SYMBOL + symbol for symbol in self.replacement))
        return self.row + c2._SYMBOL, self.col + c2._SYMBOL, 1, 1, (pair,)


def perturb(record: TraceRecord, key: Hashable, occurrence: int,
            replacement: c2.Pair | None) -> c2.Replay:
    """Replay a single response substitution, including out-of-rectangle misses."""
    _, _, row, col, original = key
    if occurrence not in {number for _, number in record.probe_ticks[key]}:
        raise ValueError("replacement must address an executed probe occurrence")
    if replacement == original or (replacement is not None and (
        len(replacement) != 2 or any(symbol not in c1.PUBLIC.labels for symbol in replacement)
    )):
        raise ValueError("replace the observed response with a different pair or miss")
    machine = copy(record.machine)
    machine._tick_limit = record.clock
    machine._tables = _SingleProbe(machine._tables, occurrence, row, col, replacement)
    return machine.run(record.raw, submission=True)


def _register_mask(operands):
    return sum(1 << register for register in {
        operand.index for operand in operands if isinstance(operand, c2.Reg)
    })


@cache
def _register_flow(code):
    data = []
    for instruction in code:
        op, operands = instruction.op, instruction.args
        if op in (c2.Op.COPY, c2.Op.READ, c2.Op.FOLLOW, c2.Op.ALLOC):
            writes, reads = operands[:1], operands[1:]
        elif op == c2.Op.PROBE:
            writes, reads = operands[-2:], operands[1:3]
        elif op == c2.Op.CALL:
            writes, reads = operands[:1], ()
        else:
            writes, reads = (), operands
        data.append((op, _register_mask(writes), _register_mask(reads)))
    return tuple(data)


@cache
def _live_register_indices(mask):
    return tuple(i for i in range(c2.DATA_WORDS) if mask & (1 << i))


def _probe_liveness(record):
    """Prove unread response components irrelevant along the unchanged suffix."""
    data = _register_flow(record.machine.image.code)
    live = 0
    masks = []
    reads_before = []
    for step in reversed(record.replay.trace):
        op, writes, reads = data[step.pc]
        if op == c2.Op.PROBE:
            first, second = record.machine.image.code[step.pc].args[-2:]
            masks.append((
                first != second and bool(live & (1 << first.index)),
                bool(live & (1 << second.index)),
            ))
        # A copy to an unread register cannot affect any execution check.
        # All other reads include operands of operations that can fault.
        if op == c2.Op.COPY and not live & writes:
            reads = 0
        live = live & ~writes | reads
        reads_before.append(_live_register_indices(live))
    return tuple(reversed(masks)), tuple(reversed(reads_before))


class _UnchangedSuffix:
    """Certify short pure counterfactuals that rejoin the baseline trace.

    A rejoin requires the same paper and every register the remaining trace
    can observe. When the earlier paper changes, matching stops.
    """

    def __init__(self, record, needed):
        self.record = record
        self.trace = record.replay.trace
        self.needed = needed
        self.code = record.machine._code
        self.tables = record.machine._tables
        self.by_site = defaultdict(list)
        self.paper_version = []
        version = 0
        for tick, event in enumerate(self.trace):
            self.by_site[version, event.pc].append(tick)
            self.paper_version.append(version)
            if event.edit is not None:
                version += 1

    def proves(self, tick, response):
        event = self.trace[tick]
        code = self.code
        regs = list(event.registers)
        first, second = code[event.pc][-2:]
        regs[first] = c2._SYMBOL + response[0]
        regs[second] = c2._SYMBOL + response[1]
        version = self.paper_version[tick]
        pc = event.next_pc
        length = len(self.trace)
        for elapsed in range(tick + 1, min(tick + 33, self.record.clock)):
            if not 0 <= pc < len(code):
                break
            possible = self.by_site.get((version, pc), ())
            pivot = bisect_left(possible, elapsed)
            for baseline in possible[max(0, pivot - 1):pivot + 2]:
                if baseline and elapsed + length - baseline <= self.record.clock:
                    state = self.trace[baseline - 1].registers
                    if all(regs[r] == state[r] for r in self.needed[baseline]):
                        return True
            op, a, b, c, d, e = code[pc]
            pc += 1
            if op == c2._COPY:
                regs[a] = regs[b]
            elif op == c2._COPY_LITERAL:
                regs[a] = b
            elif op in (c2._EQ, c2._NE, c2._EQ_LITERAL, c2._NE_LITERAL):
                right = regs[b] if op in (c2._EQ, c2._NE) else b
                left = regs[a]
                if (left >= c2._RETURN or right >= c2._RETURN
                        or (left < c2._SYMBOL) != (right < c2._SYMBOL)):
                    break
                if (left == right) == (op in (c2._EQ, c2._EQ_LITERAL)):
                    pc = c
            elif op == c2._JUMP:
                pc = a
            elif op == c2._CALL:
                if pc == len(code):
                    break
                regs[a] = c2._RETURN + pc
                pc = b
            elif op == c2._RET:
                pc = regs[a] - c2._RETURN
            elif op in (c2._PROBE, c2._PROBE_LITERAL):
                row, col = regs[b], regs[c] if op == c2._PROBE else c
                if not (c2._SYMBOL <= row < c2._RETURN and c2._SYMBOL <= col < c2._RETURN):
                    break
                origin_row, origin_col, height, width, positions = self.tables[a]
                i, j = row - origin_row, col - origin_col
                pair = positions[i * width + j] if 0 <= i < height and 0 <= j < width else None
                regs[d], regs[e] = pair or (c2._SYMBOL + c2.MISS,) * 2
            else:
                break
        return False


def _replacement_alphabet(record):
    """Represent fresh symbols up to permutations fixing the prompt and suffixes."""
    image = record.machine.image
    code = image.code
    trace = record.replay.trace
    pending = []
    for visits in record.probe_ticks.values():
        for tick, _ in visits:
            event = trace[tick]
            pending.append(event.next_pc)
            pending.extend(word - c2._RETURN for word in event.registers if word >= c2._RETURN)
    suffix = set()
    while pending:
        pc = pending.pop()
        if pc in suffix or not 0 <= pc < len(code):
            continue
        suffix.add(pc)
        op, args = code[pc].op, code[pc].args
        if op in (c2.Op.EQ, c2.Op.NE, c2.Op.JUMP, c2.Op.CALL):
            pending.append(args[-1])
        if op not in (c2.Op.JUMP, c2.Op.RETURN, c2.Op.STOP, c2.Op.FAIL):
            # Every reachable CALL creates this possible continuation.
            pending.append(pc + 1)
    named = set(record.raw.labels)
    descriptors = set()
    for pc in suffix.union(event.pc for event in trace):
        op, args = code[pc].op, code[pc].args
        named.update(arg.value for arg in args if isinstance(arg, c2.Lit))
        if op == c2.Op.PROBE:
            descriptors.add(args[0])
    for descriptor in descriptors:
        table = image.tables[descriptor]
        named.update(range(table.row_origin, table.row_origin + len(table.rows)))
        named.update(range(table.col_origin, table.col_origin + len(table.rows[0])))
        named.update(symbol for row in table.rows for pair in row if pair is not None for symbol in pair)
    alphabet = record.raw.vocabulary.labels
    # Two fresh representatives preserve equality between the response
    # components. Before each perturbation, all live symbols are fixed user
    # labels, literals or actual probe outputs. The remaining reachable code
    # cannot distinguish fresh names except by equality or where it writes them.
    return tuple(sorted(named & alphabet)) + tuple(sorted(alphabet - named)[:2])


@cache
def _probe_responses(tables):
    pairs = tuple(dict.fromkeys(pair for table in tables for row in table.rows
                                for pair in row if pair is not None))
    symbols = tuple(tuple(dict.fromkeys(pair[axis] for pair in pairs)) for axis in (0, 1))
    return pairs, symbols


class _MissCheckpoints:
    """Seek one checked baseline store to run the actual suffix of a probe."""

    def __init__(self, record):
        self.record = record
        self.machine = copy(record.machine)
        self.machine._tick_limit = record.clock
        self.journal = []
        self.checkpoints = {}
        self.labels, self.links = [], []
        self.lock = Lock()
        wanted = {visits[-1][0] for key, visits in record.probe_ticks.items() if key[-1] is not None}

        def save(pc, tick, registers, labels, links):
            self.labels, self.links = labels, links
            self.checkpoints[tick] = pc, registers, len(labels), len(self.journal)

        replay = record.machine._run(record.raw, submission=True, undo=self.journal,
                                     probe_checkpoints=dict.fromkeys(wanted, save))
        if (replay.reason is not None or replay.submission != record.replay.submission
                or replay.used != record.replay.used or replay.root != record.replay.root
                or self.checkpoints.keys() != wanted):
            raise ValueError("witness baseline differs from its checked execution")
        self.cursor = len(self.journal)

    def _seek(self, target):
        # Swapping stores the opposite value for traversal in the other direction.
        indices = (range(self.cursor, target) if self.cursor <= target else
                   range(self.cursor - 1, target - 1, -1))
        for i in indices:
            row, index, value = self.journal[i]
            self.journal[i] = row, index, row[index]
            row[index] = value
        self.cursor = target

    def replay(self, key):
        tick = self.record.probe_ticks[key][-1][0]
        pc, registers, allocated, edits = self.checkpoints[tick]
        with self.lock:
            self._seek(edits)
            state = pc, tick, registers.copy(), self.labels[:allocated], self.links[:allocated]
            undo = []
            try:
                return self.machine._run(self.record.raw, submission=True, start=state,
                                         miss_tick=tick, undo=undo)
            finally:
                for row, index, value in reversed(undo):
                    row[index] = value

    def witness(self, key):
        alternate = self.replay(key)
        if alternate.reason is not None or alternate.submission != self.record.replay.submission:
            return self.record.probe_ticks[key][-1][0], None
        return None


class _WitnessFallback:
    def __init__(self, record):
        machine = record.machine
        self.record = (record if record.replay.trace else
                       replace(record, replay=machine.run(record.raw, trace=True)))
        self.pairs, self.symbols = _probe_responses(machine.image.tables)
        self.liveness, needed = _probe_liveness(self.record)
        self.unchanged = _UnchangedSuffix(self.record, needed)
        self.alphabet = None

    def remaining_trials(self, seen, occurrences):
        if occurrences:
            if self.alphabet is None:
                self.alphabet = _replacement_alphabet(self.record)
            for pair in product(self.alphabet, repeat=2):
                if pair not in seen:
                    for visit in occurrences:
                        yield pair, visit

    def resolve(self, key, fuel):
        record, liveness = self.record, self.liveness
        original = key[-1]
        observed = (c2.MISS, c2.MISS) if original is None else original
        occurrences = tuple((tick, occurrence) for tick, occurrence in reversed(record.probe_ticks[key])
                            if any(liveness[occurrence]))
        nearby = () if original is None else (
            *((symbol, original[1]) for symbol in self.symbols[0]),
            *((original[0], symbol) for symbol in self.symbols[1]),
        )
        preferred = tuple(pair for pair in dict.fromkeys(chain((None,), nearby, self.pairs))
                          if pair != original)
        seen = {*preferred, original}
        tested = 0
        # Promptly try a variety of responses on the most recent occurrence.
        # Later attempts exhaust both response and occurrence dimensions.
        for replacement, (tick, occurrence) in chain(
            product(preferred[:24], occurrences[:1]),
            product(preferred, occurrences[1:]),
            product(preferred[24:], occurrences[:1]),
            self.remaining_trials(seen, occurrences),
        ):
            if fuel is not None and tested == fuel:
                break
            response = (c2.MISS, c2.MISS) if replacement is None else replacement
            if not any(old != new and live for old, new, live in
                       zip(observed, response, liveness[occurrence])):
                continue
            if self.unchanged.proves(tick, response):
                continue
            tested += 1
            alternate = perturb(record, key, occurrence, replacement)
            if alternate.reason is not None or alternate.submission != record.replay.submission:
                return tick, replacement
        return None


class _ProbeSearch:
    def __init__(self, record, fuel, eligibility, checkpoints, fallback):
        self.record = record
        self.fuel = fuel
        self.eligibility = eligibility
        self.checkpoints = checkpoints
        self.fallback = fallback
        machine = record.machine
        self.identity = (machine.image.canonical_bytes, record.raw,
                         record.clock, machine._paper_limit, fuel)

    def resolve(self, key):
        cache_key = self.identity, key
        if cache_key not in self.eligibility:
            answer = None
            if not self.record.replay.trace and key[-1] is not None:
                answer = self.checkpoints().witness(key)
            self.eligibility[cache_key] = answer or self.fallback().resolve(key, self.fuel)
        return self.eligibility[cache_key]


class _WitnessMap(Mapping):
    def __init__(self, record, search):
        self.record = record
        self.search = search

    def __getitem__(self, key):
        if key in self.search.record.probe_ticks and (answer := self.search.resolve(key)) is not None:
            return ProbeWitness(self.record, *answer)
        raise KeyError(key)

    def __contains__(self, key):
        return key in self.search.record.probe_ticks and self.search.resolve(key) is not None

    def __iter__(self):
        return (key for key in self.search.record.probe_ticks if key in self)

    def __len__(self):
        return sum(1 for _ in self)

    def __bool__(self):
        return next(iter(self), None) is not None


def _probe_witnesses(record, fuel, eligibility):
    search = _ProbeSearch(record, fuel, eligibility, cache(lambda: _MissCheckpoints(record)),
                          cache(lambda: _WitnessFallback(record)))
    for key in record.probe_ticks:
        if (answer := search.resolve(key)) is not None:
            yield key, answer


def aggregate(donors: Iterable[Donors]) -> Counter[Donors]:
    return Counter(donors)


def novel(donors: Donors, held: frozenset[int], eta: Fraction) -> Fraction:
    covered, practiced = donors
    if covered & held:
        return Fraction(0)
    return eta if practiced & held else Fraction(1)


def raw_ticks(donors: Iterable[Donors], held: frozenset[int], eta: Fraction) -> Fraction:
    numerator, denominator = eta.numerator, eta.denominator
    units = sum(0 if a & held else numerator if k & held else denominator for a, k in donors)
    return Fraction(units, denominator)


def aggregated_ticks(histogram: Mapping[Donors, int], held: frozenset[int],
                     eta: Fraction) -> Fraction:
    numerator, denominator = eta.numerator, eta.denominator
    units = sum(count * (0 if a & held else numerator if k & held else denominator)
                for (a, k), count in histogram.items())
    return Fraction(units, denominator)


@dataclass(frozen=True, slots=True)
class Stage:
    key: int
    head: Hashable
    full: bool
    members: tuple[int, ...]
    predicates: tuple[tuple[Hashable, int], ...]


@dataclass(frozen=True)
class FrozenPractice:
    records: Mapping[int, TraceRecord]
    stages: Mapping[int, Stage]
    histograms: Mapping
    references: Mapping[int, int]
    guard_expressions: Sequence[tuple]
    witnesses: Mapping
    dormant: Mapping

    def active_members(self, key, active):
        return active.intersection(self.stages[key].members)

    def minimal_predicates(self, key, active):
        """Pick one threshold describing the selected scope on active records."""
        stage = self.stages[key]
        if stage.full:
            return ()
        extension = self.active_members(key, active)
        predicates = (predicate
                      for other in self.stages.values()
                      if other.head == stage.head and extension == active.intersection(other.members)
                      for predicate in other.predicates)
        return (min(predicates, key=lambda pair: (len(str(pair[0])), pair[1], repr(pair[0]))),)

    def raw_donors(self, stage, record, active, *, labels=None) -> tuple[Donors, ...]:
        """Compute raw tick donors, optionally projected onto selectable labels."""
        target, current = self.stages[stage], self.records[record]
        extension = self.active_members(stage, active)
        if record not in extension:
            raise ValueError("raw donors require a live assessment entry")
        candidates = (tuple(self.stages.values()) if labels is None
                      else tuple(self.stages[label] for label in labels))
        keys = tuple(current.keys)
        covered = [set() for _ in keys]
        practiced = [set() for _ in keys]
        indices = defaultdict(list)
        for tick, key in enumerate(keys):
            indices[key].append(tick)

        @cache
        def witnesses(label):
            return self._known_keys(self.active_members(label, active))

        for donor in candidates:
            if donor.full or donor.head != target.head:
                continue
            sources = self.active_members(donor.key, active)
            if sources and sources < extension:
                if record in sources:
                    for hit in covered:
                        hit.add(donor.key)
                for key in witnesses(donor.key) & indices.keys():
                    for tick in indices[key]:
                        practiced[tick].add(donor.key)
        by_head = defaultdict(list)
        invoked = {invocation.head for invocation in current.invocations}
        for donor in candidates:
            if donor.head in invoked:
                sources = self.active_members(donor.key, active)
                if sources:
                    bindings = {self.records[source].binding for source in sources}
                    by_head[donor.head].append((donor, bindings))
        for invocation in current.invocations:
            for donor, bindings in by_head[invocation.head]:
                exact = donor.full or invocation.binding in bindings
                known = () if donor.full else witnesses(donor.key)
                for tick in range(invocation.start, invocation.stop):
                    if exact:
                        covered[tick].add(donor.key)
                    if keys[tick] in known:
                        practiced[tick].add(donor.key)
        return tuple((frozenset(a), frozenset(k)) for a, k in zip(covered, practiced))

    def _known_keys(self, sources):
        keys = set()
        for source in sources:
            keys.update(key for key in _distinct_keys(self.records[source]) if key[0] == "step")
            keys.update(self.witnesses.get(source, ()))
        return keys

    def guarded_histogram(self, stage, record, active) -> Counter[Donors]:
        """Evaluate compiled witness conditions for a concrete schedule selection."""
        @cache
        def enabled(guard):
            op, *args = self.guard_expressions[guard]
            if op == "true":
                return True
            if op == "active":
                return args[0] in active
            if op == "subset":
                small, big = (self.active_members(label, active) for label in args)
                return bool(small) and small < big
            if op == "any":
                return any(map(enabled, args))
            if op == "all":
                return all(map(enabled, args))
            if op == "not":
                return not enabled(args[0])
            raise ValueError(f"unknown guard {op}")

        result = Counter()
        for (covered, practiced), count in self.histograms[stage][record].items():
            pair = tuple(frozenset(label for label, guard in side if enabled(guard))
                         for side in (covered, practiced))
            result[pair] += count
        return result


def _scopes(records):
    by_head = defaultdict(list)
    for record_id, record in records.items():
        by_head[record.head].append(record_id)
    stages = {}
    dormant = {}
    for head, ids in by_head.items():
        full = tuple(ids)
        extensions = {full: []}
        measure_names = dict.fromkeys(chain.from_iterable(records[i].measures for i in ids))
        for measure in measure_names:
            values = tuple(records[i].measures.get(measure, 0) for i in ids)
            maximum = max(values)
            powers = range((maximum - 1).bit_length() + 1) if maximum else ()
            for bound in chain((0,), (1 << j for j in powers)):
                members = tuple(i for i, value in zip(ids, values) if value <= bound)
                extensions.setdefault(members, []).append((measure, bound))
        dormant[head] = tuple(extensions.pop((), ()))
        for members, predicates in extensions.items():
            key = len(stages)
            stages[key] = Stage(key, head, members == full, members, tuple(predicates))
    return stages, dormant


class _OfflineRows(Mapping):
    """Memoize offline rows without calculating diagnostics no consumer uses."""

    def __init__(self, keys, compute):
        self._keys = dict.fromkeys(keys)
        self._compute = cache(compute)

    def __getitem__(self, key):
        if key not in self._keys:
            raise KeyError(key)
        return self._compute(key)

    def __iter__(self):
        return iter(self._keys)

    def __len__(self):
        return len(self._keys)


class _Guards(Sequence):
    def __init__(self):
        self._expressions = [("true",)]
        self._ids = {("true",): 0}
        self._lock = Lock()

    def __getitem__(self, index):
        return self._expressions[index]

    def __len__(self):
        return len(self._expressions)

    def intern(self, expression):
        with self._lock:
            if expression not in self._ids:
                self._ids[expression] = len(self._expressions)
                self._expressions.append(expression)
            return self._ids[expression]

    def combine(self, op, ids):
        ids = tuple(sorted(set(ids)))
        if len(ids) == 1:
            return ids[0]
        return self.intern((op, *ids))

    def sources(self, ids):
        return self.combine("any", (self.intern(("active", source)) for source in ids))


def _compile_histograms(records, stages, witnesses, guards):
    by_head = defaultdict(list)
    sources_by_binding = defaultdict(list)
    for label, stage in stages.items():
        by_head[stage.head].append(stage)
        if not stage.full:
            for source in stage.members:
                sources_by_binding[label, records[source].binding].append(source)

    @cache
    def step_keys(source):
        return frozenset(_distinct_keys(records[source])) - records[source].probe_ticks.keys()

    @cache
    def key_guard(label, key):
        if key[0] == "step":
            sources = [source for source in stages[label].members if key in step_keys(source)]
        else:
            sources = [source for source in stages[label].members
                       if key in records[source].probe_ticks and key in witnesses.get(source, ())]
        return guards.sources(sources) if sources else None

    def canonical(mapping):
        return tuple(sorted((label, guards.combine("any", ids)) for label, ids in mapping.items()))

    @cache
    def embedded(source):
        counts = Counter()
        for calls, keys in _key_segments(records[source]):
            cover = defaultdict(set)
            practice = set()
            for invocation in calls:
                for donor in by_head[invocation.head]:
                    sources = (donor.members if donor.full else
                               sources_by_binding.get((donor.key, invocation.binding)))
                    if sources:
                        cover[donor.key].add(guards.sources(sources))
                    if not donor.full:
                        practice.add(donor.key)
            coverage = canonical(cover)
            for key, weight in keys.items():
                familiarity = tuple(sorted((label, guard) for label in practice
                                           if (guard := key_guard(label, key)) is not None))
                counts[coverage, familiarity, key] += weight
        return counts

    def merge(inherited, local):
        if not inherited or not local:
            return inherited or local
        result = dict(inherited)
        for label, guard in local:
            result[label] = (guards.combine("any", (result[label], guard))
                             if label in result else guard)
        return tuple(sorted(result.items()))

    def stage_rows(label):
        stage = stages[label]
        members = set(stage.members)
        siblings = tuple(
            (donor, guards.intern(("subset", donor.key, label)))
            for donor in by_head[stage.head] if not donor.full and donor.key != label
            and members.intersection(donor.members) and members.difference(donor.members)
        )
        local_pairs = {}

        def record_row(source):
            local_cover = tuple((donor.key, guard) for donor, guard in siblings
                                if source in donor.members)
            counts = Counter()
            for (cover, practice, key), weight in embedded(source).items():
                if key not in local_pairs:
                    local_pairs[key] = tuple(
                        (donor.key, guards.combine("all", (subset, guard)))
                        for donor, subset in siblings
                        if (guard := key_guard(donor.key, key)) is not None
                    )
                counts[merge(cover, local_cover), merge(practice, local_pairs[key])] += weight
            return MappingProxyType(dict(counts))

        return _OfflineRows(stage.members, record_row)

    return _OfflineRows(stages, stage_rows)


def freeze(rows: Iterable[TraceRecord], *, probe_fuel: int | None = None) -> FrozenPractice:
    """Freeze grid predicates, fixed references and guarded donor histograms.

    The default checks every distinguishable replacement. Optional probe fuel
    bounds native counterfactual replays per record and key. Only actual C2
    witnesses qualify under either setting.
    """
    if probe_fuel is not None and (type(probe_fuel) is not int or probe_fuel < 1):
        raise ValueError("probe fuel must be a positive integer or None")
    records = dict(enumerate(rows))
    stages, dormant = _scopes(records)
    needs_practice = frozenset(i for stage in stages.values() if not stage.full for i in stage.members)
    eligibility = {}

    @lru_cache(maxsize=4)
    def checkpoints(i):
        return _MissCheckpoints(records[i])

    @lru_cache(maxsize=2)
    def fallback(i):
        return _WitnessFallback(records[i])

    witnesses = _OfflineRows(sorted(needs_practice), lambda i: _WitnessMap(
        i, _ProbeSearch(records[i], probe_fuel, eligibility, lambda: checkpoints(i),
                        lambda: fallback(i))))
    guards = _Guards()
    histograms = _compile_histograms(records, stages, witnesses, guards)
    reference = {}
    for record in records.values():
        key = record.head, record.raw
        reference[key] = min(record.ticks, reference.get(key, record.ticks))
    references = {i: reference[record.head, record.raw] for i, record in records.items()}
    return FrozenPractice(
        MappingProxyType(records), MappingProxyType(stages), histograms,
        MappingProxyType(references), guards, witnesses,
        MappingProxyType(dormant),
    )


_RESULT = c2.Reg(0)
_CONTINUATION = c2.Reg(c2.DATA_WORDS - 1)
_RESULT_BIT = _register_mask((_RESULT,))
_CONTINUATION_BIT = _register_mask((_CONTINUATION,))


@dataclass(frozen=True, slots=True)
class CallContract:
    """Bind a relocatable callable body to its offline domain and result law."""

    module: Module
    accepts: Callable[[c1.Incidence, c1.Incidence], bool]


def _call_analysis(linked, contracts):
    code, sites = linked.image.code, linked.sites
    flow = _register_flow(code)
    graph = TopologicalSorter()
    regions, laws = {}, {}
    entries = [0]
    for entry in entries:
        region = regions[entry] = {}
        graph.add(entry)
        pending = [entry]
        for pc in pending:
            if pc in region:
                continue
            op, args = code[pc].op, code[pc].args
            successors = ()
            if op == c2.Op.STOP:
                if entry:
                    raise ValueError("unclosed invocation stopped")
            elif op == c2.Op.RETURN:
                if not entry or args != (_CONTINUATION,):
                    raise ValueError("unpaired return register")
            elif op == c2.Op.CALL:
                destination, target = args
                site = sites[target]
                if destination != _CONTINUATION or target == 0 or site.pc:
                    raise ValueError("invalid callable entry or continuation")
                contract = contracts.get(site.module)
                if contract is None or contract.module != linked.modules[site.module]:
                    raise ValueError("callable body differs from its contract")
                if target not in laws:
                    laws[target] = contract
                    entries.append(target)
                graph.add(entry, target)
                successors = (pc + 1,)
            elif op != c2.Op.FAIL:
                if op == c2.Op.JUMP:
                    successors = args
                elif op in (c2.Op.EQ, c2.Op.NE):
                    successors = (pc + 1, args[-1])
                else:
                    successors = (pc + 1,)
            for successor in successors:
                source, target = sites[pc], sites[successor]
                if source.module != target.module and (
                    entry or source.module not in linked.router
                    or (target.module not in linked.router and target not in linked.entry_footprints)
                    or target.module in contracts
                ):
                    raise ValueError("control escaped activation")
            region[pc] = successors
            pending.extend(successors)
    try:
        order = tuple(graph.static_order())
    except CycleError as error:
        raise ValueError("recursive call") from error

    summaries = {}
    for entry in order:
        region = regions[entry]
        writes = 0
        incoming = {}
        pending = [(entry, _RESULT_BIT, _CONTINUATION_BIT if entry else 0)]
        while pending:
            pc, data, sealed = pending.pop()
            if pc in incoming:
                old_data, old_sealed = incoming[pc]
                data, sealed = old_data & data, old_sealed & sealed
                if (data, sealed) == (old_data, old_sealed):
                    continue
            incoming[pc] = data, sealed
            op, changed, need = flow[pc]
            if op == c2.Op.CALL:
                if not data & _RESULT_BIT:
                    raise ValueError("call depends on hidden scratch")
                changed |= summaries[code[pc].args[-1]]
                data, sealed = (data & ~changed) | _RESULT_BIT, sealed & ~changed
            elif op == c2.Op.RETURN:
                if not sealed & _CONTINUATION_BIT or not data & _RESULT_BIT:
                    raise ValueError("return has no sealed continuation or result data")
            elif op == c2.Op.COPY and need & sealed:
                data, sealed = data & ~changed, sealed | changed
            else:
                if need & ~data:
                    raise ValueError("instruction depends on hidden scratch")
                data, sealed = data | changed, sealed & ~changed
            writes |= changed
            pending.extend((target, data, sealed) for target in region[pc])
        summaries[entry] = writes
    return MappingProxyType(laws)


def _snapshot(root, raw, labels, links, *, watermark=None):
    """Canonical BFS on one store, with fresh paper required on return."""
    if root < c2.NULL and watermark is None:
        order = [-root - 1]
        store_labels, store_links, empty = raw.labels, raw.links, None
        floor = -1
    else:
        floor = c2.NULL if watermark is None else watermark
        if not floor < root <= len(labels):
            raise ValueError("argument or result has a null, invalid or borrowed root")
        order = [root]
        store_labels, store_links, empty = labels, links, c2.NULL
    indices = {order[0]: 0}
    paper = empty == c2.NULL
    rows = []
    for node in order:
        row = []
        for child in store_links[node - 1 if paper else node]:
            if child == empty:
                row.append(None)
                continue
            if child <= floor:
                raise ValueError("result has a borrowed descendant")
            if child not in indices:
                indices[child] = len(order)
                order.append(child)
            row.append(indices[child])
        rows.append(tuple(row))
    graph = c1.Incidence(
        tuple(store_labels[node - 1] - c2._SYMBOL if paper else store_labels[node]
              for node in order),
        tuple(rows), (0,), raw.vocabulary,
    )
    return graph, tuple(order if paper else (-node - 1 for node in order))


@dataclass(frozen=True, slots=True)
class _CallFrame:
    start: int
    entry: int
    resume: int
    watermark: int
    envelope: int
    binding: c1.Incidence


@dataclass(frozen=True, slots=True)
class _Activation:
    ticks: int
    cells: int
    answer: c1.Incidence
    offsets: tuple[int, ...]
    probes: tuple
    chunk: _CaptureSummary | None

    def instantiate(self, labels, links, watermark):
        labels.extend([None] * self.cells)
        links.extend([None] * self.cells)
        for offset, label, row in zip(self.offsets, self.answer.labels, self.answer.links):
            labels[watermark + offset - 1] = label + c2._SYMBOL
            links[watermark + offset - 1] = [
                c2.NULL if child is None else watermark + self.offsets[child] for child in row
            ]
        return watermark + self.offsets[0]


@dataclass(frozen=True, slots=True)
class _PendingActivation:
    identity: tuple
    envelope: int
    first: int
    cursor: int
    watermark: int
    parent_watermark: int


class _CheckedRun:
    def __init__(self, raw, checker, memo, observer):
        self.raw = raw
        self.checker = checker
        self.memo = memo
        self.observer = observer
        self.tags = {}
        self.stack = []

    def enter(self, at, entry, envelope, tick, allocated, labels, links, cursor,
              tick_limit, paper_limit, parent_watermark):
        graph, nodes = _snapshot(envelope, self.raw, labels, links)
        protected = tuple(index for index, node in enumerate(nodes) if self.tags.get(node))
        identity = at, entry, graph, envelope < c2.NULL, protected
        summary = self.memo.get(identity)
        if (summary is not None and tick + summary.ticks <= tick_limit
                and allocated + summary.cells <= paper_limit):
            if self.observer is not None:
                self.observer.merge(summary.chunk, at, tick, cursor)
            return summary
        self.stack.append(_PendingActivation(identity, envelope, tick, cursor, allocated,
                                             parent_watermark))
        self.tags[envelope] = self.tags.get(envelope, 0) + 1
        return None

    def leave(self, pc, root, tick, allocated, labels, links, probes):
        if not self.stack or pc != self.stack[-1].identity[0] + 1:
            raise ValueError("return differs from the exact successor")
        activation = self.stack.pop()
        if self.tags[activation.envelope] == 1:
            del self.tags[activation.envelope]
        else:
            self.tags[activation.envelope] -= 1
        at, entry, envelope, _, _ = activation.identity
        answer, nodes = _snapshot(root, self.raw, labels, links, watermark=activation.watermark)
        if self.checker.laws[entry].accepts(envelope, answer) is not True:
            raise ValueError("invocation failed its domain or result law")
        chunk = None if self.observer is None else self.observer.close(activation.identity, tick)
        if at not in self.checker.public_sites:
            self.memo[activation.identity] = _Activation(
                tick - activation.first, allocated - activation.watermark, answer,
                tuple(node - activation.watermark for node in nodes),
                tuple(probes[activation.cursor:]), chunk,
            )
        return activation.parent_watermark


@dataclass(frozen=True, slots=True, eq=False)
class _FactorChecker:
    linked: LinkedImage
    laws: Mapping[int, CallContract]
    public_sites: frozenset[int]
    _machines: dict = field(default_factory=dict, init=False, repr=False)
    _memo: dict = field(default_factory=dict, init=False, repr=False)
    _step_keys: dict = field(default_factory=dict, init=False, repr=False)
    _probe_keys: dict = field(default_factory=dict, init=False, repr=False)
    _probe_events: dict = field(default_factory=dict, init=False, repr=False)
    _binding: Callable = field(init=False, repr=False)

    def __post_init__(self):
        from .discovery import infer_head

        image = self.linked.image

        @lru_cache(maxsize=8192)
        def binding(entry, envelope):
            extraction = infer_head(image, envelope, entry=entry, callable_entry=True)
            return extraction.head, extraction.binding(envelope)

        object.__setattr__(self, "_binding", binding)

    def machine(self, limits):
        if limits not in self._machines:
            self._machines[limits] = self.linked.machine(limits)
        return self._machines[limits]

    def clear_caches(self):
        """Release route-local activation summaries and machines after a batch."""
        self._memo.clear()
        self._binding.cache_clear()
        self._machines.clear()
        self._step_keys.clear()
        self._probe_keys.clear()
        self._probe_events.clear()

    def verify(self, raw, limits=c2.Limits(), *, collect=True):
        if not collect:
            return self._stream(raw, limits), ()
        replay = self.machine(limits).run(raw, trace=True)
        if replay.reason is not None or replay.submission is None:
            raise ValueError(f"invocation replay failed: {replay.reason}")
        if not self.laws and not replay.probes:
            return replay, ()
        labels, links, stack, checked = [], [], [], []
        tags = Counter()
        code = self.linked.image.code
        previous = (-raw.entries[0] - 1,) + (c2.NULL,) * (c2.DATA_WORDS - 1)
        for tick, event in enumerate(replay.trace):
            op, args = code[event.pc].op, code[event.pc].args
            if event.edit is not None:
                cell, slot, value = event.edit
                if stack and cell <= stack[-1].watermark:
                    raise ValueError("invocation mutated borrowed paper")
                if cell > len(labels):
                    labels.append(value)
                    links.append([c2.NULL] * c2.PAPER_SLOTS)
                elif slot is None:
                    labels[cell - 1] = value
                else:
                    links[cell - 1][slot] = value
            elif op == c2.Op.READ and tags[previous[args[1].index]]:
                raise ValueError("invocation read an envelope tag")
            elif op == c2.Op.PROBE and event.probe is None:
                raise ValueError("invocation replay encountered a probe miss")
            elif op == c2.Op.CALL:
                envelope = event.registers[_RESULT.index]
                binding, _ = _snapshot(envelope, raw, labels, links)
                stack.append(_CallFrame(tick, event.next_pc, event.pc + 1,
                                        len(labels), envelope, binding))
                tags[envelope] += 1
            elif op == c2.Op.RETURN:
                if not stack or event.next_pc != stack[-1].resume:
                    raise ValueError("return differs from the exact successor")
                frame = stack.pop()
                tags[frame.envelope] -= 1
                answer, _ = _snapshot(event.registers[_RESULT.index], raw, labels, links,
                                      watermark=frame.watermark)
                if self.laws[frame.entry].accepts(frame.binding, answer) is not True:
                    raise ValueError("invocation failed its domain or result law")
                if replay.trace[frame.start].pc not in self.public_sites:
                    head, binding = self._binding(frame.entry, frame.binding)
                    checked.append(Invocation(head, binding, frame.start, tick + 1))
            previous = event.registers
        if stack:
            raise ValueError("execution abandoned a live invocation")
        return replay, tuple(checked)

    def _stream(self, raw, limits, observer=None):
        machine = self.machine(limits)
        mode = None if observer is None else observer.latch_counts
        checked = _CheckedRun(raw, self, self._memo.setdefault(mode, {}), observer)
        try:
            replay = machine._run(raw, submission=True, profile=True, checked=checked,
                                  observe=None if observer is None else observer.step)
        except ValueError:
            # Full verification gives a C2 fault precedence over a contract fault.
            replay = machine.run(raw, submission=True)
            if replay.reason is not None:
                raise ValueError(f"invocation replay failed: {replay.reason}") from None
            raise
        if replay.reason is not None or replay.submission is None:
            raise ValueError(f"invocation replay failed: {replay.reason}")
        return replay


def checked_factors(linked, contracts: Mapping[str, CallContract], *, public_entries=()):
    """Relink verified bodies and check every dynamic activation before credit.

    Public entry sites identify the dispatch CALLs. They are checked under the
    same convention as nested calls and excluded from preparation donors.
    """
    public_entries = frozenset(public_entries)
    rebuilt = link(linked.modules.values(), entry=linked.entry,
                   local_limit=linked.local_limit,
                   entries=(entry for entry in linked.entry_footprints if entry != linked.entry),
                   router=linked.router)
    if type(linked.image) is not BinaryImage or rebuilt.image != linked.image:
        raise ValueError("invocation checker image differs after relocation")
    if any(entry not in rebuilt.addresses or entry.module in contracts
           or rebuilt.image.code[rebuilt.addresses[entry]].op != c2.Op.CALL
           for entry in public_entries):
        raise ValueError("public entries must designate uncredited outer CALL sites")
    laws = _call_analysis(rebuilt, contracts)
    return _FactorChecker(replace(rebuilt, image=linked.image), laws,
                          frozenset(rebuilt.addresses[entry] for entry in public_entries))
