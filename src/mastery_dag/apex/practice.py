"""Offline assessment scopes and exact costs from checked C2 executions."""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from copy import copy
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import chain, product
from threading import Lock
from types import MappingProxyType

from ..c123 import c1, c2

Donors = tuple[frozenset[int], frozenset[int]]


def raw_key(raw: c1.Incidence) -> c1.Incidence:
    nodes = list(dict.fromkeys(raw.entries))
    renaming = {node: i for i, node in enumerate(nodes)}
    for node in nodes:
        for target in raw.links[node]:
            if target is not None and target not in renaming:
                renaming[target] = len(nodes)
                nodes.append(target)
    return c1.Incidence(
        tuple(raw.labels[node] for node in nodes),
        tuple(tuple(renaming.get(target) for target in raw.links[node]) for node in nodes),
        tuple(renaming[node] for node in raw.entries), raw.vocabulary,
    )


@dataclass(frozen=True, slots=True)
class Invocation:
    """A checked whole-factor occurrence, with an exclusive stop tick."""
    head: Hashable
    binding: Hashable
    start: int
    stop: int


@dataclass(frozen=True, slots=True)
class Execution:
    machine: c2.Machine
    raw: c1.Incidence
    replay: c2.Replay
    sites: tuple[Hashable, ...]


@dataclass(frozen=True, slots=True)
class _FactorChecker:
    check: Callable[[Execution], Iterable[Invocation]]

    def __call__(self, execution):
        return self.check(execution)


@dataclass(frozen=True)
class TraceRecord:
    raw: c1.Incidence
    head: Hashable
    binding: Hashable
    replay: c2.Replay
    keys: tuple[Hashable, ...]
    measures: Mapping[Hashable, int]
    invocations: tuple[Invocation, ...]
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


def capture(machine, raw, *, head, binding, accepts, sites=None, factors=None, clock=None,
            latch_counts=False):
    """Check linked submission and trace. The factor checker certifies whole invocations."""
    if factors is not None and type(factors) is not _FactorChecker:
        raise ValueError("factor coverage requires a verified compiler decomposition")
    raw = raw_key(raw)
    replay = machine.run(raw, trace=True)
    clock = machine._tick_limit if clock is None else clock
    if not 0 < clock <= machine._tick_limit:
        raise ValueError("task clock must fit the execution meter")
    if (replay.reason is not None or replay.submission is None or replay.ticks > clock
            or not accepts(raw, replay.submission)):
        raise ValueError(f"route failed checked submission in {replay.ticks} ticks: {replay.reason}")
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
            key = "probe", tables[table], row, col, response
            probes[key].append((index, probe_number))
            cells.add((tables[table], row, col))
            probe_number += 1
        else:
            key = "step", site, successor
        keys.append(key)
    measures["probe-cells"] = len(cells)
    execution = Execution(machine, raw, replay, sites)
    invocations = tuple(factors(execution)) if factors is not None else ()
    if any(not 0 <= item.start < item.stop <= replay.ticks for item in invocations):
        raise ValueError("factor outside the checked execution")
    return TraceRecord(
        raw, head, binding, replay, tuple(keys), MappingProxyType(dict(measures)),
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

    Each candidate still lacking a certificate is tested by C2 from blank
    state. A rejoin requires the same paper and every register the remaining
    trace can observe. When the earlier paper changes, matching stops.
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


def _probe_witnesses(record, fuel, eligibility):
    machine = record.machine
    identity = (machine.image.canonical_bytes, record.raw)
    # The same bytes may be replayed under different acquisition meters.
    limits = record.clock, machine._paper_limit
    unknown = {}
    for key in record.probe_ticks:
        cached = eligibility.get((*identity, key), {}).get(limits, False)
        if cached is False:
            unknown[key] = record.probe_ticks[key]
        elif cached is not None:
            yield key, cached
    if not unknown:
        return
    pairs, symbols = _probe_responses(machine.image.tables)

    @cache
    def alphabet():
        return _replacement_alphabet(record)

    def remaining_trials(seen, occurrences):
        if occurrences:
            for pair in product(alphabet(), repeat=2):
                if pair not in seen:
                    for visit in occurrences:
                        yield pair, visit

    liveness, needed = _probe_liveness(record)
    unchanged = _UnchangedSuffix(record, needed)
    for key, visits in unknown.items():
        witness = None
        original = key[-1]
        observed = (c2.MISS, c2.MISS) if original is None else original
        occurrences = tuple((tick, occurrence) for tick, occurrence in reversed(visits)
                            if any(liveness[occurrence]))
        nearby = () if original is None else (
            *((symbol, original[1]) for symbol in symbols[0]),
            *((original[0], symbol) for symbol in symbols[1]),
        )
        preferred = tuple(pair for pair in dict.fromkeys(chain((None,), nearby, pairs))
                          if pair != original)
        seen = {*preferred, original}
        tested = 0
        # Promptly try a variety of responses on the most recent occurrence.
        # Later attempts exhaust both response and occurrence dimensions.
        for replacement, (tick, occurrence) in chain(
            product(preferred[:24], occurrences[:1]),
            product(preferred, occurrences[1:]),
            product(preferred[24:], occurrences[:1]),
            remaining_trials(seen, occurrences),
        ):
            if fuel is not None and tested == fuel:
                break
            response = (c2.MISS, c2.MISS) if replacement is None else replacement
            if not any(old != new and live for old, new, live in
                       zip(observed, response, liveness[occurrence])):
                continue
            if unchanged.proves(tick, response):
                continue
            tested += 1
            alternate = perturb(record, key, occurrence, replacement)
            if alternate.reason is not None or alternate.submission != record.replay.submission:
                witness = tick, replacement
                yield key, witness
                break
        eligibility.setdefault((*identity, key), {})[limits] = witness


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

    def raw_donors(self, stage, record, active, *, labels=None) -> tuple[Donors, ...]:
        """Compute raw tick donors, optionally projected onto selectable labels."""
        target, current = self.stages[stage], self.records[record]
        extension = self.active_members(stage, active)
        if record not in extension:
            raise ValueError("raw donors require a live assessment entry")
        candidates = (tuple(self.stages.values()) if labels is None
                      else tuple(self.stages[label] for label in labels))
        covered = [set() for _ in current.keys]
        practiced = [set() for _ in current.keys]
        indices = defaultdict(list)
        for tick, key in enumerate(current.keys):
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
                keys = () if donor.full else witnesses(donor.key)
                for tick in range(invocation.start, invocation.stop):
                    if exact:
                        covered[tick].add(donor.key)
                    if current.keys[tick] in keys:
                        practiced[tick].add(donor.key)
        return tuple((frozenset(a), frozenset(k)) for a, k in zip(covered, practiced))

    def _known_keys(self, sources):
        keys = set()
        for source in sources:
            keys.update(key for key in self.records[source].keys if key[0] == "step")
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
    @cache
    def prepare():
        by_head = defaultdict(list)
        sources_by_key = defaultdict(list)
        sources_by_binding = defaultdict(list)
        known_keys = {}
        for label, stage in stages.items():
            by_head[stage.head].append(stage)
            for source in stage.members:
                record = records[source]
                sources_by_binding[label, record.binding].append(source)
                if not stage.full:
                    if source not in known_keys:
                        known_keys[source] = set(record.keys).difference(record.probe_ticks).union(
                            witnesses.get(source, ())
                        )
                    for key in known_keys[source]:
                        sources_by_key[label, key].append(source)

        @cache
        def key_guard(label, key):
            sources = sources_by_key.get((label, key))
            return guards.sources(sources) if sources else None

        def canonical(mapping):
            return tuple(sorted((label, guards.combine("any", ids)) for label, ids in mapping.items()))

        embedded = {}
        for source, record in records.items():
            cover = [defaultdict(set) for _ in record.keys]
            practice = [defaultdict(set) for _ in record.keys]
            for invocation in record.invocations:
                for donor in by_head.get(invocation.head, ()):
                    sources = (donor.members if donor.full else
                               sources_by_binding.get((donor.key, invocation.binding)))
                    if sources:
                        guard = guards.sources(sources)
                        for index in range(invocation.start, invocation.stop):
                            cover[index][donor.key].add(guard)
                    if not donor.full:
                        for index in range(invocation.start, invocation.stop):
                            guard = key_guard(donor.key, record.keys[index])
                            if guard is not None:
                                practice[index][donor.key].add(guard)
            embedded[source] = Counter(
                (canonical(a), canonical(k), key) for a, k, key in zip(cover, practice, record.keys)
            )

        def merge(inherited, local):
            if not inherited or not local:
                return inherited or local
            result = dict(inherited)
            for label, guard in local:
                result[label] = (guards.combine("any", (result[label], guard))
                                 if label in result else guard)
            return tuple(sorted(result.items()))

        return by_head, key_guard, embedded, merge

    def stage_rows(label):
        by_head, key_guard, embedded, merge = prepare()
        stage = stages[label]
        members = set(stage.members)
        siblings = tuple(
            (donor, guards.intern(("subset", donor.key, label)))
            for donor in by_head[stage.head] if not donor.full and donor.key != label
            and members.intersection(donor.members) and members.difference(donor.members)
        )
        rows = {}
        local_pairs = {}
        for source in stage.members:
            local_cover = tuple((donor.key, guard) for donor, guard in siblings
                                if source in donor.members)
            counts = Counter()
            for (cover, practice, key), weight in embedded[source].items():
                if key not in local_pairs:
                    local_pairs[key] = tuple(
                        (donor.key, guards.combine("all", (subset, guard)))
                        for donor, subset in siblings
                        if (guard := key_guard(donor.key, key)) is not None
                    )
                counts[merge(cover, local_cover), merge(practice, local_pairs[key])] += weight
            rows[source] = MappingProxyType(dict(counts))
        return MappingProxyType(rows)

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
    witnesses = _OfflineRows(sorted(needs_practice), lambda i: MappingProxyType({
        key: ProbeWitness(i, tick, replacement)
        for key, (tick, replacement) in _probe_witnesses(records[i], probe_fuel, eligibility)
    }))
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


class _Tape:
    """Time-indexed paper observations reconstructed from immutable C2 edits."""

    def __init__(self, execution):
        self.raw = execution.raw
        self.trace = execution.replay.trace
        self.edits = defaultdict(list)
        for tick, event in enumerate(self.trace):
            if event.edit is not None:
                cell, slot, value = event.edit
                self.edits[cell, slot].append((tick + 1, value))

    def reg(self, boundary, register):
        if boundary:
            return self.trace[boundary - 1].registers[register]
        return -self.raw.entries[0] - 1 if register == 0 else 0

    def word(self, boundary, register, *, reverse=False):
        handle = self.reg(boundary, register)
        word = []
        seen = set()
        while handle:
            if handle in seen:
                raise ValueError("cyclic factor word")
            seen.add(handle)
            if handle < 0:
                node = -handle - 1
                label = self.raw.labels[node]
                child = self.raw.links[node][c1.NEXT]
                handle = 0 if child is None else -child - 1
            else:
                labels = self.edits[handle, None]
                label = labels[bisect_right(labels, (boundary, c2._RETURN)) - 1][1] - c2._SYMBOL
                links = self.edits.get((handle, c1.NEXT), ())
                position = bisect_right(links, (boundary, c2._RETURN))
                handle = links[position - 1][1] if position else 0
            word.append(label)
        return word[::-1] if reverse else word


def _factor_calls(execution):
    """Pair sealed transfers and discard nested calls abandoned by an early exit."""
    stack = []
    code = execution.machine.image.code
    for index, event in enumerate(execution.replay.trace):
        op = code[event.pc].op
        if op == c2.Op.CALL:
            stack.append((index, event))
        elif op == c2.Op.RETURN:
            while stack:
                start, call = stack.pop()
                if event.next_pc == call.pc + 1:
                    break
            else:
                raise ValueError("return outside a compiler invocation")
            yield start, index + 1, call


def _decimal_value(digits, notation):
    if not digits:
        raise ValueError("factor value port is empty")
    result = 0
    for symbol in digits:
        digit = notation.value((symbol,))
        if digit is None:
            raise ValueError("factor input leaves its decimal representation")
        result = 10 * result + digit
    return result


def _c123_receivers(kernel):
    return _receivers(kernel.chain.image, kernel.c123[4], (
        kernel.product.prepared, kernel.product.iterated, kernel.product.interned,
    ), kernel.notation)


def _direct_word_call(image, tag):
    from .discovery import _word_loaders, public_entries

    loaders, call = _word_loaders(image, public_entries(image)[tag])
    if len(loaders) != 2 or image.code[call].op != c2.Op.CALL:
        raise ValueError("unrecognized direct word controller")
    return call


@cache
def _division_regions(notation):
    from ..c123 import c3d

    fit = c3d.discover_division(notation)
    regions = []
    for prefix in (False, True):
        fold = fit.folds[0] if prefix else None
        pair = fit.pairs[0] if fold is None else fold.pair
        program = c3d.link_c3d(fit, prefix=prefix)
        core, = (pc for pc, role in program.routines.items() if role == "DivRem")
        wrapper_call = _direct_word_call(program.image, program.tags["DivRem"])
        code = c3d._DivisionCode()
        c3d._emit_core(code, c2.Lit(fit.codec.blank), pair, fold)
        # The first commit leaves the Sub region when it starts loading the
        # quotient advance. The emitted label marks the first column of Add.
        advance = code.labels["advance"] - 2
        if code.code[advance] != (c2.Op.COPY, (c3d._CURSOR, c3d._QUOTIENT)):
            raise ValueError("unrecognized quotient advance entry")
        regions.append((program, core, wrapper_call, (
            core + code.labels["attempt"], core + advance, core + code.labels["core/exit"],
        )))
    return tuple(regions)


@cache
def _word_receiver(image, tag, notation):
    from .discovery import infer_head

    def render(left, right):
        return c1.render_words(tag, tuple(map(notation.word, (left, right))))

    return infer_head(image, render(1, 1)), render


@cache
def _receivers(chain_image, arithmetic, product_images, notation):
    from ..c123 import c3e
    from .discovery import public_entries

    def receiver(image, tag):
        return _word_receiver(image, tag, notation)

    mode_add, _, mode_sub = c1.ADD_MODES
    roles = {
        "Add": (receiver(chain_image, mode_add.tag),),
        "Sub": (receiver(chain_image, mode_sub.tag),),
        "Mul": tuple(receiver(image, next(iter(public_entries(image)))) for image in product_images),
    }
    roles.update({role: (receiver(arithmetic, c3e.TAGS[role]),) for role in ("DivRem", "GCF")})
    return roles


def _constant_transfers(modules, target, loaders):
    from .discovery import _Code, _literal_word
    from .linkage import CodeRef

    # A plain public alias can enter the same body without a bound operand.
    jump = c2.ins(c2.Op.JUMP, target)
    for module in modules.values():
        for pc, ins in enumerate(module.code):
            if ins != jump:
                continue
            start = pc
            while start and module.code[start - 1].op in (c2.Op.ALLOC, c2.Op.LINK):
                start -= 1
            if not 0 < start < pc:
                continue
            loads = tuple(item.args for item in module.code[start:pc] if item.op == c2.Op.ALLOC)
            if not loads or any(not isinstance(symbol, c2.Lit) for _, symbol in loads):
                continue
            destination = loads[0][0]
            word = tuple(symbol.value for _, symbol in loads)
            for port, (register, _) in enumerate(loaders):
                if register != destination:
                    continue
                other = loaders[1 - port][0]
                template = _Code()
                template.emit(c2.Op.FOLLOW, other, c2.Reg(0), c1.FIELD_SLOTS[0])
                _literal_word(template, destination, c2.Reg(15), word)
                if module.code[start - 1:pc] == template.instructions():
                    yield CodeRef(module.name, pc)


def checked_c123_factors(kernel, *, linked, product_modules=(), arithmetic_module=None,
                         divisor_module=None, bound_products=(), offsets=()):
    """Check whole-factor occurrences lowered by the C3b and C3e compilers.

    The compiler-local port map is tied to the exact frozen module image.
    Checks inspect actual inputs and commits, including underflow exits.
    """
    from math import gcd
    from ..c123 import c3e
    from .discovery import _word_loaders, public_entries

    receivers = _c123_receivers(kernel)
    modules = linked.modules
    arithmetic, divisor = kernel.c123[4:6]
    products, bound, offsets = map(dict, (product_modules, bound_products, offsets))
    arithmetic_wrappers = set()
    arithmetic_calls = {}
    if arithmetic_module is not None:
        for role in ("DivRem", "GCF", "Mul"):
            pc = _direct_word_call(arithmetic, c3e.TAGS[role])
            continuation, target = arithmetic.code[pc].args
            arithmetic_calls[target] = (role, continuation)
            if role != "Mul":
                arithmetic_wrappers.add(pc + offsets.get(arithmetic_module, 0))
    product_targets = {}
    control = (c2.Op.CALL, c2.Op.EQ, c2.Op.NE, c2.Op.JUMP)
    for name, image in products.items():
        if image not in (kernel.product.prepared, kernel.product.interned, kernel.product.iterated):
            raise ValueError("product module requires the audited column compiler")
        calls = [ins.args[-1] for ins in image.code if ins.op == c2.Op.CALL]
        if len(calls) != 1:
            raise ValueError("unexpected product update convention")
        product_targets[name] = calls[0]
    bound_ports = {}
    for site, image in bound.items():
        if products.get(site.module) != image:
            raise ValueError("bound product requires the verified physical product module")
        tag_entries = public_entries(image)
        if len(tag_entries) != 1:
            raise ValueError("ambiguous product loader")
        loaders, body = _word_loaders(image, next(iter(tag_entries.values())))
        if (site.pc != offsets.get(site.module, 0) + body
                or sorted(slot for _, slot in loaders) != list(c1.FIELD_SLOTS)):
            raise ValueError("bound transfer does not enter the complete product body")
        loaders = tuple(sorted(loaders, key=lambda row: row[1]))
        for caller in _constant_transfers(modules, site, loaders):
            bound_ports[caller, site] = tuple(reg.index for reg, _ in loaders)
    checked = {**products}
    if arithmetic_module is not None:
        checked[arithmetic_module] = arithmetic
    if divisor_module is not None:
        checked[divisor_module] = divisor
    for name, image in checked.items():
        module = modules[name]
        offset = offsets.get(name, 0)
        relocated = tuple(
            c2.ins(ins.op, *ins.args[:-1], ins.args[-1] + offset) if ins.op in control else ins
            for ins in image.code
        )
        if module.code[offset:] != relocated or module.tables != image.tables:
            raise ValueError("factor code differs from its verified compiler output")

    def check(execution):
        if execution.machine.image != linked.image or execution.sites != linked.sites:
            raise ValueError("factor checker and C2 execution use different linkage")
        trace = execution.replay.trace
        tape = _Tape(execution)

        def value(boundary, register, reverse=False):
            return _decimal_value(tape.word(boundary, register, reverse=reverse), kernel.notation)

        def digits(boundary, registers):
            labels = tuple(tape.reg(boundary, r) - c2._SYMBOL for r in reversed(registers))
            return _decimal_value(labels, kernel.notation)

        def occurrence(role, start, stop, left, right, valid):
            if not valid:
                raise ValueError(f"whole {role} update failed its C2 factor check")
            return tuple(Invocation(extraction.head, extraction.binding(render(left, right)), start, stop)
                         for extraction, render in receivers[role])

        def checked_occurrences():
            for start, stop, call in _factor_calls(execution):
                site = execution.sites[call.pc]
                target = execution.sites[call.next_pc]
                address = target.pc - offsets.get(target.module, 0)
                if site.module in product_targets and address == product_targets[site.module]:
                    left, right = value(start, 3, True), value(start, 1, True)
                    yield occurrence("Add", start, stop, left, right,
                                     value(stop, 3, True) == left + right and
                                     value(stop, 1, True) == right)
                if (target.module == arithmetic_module
                        and (routine := arithmetic_calls.get(address)) is not None
                        and (site.module != target.module or site.pc not in arithmetic_wrappers)):
                    role, continuation = routine
                    if execution.machine.image.code[call.pc].args[0] != continuation:
                        raise ValueError(f"wrong continuation at the {role} invocation")
                    left, right = value(start, 1), value(start, 2)
                    out = value(stop, 1)
                    if role == "GCF":
                        yield occurrence("GCF", start, stop, left, right, out == gcd(left, right))
                    elif role == "DivRem":
                        remainder = value(stop, 2)
                        yield occurrence("DivRem", start, stop, left, right,
                                         right > 0 and 0 <= remainder < right
                                         and left == right * out + remainder)
                    else:
                        yield occurrence("Mul", start, stop, left, right, out == left * right)
                if site.module == divisor_module and site.pc - offsets.get(site.module, 0) == 50:
                    old = digits(start, (4, 5, 6))
                    yield occurrence("Sub", start, stop, old, 1,
                                     old > 0 and digits(stop, (4, 5, 6)) == old - 1)

            opened = {}
            for index, event in enumerate(trace):
                site = execution.sites[event.pc]
                pc = site.pc - offsets.get(site.module, 0)
                caller = execution.sites[trace[index - 1].pc] if index else None
                if (ports := bound_ports.get((caller, site))) is not None:
                    left, right = (value(index, reg) for reg in ports)
                    result = kernel.notation.value(execution.replay.output)
                    yield occurrence("Mul", index, len(trace), left, right, result == left * right)

                if site.module == divisor_module:
                    if pc == 19:
                        opened["list-sub"] = index
                    elif pc in (32, 33) and "list-sub" in opened:
                        start = opened.pop("list-sub")
                        left, right = digits(start, (7, 8, 9)), digits(start, (4, 5, 6))
                        borrow = tape.reg(index, 13) - c2._SYMBOL
                        committed = digits(index, (7, 8, 9))
                        yield occurrence("Sub", start, index, left, right,
                                         borrow == int(left < right)
                                         and committed == (left if borrow else left - right))

                if site.module != arithmetic_module:
                    continue
                if pc in (125, 144, 168):
                    opened[pc] = index
                if pc in (144, 149) and 125 in opened:
                    start = opened.pop(125)
                    left, right = value(start, 3, True), value(start, 2, True)
                    yield occurrence("Sub", start, index, left, right,
                                     (pc == 149 and left < right) or
                                     (pc == 144 and left >= right
                                      and value(index, 3, True) == left - right))
                if pc == 148 and 144 in opened:
                    start = opened.pop(144)
                    old = value(start, 5, True) % 10
                    yield occurrence("Add", start, index, old, 1,
                                     old < 9 and value(index, 5, True) % 10 == old + 1)
                if pc == 166 and 168 in opened:
                    start = opened.pop(168)
                    left, right = value(start, 3, True), value(start, 1, True)
                    yield occurrence("Add", start, index, left, right,
                                     value(index, 3, True) == left + right
                                     and value(index, 1, True) == right)

        return tuple(chain.from_iterable(checked_occurrences()))

    return _FactorChecker(check)


def _routine_region(image, start, code, failure_pc=None):
    """Match a lowered code region modulo relocation of its probes and exit."""
    control = (c2.Op.CALL, c2.Op.EQ, c2.Op.NE, c2.Op.JUMP)
    instructions = code.instructions()
    extent = len(instructions) if failure_pc is None else failure_pc
    if not 0 <= start <= len(image.code) - extent:
        return None
    failure = None
    for local, expected in enumerate(instructions[:extent]):
        observed = image.code[start + local]
        if observed.op != expected.op:
            return None
        if expected.op == c2.Op.PROBE:
            if (observed.args[1:] != expected.args[1:]
                    or image.tables[observed.args[0]] != code.tables[expected.args[0]]):
                return None
        elif expected.op in control:
            if observed.args[:-1] != expected.args[:-1]:
                return None
            if expected.args[-1] == failure_pc:
                if failure is not None and failure != observed.args[-1]:
                    return None
                failure = observed.args[-1]
                if start <= failure < start + extent:
                    return None
            elif observed.args[-1] != start + expected.args[-1]:
                return None
        elif observed != expected:
            return None
    return True, failure


def _arithmetic_templates(arithmetic):
    from ..c123 import c3c

    templates = []
    for role, scan, inverse in (("Add", arithmetic.add, None),
                                ("Sub", arithmetic.sub, None),
                                ("Add", arithmetic.add, arithmetic.sub)):
        code = c3c._Code()
        c3c._emit_scan(code, "factor", scan, inverse)
        exit_pc = code.mark("fail")
        code.emit(c2.Op.FAIL)
        templates.append((role, code, 0, exit_pc))
        if inverse is not None:
            templates.append(("Sub", code, code.labels["Sub"], exit_pc))
    code = c3c._Code()
    c3c._emit_multiplier(code, arithmetic.mul, arithmetic.add)
    templates.extend((role, code, code.labels[role], None) for role in ("Mul", "AddAction"))
    return tuple(templates)


def _arithmetic_region(image, target, templates):
    for role, code, offset, failure_pc in templates:
        if (match := _routine_region(image, target - offset, code, failure_pc)) is not None:
            return role, match[1]
    return None


@cache
def _round_templates(places, notation):
    from .discovery import _Code, _emit_rounded

    templates = []
    for cutoff in range(1, len(notation.digits)):
        code = _Code()
        _emit_rounded(code, "factor", places, cutoff, notation)
        exit_pc = code.mark("Add")
        code.emit(c2.Op.FAIL)
        templates.append((cutoff, code, exit_pc))
    return tuple(templates)


def _round_region(image, target, notation):
    from .discovery import NULL, R

    prefix = (c2.ins(c2.Op.COPY, R[13], R[15]), c2.ins(c2.Op.COPY, R[4], R[1]),
              c2.ins(c2.Op.COPY, R[5], R[4]))
    if image.code[target:target + len(prefix)] != prefix:
        return None
    position = target + len(prefix)
    advance = c2.ins(c2.Op.FOLLOW, R[5], R[5], c1.NEXT)
    places = 0
    while position + 1 < len(image.code):
        guard, step = image.code[position:position + 2]
        if guard.op != c2.Op.EQ or guard.args[:2] != (R[5], NULL) or step != advance:
            break
        places += 1
        position += 2
    if places == 0:
        return None
    for cutoff, template, exit_pc in _round_templates(places, notation):
        if (match := _routine_region(image, target, template, exit_pc)) is not None:
            return places, cutoff, match[1]
    return None


def _round_receiver(places, cutoff, library, notation):
    from ..c123 import c3c
    from .discovery import R, _Code, _dispatch_tag, _emit_rounded, infer_head

    tag = min(c1.PUBLIC.labels)
    code = _Code()
    _dispatch_tag(code, tag)
    code.emit(c2.Op.FOLLOW, R[1], R[0], c1.FIELD_SLOTS[0])
    code.emit(c2.Op.CALL, R[15], "round")
    code.emit(c2.Op.STOP, R[3])
    _emit_rounded(code, "round", places, cutoff, notation)
    c3c._emit_scan(code, "Add", library.add)
    code.mark("fail")
    code.emit(c2.Op.FAIL)

    def render(value):
        return c1.render_words(tag, (notation.word(value),))

    return infer_head(code.binary(), render(0)), render


@cache
def _prime_inverse(chain_layout, notation):
    from ..c123 import c3b

    return c3b.discover_prime(chain_layout, notation).inverse


@cache
def _prime_rr(notation):
    """Recover the RR decision program used to prepare C3e's finite batch filter."""
    from ..c123 import c3a
    from .discovery import infer_head

    def render(n):
        return c1.render_words(c1.PRIME_TAG, (notation.word(n),))

    search = c3a.fit_decision(((notation.word(n), c1.YES if c1._is_prime(n) else c1.NO)
                              for n in range(101)), c1.PRIME_TAG)
    layout = next(row for row in search.layouts if row.axes == "RR")
    if not c3a.verify_decision_certificate(layout):
        raise ValueError("unchecked RR filter receiver")
    return infer_head(layout.image, render(1)), render, layout.image.tables


def _filter_region(image):
    probes = tuple(pc for pc, ins in enumerate(image.code)
                   if ins.op == c2.Op.PROBE and ins.args[0] != 0)
    first, last = probes[0] - 2, probes[-1] + 1
    if image.code[last].op != c2.Op.NE or image.code[last].args[0] != c2.Reg(7):
        raise ValueError("unrecognized RR filter exit")
    return first, last


def checked_installation_factors(kernel, installation):
    """Recover the known compiler decompositions for a linked route catalogue."""
    from ..c123 import c3d
    from .discovery import R, _word_loaders, public_entries

    linked = installation.linked
    images = tuple((role, image) for role, image in zip(
        ("chain", "product", "product", "product", "arithmetic", "divisor", "filter", "mark"),
        kernel.c123,
    ))
    divisions = {program.image: (core, wrapper_call, boundaries,
                                 _word_receiver(program.image, program.tags["DivRem"], kernel.notation))
                 for program, core, wrapper_call, boundaries in _division_regions(kernel.notation)}
    prime = _prime_inverse(kernel.chain, kernel.notation)
    matches = defaultdict(list)
    division_modules = {}
    prime_modules = set()
    for module in linked.modules.values():
        for role, image in images:
            if module.code == image.code and module.tables == image.tables:
                matches[role].append((module.name, image))
        for image, regions in divisions.items():
            if module.code == image.code and module.tables == image.tables:
                division_modules[module.name] = regions
        if module.code == prime.code and module.tables == prime.tables:
            prime_modules.add(module.name)

    groups = [
        checked_c123_factors(kernel, linked=linked, arithmetic_module=name)
        for name, _ in matches["arithmetic"]
    ]
    groups.extend(checked_c123_factors(kernel, linked=linked, divisor_module=name)
                  for name, _ in matches["divisor"])
    products = dict(matches["product"])
    bounds = {}
    arithmetic = {}
    rounded = {}
    round_wrappers = set()
    templates = _arithmetic_templates(kernel.arithmetic)

    @cache
    def round_receiver(places, cutoff):
        return _round_receiver(places, cutoff, kernel.arithmetic, kernel.notation)

    for route in installation.routes.values():
        for entry, invocation in route.route.factors:
            target = route.sites[entry]
            op = route.route.image.code[invocation].op
            if op == c2.Op.JUMP and target.module in products:
                bounds[target] = products[target.module]
        image = route.route.image
        targets = {ins.args[-1] for ins in image.code if ins.op == c2.Op.CALL}
        for entry in targets:
            match = _arithmetic_region(image, entry, templates)
            if match is not None:
                role, failure = match
                arithmetic[route.sites[entry]] = (role, None if failure is None else route.sites[failure])
            elif (region := _round_region(image, entry, kernel.notation)) is not None:
                places, cutoff, callee = region
                add = _arithmetic_region(image, callee, templates)
                if add is None or add[0] != "Add":
                    raise ValueError("positional update lacks a verified Add callee")
                rounded[route.sites[entry]] = (places, cutoff, *round_receiver(places, cutoff))
        for entry in public_entries(image).values():
            loaders, call = _word_loaders(image, entry)
            if (loaders == ((R[1], c1.FIELD_SLOTS[0]),) and image.code[call].op == c2.Op.CALL
                    and route.sites[image.code[call].args[-1]] in rounded
                    and image.code[call + 1] == c2.ins(c2.Op.STOP, R[3])):
                round_wrappers.add(route.sites[call])
    if products or bounds:
        groups.append(checked_c123_factors(kernel, linked=linked, product_modules=products,
                                           bound_products=bounds))
    receivers = _c123_receivers(kernel)
    addresses = linked.addresses
    list_modules = {name for role in ("filter", "mark") for name, _ in matches[role]}
    filters = {name: _filter_region(image) for name, image in matches["filter"]}
    prime_receiver, render_prime, rr_tables = _prime_rr(kernel.notation)
    if any(image.tables[1:] != rr_tables for _, image in matches["filter"]):
        raise ValueError("RR filter does not share its verified decision tables")

    def check(execution):
        if execution.machine.image != linked.image or execution.sites != linked.sites:
            raise ValueError("factor checker and C2 execution use different linkage")
        yield from chain.from_iterable(group(execution) for group in groups)
        tape = _Tape(execution)
        trace = execution.replay.trace

        def value(boundary, register, reverse=False):
            return _decimal_value(tape.word(boundary, register, reverse=reverse), kernel.notation)

        def digits(boundary, registers):
            labels = tuple(tape.reg(boundary, r) - c2._SYMBOL for r in reversed(registers))
            return _decimal_value(labels, kernel.notation)

        def occurrence(role, start, stop, left, right, valid, *, targets=None):
            if not valid:
                raise ValueError(f"whole {role} update failed its C2 factor check")
            if targets is None:
                targets = receivers[role]
            return tuple(Invocation(root.head, root.binding(render(left, right)), start, stop)
                         for root, render in targets)

        for start, stop, call in _factor_calls(execution):
            caller = execution.sites[call.pc]
            target = execution.sites[call.next_pc]
            if target in rounded and caller not in round_wrappers:
                if execution.machine.image.code[call.pc].args[0] != R[15]:
                    raise ValueError("wrong continuation at the rounding invocation")
                places, cutoff, receiver, render = rounded[target]
                radix = len(kernel.notation.digits)
                place = radix ** places
                number = value(start, 1)
                pivot = number // (place // radix) % radix
                if value(stop, 3) != place * (number // place + (pivot >= cutoff)):
                    raise ValueError("whole rounding update failed its C2 factor check")
                yield Invocation(receiver.head, receiver.binding(render(number)), start, stop)
            if (regions := division_modules.get(target.module)) is not None:
                core, wrapper_call, _, receiver = regions
                if target.pc == core and not (caller.module == target.module and caller.pc == wrapper_call):
                    left, right = value(start, c3d._DRIVER.index), value(start, c3d._CURSOR.index)
                    quotient, remainder = value(stop, c3d._QUOTIENT.index), value(stop, c3d._REMAINDER.index)
                    yield from occurrence("DivRem", start, stop, left, right,
                                          right > 0 and remainder < right
                                          and left == quotient * right + remainder,
                                          targets=(receiver,))
            if target.module in list_modules:
                first = linked.modules[target.module].code[target.pc]
                if first.op == c2.Op.PROBE and first.args[1:3] == (c2.Reg(4), c2.Lit(0)):
                    old = digits(start, (4, 5, 6))
                    yield from occurrence("Sub", start, stop, old, 1,
                                          old > 0 and digits(stop, (4, 5, 6)) == old - 1)
            if (routine := arithmetic.get(target)) is not None:
                role, failure = routine
                if failure is not None:
                    continue  # Success and underflow share the scan exit check below.
                if role == "Mul":
                    left, right = value(start, 1), value(start, 2)
                    yield from occurrence(role, start, stop, left, right,
                                          value(stop, 3) == left * right)
                elif role == "AddAction":
                    left, right = value(start, 3, True), value(start, 4, True)
                    yield from occurrence("Add", start, stop, left, right,
                                          value(stop, 3, True) == left + right
                                          and value(stop, 4, True) == right)

        opened = {}
        for start, event in enumerate(trace):
            caller = execution.sites[event.pc]
            name, pc = caller.module, caller.pc
            if name in division_modules:
                _, _, (attempt, advance, failed), _ = division_modules[name]
                if pc in (advance, failed) and "subtract" in opened:
                    before = opened.pop("subtract")
                    l, r = (value(before, reg.index, True) for reg in (c3d._REMAINDER, c3d._PARAMETER))
                    committed = value(start, c3d._REMAINDER.index, True)
                    yield from occurrence("Sub", before, start, l, r,
                                          (pc == failed and l < r and committed == l)
                                          or (pc == advance and l >= r and committed == l - r))
                if pc == attempt and "advance" in opened:
                    before = opened.pop("advance")
                    quotient = c3d._QUOTIENT.index
                    old = value(before, quotient, True)
                    yield from occurrence("Add", before, start, old, 1,
                                          value(start, quotient, True) == old + 1)
                if pc == attempt:
                    opened["subtract"] = start
                elif pc == advance:
                    opened["advance"] = start
            if name in prime_modules:
                ins = prime.code[pc]
                if ins.op == c2.Op.PROBE and ins.args[0] == 2:
                    opened["prime"] = start
                if "prime" in opened and ins.op in (c2.Op.EQ, c2.Op.NE) and ins.args[:2] == (
                        c2.Reg(9), c2.Lit(0)):
                    selected = event.next_pc != event.pc + 1
                    last = ins.op == c2.Op.NE
                    if selected or last:
                        before = opened.pop("prime")
                        l = digits(before, (6, 7, 8))
                        r = _decimal_value((tape.reg(before, 4) - c2._SYMBOL,), kernel.notation)
                        underflow = selected and last
                        yield from occurrence("Sub", before, start + 1, l, r,
                                              underflow == (l < r)
                                              and (underflow or digits(start + 1, (6, 7, 8)) == l - r))
            if name in filters:
                first, last = filters[name]
                if pc == first:
                    opened["filter"] = start
                if pc == last:
                    before = opened.pop("filter")
                    n = digits(before, (4, 5, 6))
                    passed = event.next_pc == event.pc + 1
                    if c1._is_prime(n) != passed:
                        raise ValueError("whole Prime filter failed its C2 factor check")
                    raw = render_prime(n)
                    yield Invocation(prime_receiver.head, prime_receiver.binding(raw), before, start + 1)
            if execution.machine.image.code[event.pc].op != c2.Op.CALL:
                continue
            target = execution.sites[event.next_pc]
            routine = arithmetic.get(target)
            if routine is None or routine[1] is None:
                continue
            role, failure = routine
            left, right = (value(start, reg) for reg in (1, 2))
            expected = left + right if role == "Add" else left - right
            for tick in range(start + 1, len(trace)):
                step = trace[tick]
                if step.next_pc == addresses[failure]:
                    valid = expected < 0
                    break
                if step.next_pc == event.pc + 1:
                    valid = _decimal_value(tape.word(tick + 1, 3), kernel.notation) == expected
                    break
            else:
                raise ValueError("verified scan did not reach its complete exit")
            yield from occurrence(role, start, tick + 1, left, right, valid)

    return _FactorChecker(check)
