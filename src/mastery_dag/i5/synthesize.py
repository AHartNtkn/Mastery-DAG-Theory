"""Bounded joint search over local scripts, one-hole rows and preparation."""
from collections import defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic

from .board import (
    CORNERS, DIRECTIONS, BlankTest, CellEqTest, Exit, FrameTest, Guard,
    LitEqTest, Relation, Step, Sweep, TaskSpec, Write, _footprint,
)
from .dag import Solution, _practice_windows, lower_bound, optimal_dag
from .machine import UnresolvedWrite, _execute


@dataclass(frozen=True)
class SearchSpace:
    """Finite syntax bounds per signature, with arity tuples in syntax order.

    Without a configured alphabet, search uses the glyphs on the input and answer boards.
    Inputs-first writes sort inputs by offset and put the hole last on every visit.
    Shortest walks restrict consecutive explicit steps to shortest walks and omit
    final top-level steps. The two sweep axes give a maximum nesting depth of two.
    """
    max_writes: int = 2
    max_steps: int = 0
    max_sweeps: int = 0
    max_guards: int = 0
    max_nesting: int = 1
    allow_exits: bool = False
    guard_tests: tuple[type, ...] = (FrameTest, BlankTest, CellEqTest, LitEqTest)
    write_arities: tuple[int, ...] | tuple[tuple[int, ...], ...] = ()
    directions: tuple[str, ...] = tuple(DIRECTIONS)
    practice_lengths: tuple[int, ...] = (1,)
    inputs_first: bool = False
    shortest_walks: bool = False
    track_distinct: bool = False
    node_budget: int | None = None
    time_budget: float | None = None


@dataclass(frozen=True)
class SearchResult:
    solution: Solution | None
    tasks: tuple[TaskSpec, ...]
    exhausted: bool
    nodes: int
    distinct_solution: Solution | None = None
    distinct_tasks: tuple[TaskSpec, ...] = ()


class _BudgetReached(Exception):
    pass


class _Inconsistent(Exception):
    pass


class _Need(UnresolvedWrite):
    def __init__(self, table, query, target):
        self.table = table
        self.query = query
        self.target = target


def _add(a, b):
    return a[0] + b[0], a[1] + b[1]


def _axis(direction):
    return 0 if direction in ("N", "S") else 1


def _sites(caps):
    top, bottom, left, right = caps.window
    return tuple(product(range(top, bottom + 1), range(left, right + 1)))


def _traverse(root):
    """Yield result tuples and descend into child iterators depth first."""
    stack = [root]
    while stack:
        for item in stack[-1]:
            if isinstance(item, tuple):
                yield item
            else:
                stack.append(item)
                break
        else:
            stack.pop()


def _walk(block):
    stack = [iter(block)]
    while stack:
        for op in stack[-1]:
            yield op
            if isinstance(op, Sweep):
                stack.append(iter(op.body))
                break
            if isinstance(op, Guard):
                stack.extend((iter(op.else_block), iter(op.then_block)))
                break
        else:
            stack.pop()


def _corner(board, corner):
    return tuple((size - 1) * at_end
                 for size, at_end in zip(board.shape, CORNERS[corner]))


def _ink(board):
    return frozenset((r, c) for r, row in enumerate(board.rows)
                     for c, mark in enumerate(row) if mark is not None)


def _dependencies(cases, occupied):
    """A one-glyph change with an answer change certifies a necessary input."""
    expected = [dict(zip(case.answer_region, case.expected)) for case in cases]
    inputs = tuple(sorted(occupied))
    values = [tuple(case.board.rows[r][c] for r, c in inputs) for case in cases]
    necessary = defaultdict(set)
    for i, site in enumerate(inputs):
        groups = defaultdict(dict)
        for ink, answer in zip(values, expected):
            known = groups[ink[:i] + ink[i + 1:]]
            for target, glyph in answer.items():
                earlier = known.setdefault(target, {})
                if any(mark != ink[i] and value != glyph for mark, value in earlier.items()):
                    necessary[target].add(site)
                earlier[ink[i]] = glyph
    return necessary


def _schedules(cases, corner, caps, space, offsets, dummy, alphabet, visit, local_transfer):
    """Extend blocks with possible focus and occupancy states for each case."""
    exact = space.write_arities if space.write_arities and isinstance(space.write_arities[0], tuple) else ()
    allowed = {a for pattern in exact for a in pattern} if exact else (
        space.write_arities or tuple(dummy)
    )
    arities = tuple(a for a in dummy if a in allowed)
    limits = (space.max_writes, space.max_steps, space.max_sweeps, space.max_guards, caps.max_nodes)
    examples = {}
    for case in cases:
        givens = {(r, c): value for r, row in enumerate(case.board.rows)
                  for c, value in enumerate(row) if value is not None}
        answers = dict(zip(case.answer_region, case.expected))
        if any(p in givens and givens[p] != value for p, value in answers.items()):
            return
        if len(givens) > caps.max_ink or case.board.shape[0] * case.board.shape[1] > caps.max_area:
            return
        required = {p for p, value in answers.items() if value is not None and p not in givens}
        forbidden = {p for p, value in answers.items() if value is None}
        key = (case.board.shape, frozenset(givens), frozenset(required), frozenset(forbidden))
        if space.max_guards:
            key = case
        examples.setdefault(key, (case.board, givens, answers, required, forbidden))

    examples = tuple(examples.values())
    starts = tuple((i, _corner(board, corner), {p: {p} for p in givens})
                   for i, (board, givens, _, _, _) in enumerate(examples))
    required_cases = set(range(len(examples)))
    needs = {}
    if not space.max_guards and len(examples) == 1:
        needs = _dependencies(cases, starts[0][2])

    def deposit(states, ports):
        after = []
        holes = set()
        for i, focus, ink in states:
            board, _, _, _, forbidden = examples[i]
            sites = tuple(_add(focus, p) for p in ports)
            gaps = tuple(j for j, site in enumerate(sites) if site not in ink)
            if len(gaps) != 1 or len(ink) == caps.max_ink:
                continue
            hole = gaps[0]
            target = sites[hole]
            if target in forbidden or not board.contains(target):
                continue
            sources = set().union(*(ink[p] for p in sites if p != target))
            if not needs.get(target, set()) <= sources:
                continue
            after.append(((i, focus, {**ink, target: sources}), hole))
            holes.add(hole)
        return tuple(after), holes

    def advance(states, direction):
        delta = DIRECTIONS[direction]
        return tuple((i, moved, ink) for i, focus, ink in states
                     if examples[i][0].contains(moved := _add(focus, delta)))

    def split(states, test):
        arms = [], []
        for state in states:
            i, focus, ink = state
            board, givens, answers, _, _ = examples[i]

            def values(offset):
                site = _add(focus, offset)
                if not board.contains(site):
                    return ()
                if site not in ink:
                    return (None,)
                value = givens.get(site, answers.get(site))
                return alphabet if value is None else (value,)

            match test:
                case FrameTest(direction):
                    outcomes = (board.contains(_add(focus, DIRECTIONS[direction])),)
                case BlankTest(offset):
                    outcomes = {value is None for value in values(offset)}
                case LitEqTest(offset, literal):
                    outcomes = {value == literal for value in values(offset)}
                case CellEqTest(a, b):
                    outcomes = ({True} if a == b and values(a) else
                                {x == y for x, y in product(values(a), values(b))})
            for outcome in outcomes:
                arms[not outcome].append(state)
        return tuple(map(tuple, arms))

    def replay(block, states):
        exited = ()
        for op in block:
            match op:
                case Write(ports, _):
                    if space.inputs_first:
                        states = tuple(state for state in states
                                       if _add(state[1], ports[-1]) not in state[2])
                    possible, _ = deposit(states, ports)
                    states = tuple(state for state, _ in possible)
                case Step(direction):
                    states = advance(states, direction)
                case Guard(test, yes, no):
                    left, right = split(states, test)
                    left, left_exit = yield replay(yes, left)
                    right, right_exit = yield replay(no, right)
                    states, exited = left + right, exited + left_exit + right_exit
                case Sweep(direction, check, body):
                    states = yield sweep(states, direction, check, body)
                case Exit():
                    return (), exited + states
        return states, exited

    def sweep(states, direction, check, body, first=None):
        ended = ()
        while states:
            continuing, exited = (yield replay(body, states)) if first is None else first
            first = None
            ended += exited
            delta = DIRECTIONS[direction]
            if check:
                border = tuple(state for state in continuing
                               if not examples[state[0]][0].contains(_add(state[1], delta)))
                ended += border
            states = advance(continuing, direction)
        return ended

    def replay_sweep(states, direction, check, body, first):
        stack = [sweep(states, direction, check, body, first)]
        result = None
        while stack:
            try:
                child = stack[-1].send(result)
            except StopIteration as done:
                stack.pop()
                result = done.value
            else:
                stack.append(child)
                result = None
        return result

    tests = {
        FrameTest: lambda: map(FrameTest, DIRECTIONS),
        BlankTest: lambda: map(BlankTest, offsets),
        CellEqTest: lambda: (CellEqTest(a, b) for a, b in product(offsets, repeat=2)),
        LitEqTest: lambda: (LitEqTest(a, mark) for a, mark in product(offsets, alphabet)),
    }
    tests = tuple(test for kind in space.guard_tests for test in tests[kind]()) if space.max_guards else ()

    def extend(states, remaining, written, axes=(), branch=False, block=(), exited=(),
               walk=(), finish=None):
        if finish is None and {i for i, _, _ in states} != required_cases:
            return
        visit()
        writes, steps, sweeps, guards, nodes = remaining
        if finish is None:
            yield block, states, written
        else:
            yield from finish(block, states, exited, remaining, written)
        if not nodes or (not states and not branch):
            return
        moves = tuple(d for d in space.directions if _axis(d) not in axes)

        if steps:
            for d in moves:
                dr, dc = DIRECTIONS[d]
                path = (*walk, (dr, dc))
                if ((space.shortest_walks or local_transfer and not space.max_guards)
                        and sum(abs(sum(axis)) for axis in zip(*path)) != len(path)):
                    continue
                after = advance(states, d)
                yield extend(after, (writes, steps-1, sweeps, guards, nodes-1), written,
                             axes, branch, (*block, Step(d)), exited, path, finish)
        if writes:
            for arity in arities:
                prefix = (*written, arity)
                if exact and not any(pattern[:len(prefix)] == prefix for pattern in exact):
                    continue
                for ports in combinations(offsets, arity):
                    after, holes = deposit(states, ports)
                    if not after and not branch:
                        continue
                    if space.inputs_first:
                        orders = ((*tuple(p for p in ports if p != ports[hole]), ports[hole])
                                  for hole in (range(arity) if branch else sorted(holes)))
                    else:
                        orders = permutations(ports)
                    for order in orders:
                        feasible = tuple(state for state, hole in after
                                         if not space.inputs_first or ports[hole] == order[-1])
                        yield extend(feasible, (writes-1, steps, sweeps, guards, nodes-1),
                                     prefix, axes, branch, (*block, Write(order, dummy[arity])),
                                     exited, finish=finish)
        if sweeps and len(axes) < space.max_nesting:
            for direction in moves:
                def finish_body(body, after, stopped, left, prefix):
                    for check in (True, False):
                        moved = replay_sweep(states, direction, check, body, (after, stopped))
                        if local_transfer and not branch and not body and moved == states:
                            continue
                        yield extend(moved, left, prefix, axes, branch,
                                     (*block, Sweep(direction, check, body)), exited, finish=finish)

                yield extend(states, (writes, steps, sweeps-1, guards, nodes-1), written,
                             (*axes, _axis(direction)), True, finish=finish_body)
        if guards:
            for test in tests:
                yes, no = split(states, test)

                def finish_then(then, after, stopped, left, prefix):
                    def finish_else(otherwise, more, also_stopped, rest, arity_prefix):
                        if local_transfer and not then and not otherwise:
                            return
                        yield extend(after + more, rest, arity_prefix, axes, branch,
                                     (*block, Guard(test, then, otherwise)),
                                     exited + stopped + also_stopped, finish=finish)

                    yield extend(no, left, prefix, axes, branch or bool(exact), finish=finish_else)

                yield extend(yes, (writes, steps, sweeps, guards-1, nodes-1), written, axes,
                             branch or bool(exact), finish=finish_then)
        if axes and space.allow_exits:
            yield extend((), (writes, steps, sweeps, guards, nodes-1), written, axes,
                         bool(exact), (*block, Exit()), exited + states, finish=finish)

    for block, states, written in _traverse(extend(starts, limits, ())):
        if exact and written not in exact:
            continue
        if space.shortest_walks and block and isinstance(block[-1], Step):
            continue
        if {i for i, _, ink in states if examples[i][3] <= ink.keys()} == required_cases:
            yield block


def _partitions(sites):
    """Restricted growth strings over table identities, visiting shared ties first."""
    slots = {}

    def extend(index, arities):
        if index == len(sites):
            yield slots, arities
            return
        site = sites[index]
        arity = len(site.ports)
        for i, existing in enumerate(arities):
            if existing == arity:
                slots[id(site)] = i
                yield extend(index + 1, arities)
        slots[id(site)] = len(arities)
        yield extend(index + 1, (*arities, arity))

    yield from _traverse(extend(0, ()))


def _install(block, slots, tables):
    fixed = {}

    def installed(sequence):
        return tuple(fixed.get(id(op), op) for op in sequence)

    for op in reversed(tuple(_walk(block))):
        if isinstance(op, Write):
            fixed[id(op)] = Write(op.ports, tables[slots[id(op)]])
        elif isinstance(op, Sweep):
            fixed[id(op)] = replace(op, body=installed(op.body))
        elif isinstance(op, Guard):
            fixed[id(op)] = replace(op, then_block=installed(op.then_block),
                                   else_block=installed(op.else_block))
    return installed(block)


def _relaxed_run(block, case, corner, caps, slots, unknown):
    """Replay with all one-row retrievals and unconstrained scratch glyphs."""
    writes = []
    answers = dict(zip(case.answer_region, case.expected))

    def lookup(write, query, target):
        hole = query.index(None)
        writes.append((slots[id(write)], hole))
        glyph = answers.get(target) or unknown
        return Relation(frozenset({query[:hole] + (glyph,) + query[hole+1:]}))

    trace = _execute(block, case.board, corner, caps, lookup)
    if any(pos.shape[0] == "guard" and isinstance(pos.shape[1], (CellEqTest, LitEqTest))
           and unknown in pos.pattern[1] for pos in trace.positions):
        return None
    if trace.error:
        raise _Inconsistent
    actions = iter(writes)
    path = []
    for pos in trace.positions:
        shape = pos.shape
        key = None
        if pos.action is not None:
            key = next(actions)
            shape = ("write", key[0], shape[2], key[1])
        path.append((shape, key, pos.cold))
    return tuple(path), trace.ticks


def _preparation_bounds(paths, lengths, prices, check_budget):
    """Bound zero, one, and multiple openings using shape and table matches."""
    by_task = defaultdict(set)
    tables = defaultdict(set)
    witnesses = defaultdict(set)
    loads = defaultdict(Fraction)
    fragments = {}
    for sig, board, path in paths:
        check_budget()
        shapes = tuple(shape for shape, _, _ in path)
        by_task[sig].add(shapes)
        tables[sig].update(key[0] for _, key, _ in path if key is not None)
        actions = tuple(action for _, action, _ in path)
        for key, start, end in _practice_windows(shapes, actions, lengths):
            fragment = path[start:end]
            witnesses[key].add((sig, board))
            loads[key] = max(loads[key], 1 + sum(part[2] for part in fragment))
            fragments[key] = frozenset(part[1][0] for part in fragment if part[1] is not None)
    eligible = tuple(key for key, prompts in witnesses.items() if len(prompts) >= 2)

    profiles = []
    for sig, path in dict.fromkeys((sig, path) for sig, _, path in paths):
        check_budget()
        shapes = tuple(shape for shape, _, _ in path)
        task_facts = set().union(*(items for other, items in tables.items() if other != sig))
        coverage = {}
        for key in eligible:
            if key[0] == "action":
                coverage[key] = {i for i, (_, action, _) in enumerate(path) if action == key[1:]}
            else:
                pattern = key[1]
                coverage[key] = {j for i in range(len(path) - len(pattern) + 1)
                                 if shapes[i:i+len(pattern)] == pattern
                                 for j in range(i, i+len(pattern))}
        whole = set()
        for other, patterns in by_task.items():
            if other != sig:
                for pattern in patterns - {()}:
                    for i in range(len(path) - len(pattern) + 1):
                        if shapes[i:i+len(pattern)] == pattern:
                            whole.update(range(i, i+len(pattern)))
        profiles.append((sig, path, coverage, whole, task_facts))

    def peaks(selected):
        practice_facts = set().union(*(fragments[key] for key in selected))
        result = defaultdict(lambda: Fraction(1))
        for sig, path, coverage, whole, task_facts in profiles:
            fluent = whole.union(*(coverage[key] for key in selected))
            facts = task_facts | practice_facts
            peak = Fraction(1)
            for i, (_, action, cost) in enumerate(path):
                if i in fluent:
                    peak += prices.rho * cost
                elif action is not None and action[0] in facts:
                    peak += cost - (1 - prices.rho)
                else:
                    peak += cost
            result[sig] = max(result[sig], peak)
        return result

    yield peaks(()), (), 0
    for key in eligible:
        check_budget()
        yield peaks((key,)), (loads[key],), 1 + bool(fragments[key])
    if len(eligible) > 1:
        # Grant every match, but charge only the two cheapest openings.
        cheapest_loads = tuple(sorted(loads[key] for key in eligible)[:2])
        cheapest_breadths = sorted(1 + bool(fragments[key]) for key in eligible)[:2]
        yield peaks(eligible), cheapest_loads, sum(cheapest_breadths)


def synthesize(tasks, caps, prices, space=SearchSpace()):
    """Return exact optima within the grammar when exhausted, else incumbents."""
    tasks = tuple(tasks)
    groups = defaultdict(list)
    for task in tasks:
        groups[task.signature].append(task)
    if any(len({task.start_corner for task in group}) != 1 for group in groups.values()):
        raise ValueError("one entry corner per signature")
    if not tasks:
        raise ValueError("search needs at least one required task")
    if (any(d not in DIRECTIONS for d in space.directions)
            or min(space.max_steps, space.max_writes, space.max_sweeps, space.max_guards,
                   space.max_nesting, *space.practice_lengths) < 0
            or 0 in space.practice_lengths):
        raise ValueError("invalid search grammar")
    marks = {mark for task in tasks for case in task.cases
             for mark in (*case.expected, *(c for row in case.board.rows for c in row))
             if mark is not None}
    alphabet = tuple(sorted(marks if caps.alphabet is None else caps.alphabet))
    if not marks <= set(alphabet):
        raise ValueError("prompt or answer outside configured alphabet")
    caps = replace(caps, alphabet=frozenset(alphabet))
    unknown = "?"
    while unknown in alphabet:
        unknown += "?"
    offsets = _sites(caps)
    dummy = {k: Relation(frozenset(), k) for k in range(1, min(len(offsets), caps.k) + 1)}
    allowed = {FrameTest, BlankTest, CellEqTest, LitEqTest}
    if not set(space.guard_tests) <= allowed:
        raise ValueError("unknown guard test")
    kinds = {isinstance(spec, tuple) for spec in space.write_arities}
    if len(kinds) > 1 or any(
        a < 1 for spec in space.write_arities for a in (spec if isinstance(spec, tuple) else (spec,))
    ):
        raise ValueError("write arities must be positive and use one convention")

    best = distinct = None
    best_tasks = distinct_tasks = ()
    nodes = 0
    deadline = None if space.time_budget is None else monotonic() + space.time_budget
    area = max(h * w for task in tasks for case in task.cases
               for h, w in (case.board.shape,))
    signatures = tuple(groups)
    local_transfer = len(signatures) == 1 and not any(n > 1 for n in space.practice_lengths)
    layouts = {}

    def check_budget():
        if (space.node_budget is not None and nodes >= space.node_budget
                or deadline is not None and monotonic() >= deadline):
            raise _BudgetReached

    def visit():
        nonlocal nodes
        check_budget()
        nodes += 1

    def worth(bound):
        return (best is None or bound < best.J
                or space.track_distinct and (distinct is None or bound < distinct.J))

    @lru_cache(maxsize=1024)
    def relation(rows):
        return Relation(rows)

    cases = [(task.signature, task.start_corner, case,
              dict(zip(case.answer_region, case.expected)))
             for task in tasks for case in task.cases]

    def fit(arities, slots, skeletons, syntax, value_guards):
        rows = tuple(frozenset() for _ in arities)
        paths = []
        floors = []
        relaxed = {}
        complete = True
        for sig, corner, case, _ in cases:
            key = sig, case if sig in value_guards else (case.board.shape, _ink(case.board))
            if key not in relaxed:
                try:
                    relaxed[key] = _relaxed_run(skeletons[sig], case, corner, caps, slots, unknown)
                except _Inconsistent:
                    return
            result = relaxed[key]
            if result is None:
                complete = False
                floors.append((1, Fraction(1)))
            else:
                path, ticks = result
                paths.append((sig, case.board, path))
                floors.append((ticks, 1 + sum(pos[2] for pos in path)))
        baseline_ticks = sum(ticks for ticks, _ in floors)
        initial_peaks = {sig: Fraction(1) for sig in signatures}
        for (sig, *_), (_, cold) in zip(cases, floors):
            initial_peaks[sig] = max(initial_peaks[sig], cold)
        plans = (tuple(_preparation_bounds(tuple(dict.fromkeys(paths)), space.practice_lengths,
                                           prices, check_budget))
                 if complete else (({}, None, 0),))

        def bound(tables, elapsed, cold, facts, plans):
            storage = syntax + sum(a * len(r) for a, r in zip(arities, tables))
            if storage > caps.max_description:
                return ()
            forced = sum(value > prices.H for value in cold.values())
            root_practice = forced == len(signatures)
            breadth = len(signatures) + sum(map(len, facts.values()))
            viable = []
            for prepared, loads, practice_breadth in plans:
                peaks = [max(prepared.get(sig, 1), 1 + prices.rho * (value - 1))
                         for sig, value in cold.items()]
                if any(peak > prices.H for peak in peaks):
                    continue
                if loads is None:
                    if root_practice and not space.practice_lengths:
                        continue
                    practice_count = int(root_practice)
                    practice_breadth = practice_count
                    if root_practice:
                        peaks.append(Fraction(1))
                    covers = forced
                else:
                    practice_count = len(loads)
                    covers = max(int(bool(loads)), forced + sum(load > prices.H for load in loads))
                    practice_peaks = [1 + prices.rho * (load - 1) for load in loads]
                    if root_practice:
                        if not loads or min(loads) > prices.H:
                            continue
                        first = loads.index(min(loads))
                        practice_peaks[first] = loads[first]
                    peaks.extend(practice_peaks)
                if worth(lower_bound(prices, description=storage, ticks=baseline_ticks + elapsed,
                                     area=area, stages=len(signatures) + practice_count,
                                     covers=covers, breadth=breadth + practice_breadth, peaks=peaks)):
                    viable.append((prepared, loads, practice_breadth))
            return tuple(viable)

        def solve(tables, seen, index, elapsed, peaks, facts, plans):
            visit()
            plans = bound(tables, elapsed, peaks, facts, plans)
            if not plans:
                return
            seen = [set(keys) for keys in seen]
            facts = {sig: set(items) for sig, items in facts.items()}
            peaks = peaks.copy()
            for i in range(index, len(cases)):
                sig, corner, case, answers = cases[i]
                tick_floor, cold_floor = floors[i]

                def lookup(write, observed, coordinate):
                    if space.inputs_first and observed[-1] is not None:
                        raise _Inconsistent
                    if coordinate in answers and answers[coordinate] is None:
                        raise _Inconsistent
                    slot = slots[id(write)]
                    rows = tables[slot]
                    support = [row for row in rows if _matches(observed, row)]
                    if not support:
                        raise _Need(slot, observed, answers.get(coordinate))
                    if len(support) > 1:
                        raise _Inconsistent
                    row, = support
                    if coordinate in answers and row[observed.index(None)] != answers[coordinate]:
                        raise _Inconsistent
                    seen[slot].add(observed)
                    facts[sig].add((slot, row))
                    return relation(rows)

                try:
                    trace = _execute(skeletons[sig], case.board, corner, caps, lookup)
                except _Inconsistent:
                    return
                except _Need as request:
                    slot, query = request.table, request.query
                    if len(tables[slot]) == caps.max_table_rows:
                        return
                    peaks[sig] = max(peaks[sig], request.trace.cold, cold_floor)
                    prefix_ticks = elapsed + max(0, request.trace.ticks - tick_floor)
                    plans = bound(tables, prefix_ticks, peaks, facts, plans)
                    if not plans:
                        return
                    hole = query.index(None)
                    choices = alphabet if request.target is None else (request.target,)
                    for glyph in choices:
                        row = query[:hole] + (glyph,) + query[hole + 1:]
                        if any(_matches(old, row) for old in seen[slot]):
                            continue
                        extended = list(tables)
                        extended[slot] |= {row}
                        yield solve(tuple(extended), seen, i, elapsed, peaks, facts, plans)
                    return
                if trace.error or not case.accepts(trace.board):
                    return
                elapsed += max(0, trace.ticks - tick_floor)
                peaks[sig] = max(peaks[sig], trace.cold)
            plans = bound(tables, elapsed, peaks, facts, plans)
            if not plans:
                return
            fixed_tables = tuple(Relation(rows, arity) for rows, arity in zip(tables, arities))
            if len(set(fixed_tables)) != len(fixed_tables):
                return
            schedules = {sig: _install(block, slots, fixed_tables)
                         for sig, block in skeletons.items()}
            distinct_fit = space.track_distinct and len({
                (slot, request.index(None)) for slot, requests in enumerate(seen)
                for request in requests
            }) > 1
            candidates = (best, distinct) if distinct_fit else (best,)
            cutoff = (max(solution.J for solution in candidates)
                      if all(solution is not None for solution in candidates) else None)
            def accept(solution):
                nonlocal best, best_tasks, distinct, distinct_tasks
                if best is None or solution.J < best.J:
                    best, best_tasks = solution, tasks
                if distinct_fit and (distinct is None or solution.J < distinct.J):
                    distinct, distinct_tasks = solution, tasks

            optimal_dag(tasks, schedules, caps, prices, space.practice_lengths,
                        upper_bound=cutoff, _check_budget=visit,
                        _on_solution=accept)

        yield solve(rows, [set() for _ in rows], 0, 0, initial_peaks,
                    {sig: set() for sig in signatures}, plans)

    def joint(index, description=0):
        if description > caps.max_description or not worth(lower_bound(
            prices, description=description, ticks=len(cases),
            area=area, stages=len(signatures), breadth=len(signatures),
        )):
            return
        if index == len(signatures):
            skeletons = dict(layouts)
            ops = {sig: tuple(_walk(block)) for sig, block in skeletons.items()}
            sites = tuple(op for sequence in ops.values() for op in sequence if isinstance(op, Write))
            value_guards = {sig for sig, sequence in ops.items() if any(
                isinstance(op, Guard) and isinstance(op.test, (CellEqTest, LitEqTest))
                for op in sequence
            )}
            for slots, arities in _partitions(sites):
                visit()
                yield fit(arities, slots, skeletons, description, value_guards)
            return
        sig = signatures[index]
        group = groups[sig]
        group_cases = tuple(case for task in group for case in task.cases)
        candidates = _schedules(group_cases, group[0].start_corner, caps, space, offsets, dummy,
                                alphabet, visit, local_transfer)
        for block in candidates:
            units, _, _ = _footprint(block)
            layouts[sig] = block
            yield joint(index + 1, description + units)

    try:
        for _ in _traverse(joint(0)):
            pass
    except _BudgetReached:
        return SearchResult(best, best_tasks, False, nodes, distinct, distinct_tasks)
    return SearchResult(best, best_tasks, True, nodes, distinct, distinct_tasks)


def _matches(query, row):
    return all(mark is None or mark == glyph for mark, glyph in zip(query, row))
