"""Bounded joint search over local scripts, one-hole rows and preparation."""
from collections import defaultdict, deque
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic

from .board import (
    CORNERS, DIRECTIONS, BlankTest, CellEqTest, Exit, FrameTest, Guard,
    LitEqTest, Relation, Step, Sweep, TaskSpec, Write, _footprint,
)
from .dag import Solution, _dag_search, _practice_windows, lower_bound, verify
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


_PAUSE = object()


class _BudgetReached(Exception):
    pass


class _TrialReached(Exception):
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


def _forms(arities, steps, sweeps, guards, directions, tests, depth, exits, visit, check):
    """Order bare control trees by size, leaving ports unassigned."""
    if not directions:
        steps = sweeps = 0
    if not tests:
        guards = 0
    expansions = 0

    def blocks(w, m, s, g, moves, depth, inside):
        nonlocal expansions
        check()
        expansions += 1
        if expansions % 32 == 0:
            visit()
        if ((m or s) and not moves) or s and not depth:
            return
        if not (w or m or s or g):
            yield ()
            if inside and exits:
                yield (Exit(),)
            return
        if w:
            for tail in blocks(w-1, m, s, g, moves, depth, inside):
                yield (Write((), None), *tail)
        if m:
            for direction in moves:
                for tail in blocks(w, m-1, s, g, moves, depth, inside):
                    yield (Step(direction), *tail)
        if s and depth:
            for direction in moves:
                transverse = tuple(d for d in moves if _axis(d) != _axis(direction))
                for a, b, c, d in product(range(w+1), range(m+1), range(s), range(g+1)):
                    for body in blocks(a, b, c, d, transverse, depth-1, True):
                        for tail in blocks(w-a, m-b, s-c-1, g-d, moves, depth, inside):
                            yield (Sweep(direction, True, body), *tail)
                    if exits and d and FrameTest(direction) in tests:
                        for body in blocks(a, b, c, d-1, transverse, depth-1, False):
                            for tail in blocks(w-a, m-b, s-c-1, g-d, moves, depth, inside):
                                yield (Sweep(direction, False,
                                             (Guard(FrameTest(direction), (), (Exit(),)), *body)),
                                       *tail)
        if g and not edge_only:
            for a, b, c, d in product(range(w+1), range(m+1), range(s+1), range(g)):
                for yes in blocks(a, b, c, d, moves, depth, inside):
                    for e, f, h, i in product(range(w-a+1), range(m-b+1), range(s-c+1), range(g-d)):
                        if not (yes or e or f or h or i):
                            continue
                        for no in blocks(e, f, h, i, moves, depth, inside):
                            for tail in blocks(w-a-e, m-b-f, s-c-h, g-d-i-1, moves, depth, inside):
                                for test in tests:
                                    yield (Guard(test, yes, no), *tail)

    def counts():
        for total in range(max(arities, default=0) + steps + sweeps + guards + 1):
            for m in range(min(steps, total) + 1):
                check()
                for w in sorted_writes:
                    left = total - m - w
                    for s in range(max(0, left - guards), min(sweeps, left) + 1):
                        check()
                        yield w, m, s, left - s

    sorted_writes = sorted(arities, reverse=True)
    edge_pass = exits and any(isinstance(test, FrameTest) for test in tests)
    for w, m, s, g in counts():
        for edge_only in ((True, False) if g and s and edge_pass else (False,)):
            for block in blocks(w, m, s, g, directions, depth, False):
                visit()
                yield block, tuple(op for op in _walk(block) if isinstance(op, Write)), arities[w]


def _visits(block, board, corner):
    """Trace a control proposal with tests on initial ink."""
    focus = _corner(board, corner)
    writes = []

    def cell(offset):
        r, c = _add(focus, offset)
        if not board.contains((r, c)):
            raise _Inconsistent
        return board.rows[r][c]

    def walk(block):
        nonlocal focus
        for op in block:
            match op:
                case Write():
                    writes.append((id(op), focus))
                case Step(direction):
                    focus = _add(focus, DIRECTIONS[direction])
                    if not board.contains(focus):
                        raise _Inconsistent
                case Exit():
                    return True
                case Sweep(direction, check, body):
                    while not walk(body):
                        moved = _add(focus, DIRECTIONS[direction])
                        if not board.contains(moved):
                            if not check:
                                raise _Inconsistent
                            break
                        focus = moved
                case Guard(test, yes, no):
                    match test:
                        case FrameTest(direction):
                            outcome = board.contains(_add(focus, DIRECTIONS[direction]))
                        case BlankTest(offset):
                            outcome = cell(offset) is None
                        case LitEqTest(offset, literal):
                            outcome = cell(offset) == literal
                        case CellEqTest(a, b):
                            outcome = cell(a) == cell(b)
                    if walk(yes if outcome else no):
                        return True
        return False

    walk(block)
    return tuple(writes)


def _layouts(paths, sites, offsets, arities, visit, needs):
    """Intersect deposit and source domains, then try backward-live input selections."""
    ids = tuple(map(id, sites))
    domains = dict(zip(ids, arities))
    offset_set = frozenset(offsets)

    groups = defaultdict(list)
    for path, board, givens, answers, required in paths:
        forbidden = frozenset(p for p, v in answers.items() if v is None)
        groups[path, board.shape, frozenset(givens), required, forbidden].append((givens, answers))

    expansions = 0

    def place(holes, available):
        nonlocal expansions
        visit()
        expansions += 1
        if expansions % 64 == 0:
            yield _PAUSE
        layouts = []
        for (path, (height, width), givens, required, forbidden), rows in groups.items():
            ink = {p: p for p in givens}
            uses = []
            missing = set(required)
            for i, (site, focus) in enumerate(path):
                if len(missing) > len(path)-i:
                    return
                sources = {o: ink[p] for o in offsets if (p := _add(focus, o)) in ink}
                available[site] = available[site].intersection(sources)
                if len(available[site]) + 1 < min(domains[site]):
                    return
                if site not in holes:
                    legal = [(o, p) for o in offsets if o not in sources
                             and 0 <= (p := _add(focus, o))[0] < height
                             and 0 <= p[1] < width and p not in forbidden]
                    for o, _ in sorted(legal, key=lambda item: item[1] not in missing):
                        yield from place({**holes, site: o}, available.copy())
                    return
                p = _add(focus, holes[site])
                if (holes[site] in sources or not (0 <= p[0] < height and 0 <= p[1] < width)
                        or p in forbidden):
                    return
                ink[p] = i
                missing.discard(p)
                uses.append((site, sources, p))
            if missing:
                return
            layouts.append((uses, required, rows))
        if len(holes) != len(ids):
            return

        sources = {site: sorted(available[site]) for site in ids}

        def selections(index, ports):
            if index == len(ids):
                yield ports
                return
            site = ids[index]
            for size in domains[site]:
                for inputs in combinations(sources[site], size - 1):
                    yield from selections(index + 1, (*ports, inputs + (holes[site],)))

        for ports in selections(0, ()):
            visit()
            expansions += 1
            if expansions % 64 == 0:
                yield _PAUSE
            selected = dict(zip(ids, ports))
            templates = []
            for uses, required, rows in layouts:
                keys = [tuple(sources[o] for o in selected[site][:-1]) for site, sources, _ in uses]
                if needs:
                    dependencies = []
                    for key in keys:
                        dependencies.append(set().union(*(dependencies[v] if isinstance(v, int)
                                                          else {v} for v in key)))
                    if any(p in required and not needs.get(p, set()) <= dependencies[i]
                           for i, (_, _, p) in enumerate(uses)):
                        break
                live = {i for i, (_, _, p) in enumerate(uses) if p in required}
                for i in reversed(range(len(uses))):
                    if i in live:
                        live.update(v for v in keys[i] if isinstance(v, int))
                if len(live) != len(uses):
                    break
                templates.append((uses, keys, rows))
            else:
                calls = []
                for uses, keys, rows in templates:
                    for givens, answers in rows:
                        start = len(calls)
                        calls.extend((site, tuple(start+v if isinstance(v, int) else givens[v]
                                                  for v in key), answers.get(p))
                                     for (site, _, p), key in zip(uses, keys))
                yield selected, calls

    yield from place({}, dict.fromkeys(ids, offset_set))


def _fit_layout(calls, glyphs, visit, check, alternatives):
    """Fit fixed-hole calls by indexed ground queries and wake their dependents."""
    consumers = defaultdict(list)
    for i, (_, inputs, _) in enumerate(calls):
        if i % 64 == 0:
            check()
        for value in set(inputs):
            if isinstance(value, int):
                consumers[value].append(i)

    def solve(rows):
        remaining = [sum(isinstance(value, int) for value in inputs)
                     for _, inputs, _ in calls]
        values = {}
        queried = defaultdict(list)
        ready = [i for i, n in enumerate(remaining) if not n]

        def assign(i, value, trail):
            values[i] = value
            trail.append(i)
            for j in consumers[i]:
                remaining[j] -= calls[j][1].count(i)
                if remaining[j] == 0:
                    ready.append(j)

        updates = 0

        def search():
            nonlocal updates
            visit()
            trail = []
            entries = []
            added = []
            before = ready.copy()
            consistent = True
            while ready:
                updates += 1
                if updates % 128 == 0:
                    check()
                    yield _PAUSE
                i = ready.pop()
                site, inputs, answer = calls[i]
                key = site, tuple(values[v] if isinstance(v, int) else v for v in inputs)
                if key not in rows:
                    if answer is None:
                        queried[key].append(i)
                        entries.append(key)
                        continue
                    rows[key] = answer
                    added.append(key)
                    for j in queried[key]:
                        assign(j, answer, trail)
                value = rows[key]
                if answer is not None and value != answer:
                    consistent = False
                    break
                assign(i, value, trail)
            if consistent:
                if len(values) == len(calls):
                    yield rows.copy()
                else:
                    key = next(key for key in queried if queried[key] and key not in rows)
                    pending = queried[key]
                    for glyph in glyphs:
                        rows[key] = glyph
                        assigned = []
                        for i in pending:
                            assign(i, glyph, assigned)
                        yield from search()
                        for i in reversed(assigned):
                            del values[i]
                            for j in consumers[i]:
                                remaining[j] += calls[j][1].count(i)
                        ready.clear()
                    del rows[key]
            for key in reversed(entries):
                queried[key].pop()
            for key in added:
                del rows[key]
            for i in reversed(trail):
                del values[i]
                for j in consumers[i]:
                    remaining[j] += calls[j][1].count(i)
            ready[:] = before

        yield from search()

    hidden = {i: (site, key) for i, (site, key, answer) in enumerate(calls) if answer is None}
    if (hidden and all(all(isinstance(v, str) for v in key) for _, key in hidden.values())
            and all(all(not isinstance(v, int) or v in hidden for v in key)
                    for _, key, _ in calls)):
        profiles = {key: set() for key in hidden.values()}
        for site, key, answer in calls:
            dependencies = [(p, v) for p, v in enumerate(key) if isinstance(v, int)]
            if len(dependencies) == 1 and answer is not None:
                p, v = dependencies[0]
                profiles[hidden[v]].add((site, p, key[:p] + key[p+1:], answer))
        labels = {}
        encoding = {key: labels.setdefault(frozenset(profile), len(labels))
                    for key, profile in profiles.items()}
        if len(labels) <= len(glyphs):
            for result in solve({key: glyphs[i] for key, i in encoding.items()}):
                yield result
                if result is not _PAUSE:
                    if not alternatives:
                        return
                    break

    yield from solve({})


def _guard_tests(space, offsets, alphabet, check_budget):
    by_kind = {
        FrameTest: (FrameTest(d) for d in space.directions),
        BlankTest: (BlankTest(o) for o in offsets),
        CellEqTest: (CellEqTest(a, b) for a, b in product(offsets, repeat=2)),
        LitEqTest: (LitEqTest(o, mark) for o, mark in product(offsets, alphabet)),
    }
    tests = []
    for kind in dict.fromkeys(space.guard_tests):
        for test in by_kind[kind]:
            if len(tests) % 64 == 0:
                check_budget()
            tests.append(test)
    return tuple(tests)


def _admissible(tasks, schedules, caps, space, observed):
    """Check configured syntax and dynamic inputs-first independently of generation."""
    for block in schedules.values():
        counts = defaultdict(int)
        arities = []

        def allowed(sequence, depth):
            dr = dc = steps = 0
            for op in sequence:
                counts[type(op)] += 1
                if isinstance(op, (Step, Sweep)) and op.direction not in space.directions:
                    return False
                if isinstance(op, Step):
                    r, c = DIRECTIONS[op.direction]
                    dr, dc, steps = dr+r, dc+c, steps+1
                    if space.shortest_walks and abs(dr) + abs(dc) != steps:
                        return False
                    continue
                dr = dc = steps = 0
                if isinstance(op, Exit) and not space.allow_exits:
                    return False
                if isinstance(op, Write):
                    arities.append(len(op.ports))
                    if space.inputs_first and tuple(sorted(op.ports[:-1])) != op.ports[:-1]:
                        return False
                if isinstance(op, Sweep):
                    if depth >= space.max_nesting or not allowed(op.body, depth+1):
                        return False
                if isinstance(op, Guard):
                    if (type(op.test) not in space.guard_tests
                            or isinstance(op.test, FrameTest) and op.test.direction not in space.directions
                            or not allowed(op.then_block, depth) or not allowed(op.else_block, depth)):
                        return False
            return True

        if (space.shortest_walks and block and isinstance(block[-1], Step)
                or not allowed(block, 0)):
            return False
        limits = {Write: space.max_writes, Step: space.max_steps, Sweep: space.max_sweeps,
                  Guard: space.max_guards}
        if any(counts[kind] > bound for kind, bound in limits.items()):
            return False
        if space.write_arities:
            if isinstance(space.write_arities[0], tuple):
                if tuple(arities) not in space.write_arities:
                    return False
            elif any(a not in space.write_arities for a in arities):
                return False
    if space.inputs_first or observed is not None:
        def lookup(write, query, _):
            if space.inputs_first and query[-1] is not None:
                raise _Inconsistent
            if observed is not None:
                observed.add((write.relation, query.index(None)))
            return write.relation
        try:
            for task in tasks:
                for case in task.cases:
                    trace = _execute(schedules[task.signature], case.board, task.start_corner, caps, lookup)
                    if trace.error:
                        return False
        except _Inconsistent:
            return False
    return True


def _schedules(cases, corner, caps, space, offsets, dummy, alphabet, visit, check_budget):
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

    def unite(left, right):
        return tuple({(i, focus, frozenset((p, frozenset(sources)) for p, sources in ink.items())):
                      (i, focus, ink) for i, focus, ink in (*left, *right)}.values())

    def replay(block, states):
        exited = ()
        for op in block:
            check_budget()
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
                    states = unite(left, right)
                    exited = unite(exited, (*left_exit, *right_exit))
                case Sweep(direction, check, body):
                    states = yield sweep(states, direction, check, body)
                case Exit():
                    return (), exited + states
        return states, exited

    def sweep(states, direction, check, body, first=None):
        ended = ()
        while states:
            check_budget()
            continuing, exited = (yield replay(body, states)) if first is None else first
            first = None
            ended += exited
            delta = DIRECTIONS[direction]
            if check:
                border = tuple(state for state in continuing
                               if not examples[state[0]][0].contains(_add(state[1], delta)))
                ended += border
            states = advance(continuing, direction)
        return unite(ended, ())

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

    tests = _guard_tests(space, offsets, alphabet, check_budget) if space.max_guards else ()

    expansions = 0

    def extend(states, remaining, written, axes=(), branch=False, block=(), exited=(),
               walk=(), finish=None):
        nonlocal expansions
        if finish is None and {i for i, _, _ in states} != required_cases:
            return
        visit()
        expansions += 1
        if expansions % 128 == 0:
            yield ()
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
                if space.shortest_walks and sum(abs(sum(axis)) for axis in zip(*path)) != len(path):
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
                    check_budget()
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
                        yield extend(moved, left, prefix, axes, branch,
                                     (*block, Sweep(direction, check, body)), exited, finish=finish)

                yield extend(states, (writes, steps, sweeps-1, guards, nodes-1), written,
                             (*axes, _axis(direction)), True, finish=finish_body)
        if guards:
            for test in tests:
                yes, no = split(states, test)

                def finish_then(then, after, stopped, left, prefix):
                    def finish_else(otherwise, more, also_stopped, rest, arity_prefix):
                        yield extend(unite(after, more), rest, arity_prefix, axes, branch,
                                     (*block, Guard(test, then, otherwise)),
                                     exited + stopped + also_stopped, finish=finish)

                    yield extend(no, left, prefix, axes, branch or bool(exact), finish=finish_else)

                yield extend(yes, (writes, steps, sweeps, guards-1, nodes-1), written, axes,
                             branch or bool(exact), finish=finish_then)
        if axes and space.allow_exits:
            yield extend((), (writes, steps, sweeps, guards, nodes-1), written, axes,
                         bool(exact), (*block, Exit()), exited + states, finish=finish)

    for item in _traverse(extend(starts, limits, ())):
        if not item:
            yield _PAUSE
            continue
        block, states, written = item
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
            yield slots.copy(), arities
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
    return _rewrite(block, {id(op): Write(op.ports, tables[slots[id(op)]])
                            for op in _walk(block) if isinstance(op, Write)})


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


def _fast_blocks(group, caps, space, offsets, alphabet, dummy, visit, check_budget, alternatives):
    cases = tuple(case for task in group for case in task.cases)
    examples = []
    for case in cases:
        givens = {p: case.board.rows[p[0]][p[1]] for p in _ink(case.board)}
        answers = dict(zip(case.answer_region, case.expected))
        if any(p in answers and answers[p] != v for p, v in givens.items()):
            return
        required = frozenset(p for p, v in answers.items() if v is not None and p not in givens)
        examples.append((case.board, givens, answers, required))
    shapes = {(board.shape, frozenset(givens)) for board, givens, _, _ in examples}
    exact = space.write_arities and isinstance(space.write_arities[0], tuple)
    arities = defaultdict(list)
    if exact:
        for pattern in space.write_arities:
            if len(pattern) <= min(space.max_writes, caps.max_nodes) and set(pattern) <= dummy.keys():
                arities[len(pattern)].append(tuple((a,) for a in pattern))
    else:
        sizes = tuple(a for a in dummy if not space.write_arities or a in space.write_arities)
        for n in range(min(space.max_writes, caps.max_nodes)+1):
            if sizes or n == 0:
                arities[n].append((sizes,) * n)
    tests = _guard_tests(space, offsets, alphabet, check_budget) if space.max_guards else ()
    # Value tests can distinguish equal-occupancy boards. Frame and blank tests can reuse paths.
    corner = group[0].start_corner
    needs = _dependencies(cases, examples[0][1]) if not tests and len(shapes) == 1 else {}
    forms = _forms(arities, min(space.max_steps, caps.max_nodes),
                   min(space.max_sweeps, caps.max_nodes), min(space.max_guards, caps.max_nodes),
                   space.directions, tests, space.max_nesting, space.allow_exits, visit, check_budget)
    for count, (block, sites, patterns) in enumerate(forms, 1):
        if count % 64 == 0:
            yield _PAUSE
        if sum(1 for _ in _walk(block)) > caps.max_nodes:
            continue
        paths = []
        paths_by_board = {}
        reachable = {}
        value_tests = any(isinstance(op, Guard) and isinstance(op.test, (LitEqTest, CellEqTest))
                          for op in _walk(block))
        try:
            for board, givens, answers, required in examples:
                key = board if value_tests else (board.shape, frozenset(givens))
                if key not in paths_by_board:
                    path = _visits(block, board, corner)
                    paths_by_board[key] = path
                    reachable[key] = {_add(focus, offset) for _, focus in path for offset in offsets}
                path = paths_by_board[key]
                if len(path) < len(required) or key in reachable and not required <= reachable[key]:
                    break
                paths.append((path, board, givens, answers, required))
            else:
                for pattern in patterns:
                    for layout in _layouts(paths, sites, offsets, pattern, visit, needs):
                        if layout is _PAUSE:
                            yield _PAUSE
                            continue
                        ports, calls = layout
                        if not sites:
                            yield block
                            continue
                        # Spend a bounded trial on an ambiguous layout before trying another.
                        attempts = 0

                        def fit_visit():
                            nonlocal attempts
                            visit()
                            attempts += 1
                            if attempts > 64:
                                raise _Inconsistent

                        try:
                            for rows in _fit_layout(calls, alphabet, fit_visit, check_budget, alternatives):
                                if rows is _PAUSE:
                                    yield _PAUSE
                                    continue
                                by_site = defaultdict(set)
                                for (site, key), value in rows.items():
                                    by_site[site].add((*key, value))
                                if any(len(r) > caps.max_table_rows for r in by_site.values()):
                                    continue
                                replacements = {site: Write(p, Relation(frozenset(by_site[site]), len(p)))
                                                for site, p in ports.items()}
                                yield _rewrite(block, replacements)
                        except _Inconsistent:
                            continue
        except _Inconsistent:
            continue


def _rewrite(block, writes):
    for op in reversed(tuple(_walk(block))):
        if isinstance(op, Sweep):
            writes[id(op)] = replace(op, body=tuple(writes.get(id(child), child) for child in op.body))
        elif isinstance(op, Guard):
            writes[id(op)] = replace(
                op, then_block=tuple(writes.get(id(child), child) for child in op.then_block),
                else_block=tuple(writes.get(id(child), child) for child in op.else_block))
    return tuple(writes.get(id(op), op) for op in block)


def _shared_edits(schedules):
    """Join compatible final-hole projections across all users of the joined tables."""
    tables = dict.fromkeys(op.relation for block in schedules.values() for op in _walk(block)
                          if isinstance(op, Write))
    for left, right in combinations(tables, 2):
        if left.arity != right.arity:
            continue
        union = left.rows | right.rows
        if len({row[:-1] for row in union}) != len(union):
            continue
        shared = Relation(union, left.arity)
        yield {sig: _rewrite(block, {id(op): replace(op, relation=shared)
                                     for op in _walk(block) if isinstance(op, Write)
                                     and op.relation in (left, right)})
               for sig, block in schedules.items()}


def _negotiate(options, groups, prices, evaluate, check):
    """Propose practice openings and reassign signatures to compatible local fits."""
    profiles = {}
    opening = {}
    for sig, blocks in options.items():
        choices = []
        for block in blocks:
            if not all(isinstance(op, Write) for op in block):
                continue
            actions = frozenset(op.relation for op in block)
            loads = [Fraction(3) + Fraction(len(op.ports), 8) for op in block]
            cold = 1 + sum(loads)
            fluent = 1 + prices.rho * sum(loads)
            count = sum(len(task.cases) for task in groups[sig])
            syntax = sum(len(op.ports)+1 for op in block)
            ticks = count * (1 + sum(len(op.ports)+2+len(op.relation.rows) for op in block))
            # A fixed-hole straight-line fit visits every site on every prompt.
            # These estimates rank proposals; the global replay prices all breadth and transfer.
            breadth = max((len(op.relation.rows) for op in block), default=1)
            facts = sum(len(r.rows) for r in actions)
            cost = lower_bound(prices, description=syntax, ticks=ticks, stages=1, breadth=breadth+facts)
            choices.append((block, actions, cold, fluent, cost))
            for op, load in zip(block, loads):
                r = op.relation
                opening[r] = lower_bound(prices, description=r.arity * len(r.rows),
                                         stages=1, breadth=2*len(r.rows), peaks=(1+load,))
        profiles[sig] = choices
    if any(not choices for choices in profiles.values()):
        return

    def assignment(pool):
        selected, taught, stored = {}, set(), set()
        violations = excess = cost = 0
        for sig, choices in profiles.items():
            check()

            def rank(choice):
                _, actions, cold, fluent, base = choice
                practice = bool(actions) and actions <= pool
                peak = fluent if practice else cold
                new = actions - stored - pool
                storage = sum(r.arity * len(r.rows) for r in new)
                amount = base + prices.e * len(actions) * practice + prices.b * storage
                amount += prices.gamma * max(0, peak-prices.c)
                return peak > prices.H, max(0, peak-prices.H), amount

            choice = min(choices, key=rank)
            bad, amount, charge = rank(choice)
            block, actions, *_ = choice
            selected[sig] = block
            stored.update(actions)
            if actions <= pool:
                taught.update(actions)
            violations += bad
            excess += amount
            cost += charge
        return (violations, excess, cost + sum(opening[r] for r in taught)), selected, frozenset(taught)

    moves = tuple(dict.fromkeys(actions for choices in profiles.values()
                                for _, actions, _, _, _ in choices))
    current = assignment(frozenset())
    score = (yield from evaluate(current[1])) if not current[0][0] else None
    yield
    while True:
        check()
        rank, _, pool = current
        proposals = {pool | move for move in moves if not move <= pool}
        proposals.update(pool - {r} for r in pool)
        ordered = sorted(proposals, key=lambda proposal: tuple(sorted(r.key for r in proposal)))
        trials = sorted((assignment(proposal) for proposal in ordered), key=lambda t: t[0])
        advanced = False
        for trial in trials[:4]:
            candidate_rank, schedules, _ = trial
            if candidate_rank[0]:
                if rank[0] and candidate_rank < rank:
                    current = trial
                    advanced = True
                    break
                continue
            candidate = yield from evaluate(schedules)
            yield
            if candidate is not None and (score is None or candidate.J < score.J):
                current, score = trial, candidate
                advanced = True
                break
        if not advanced:
            if score is not None:
                for schedules in _shared_edits(score.schedules):
                    candidate = yield from evaluate(schedules)
                    yield
                    if candidate is not None and candidate.J < score.J:
                        score = candidate
            return
        yield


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
    started = monotonic()
    deadline = None if space.time_budget is None else started + space.time_budget
    trial_deadline = None if deadline is None else started + space.time_budget * 0.85
    trial_nodes = 0
    trial_limit = min(42_000, 3 * space.node_budget // 4) if space.node_budget is not None else 42_000

    def trial_check():
        check_budget()
        if trial_nodes >= trial_limit or trial_deadline is not None and monotonic() >= trial_deadline:
            raise _TrialReached

    def trial_visit():
        nonlocal trial_nodes
        trial_check()
        trial_nodes += 1
        visit()
    area = max(h * w for task in tasks for case in task.cases
               for h, w in (case.board.shape,))
    signatures = tuple(groups)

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

    def accept(solution, distinct_fit=None):
        nonlocal best, best_tasks, distinct, distinct_tasks
        observed = set() if space.track_distinct and distinct_fit is None else None
        if (not _admissible(tasks, solution.schedules, caps, space, observed)
                or not verify(tasks, solution, caps, prices, space.practice_lengths)):
            return False
        if observed is not None:
            distinct_fit = len(observed) > 1
        if best is None or (solution.J, not solution.exact) < (best.J, not best.exact):
            best, best_tasks = solution, tasks
        if space.track_distinct and distinct_fit and (
            distinct is None or (solution.J, not solution.exact) < (distinct.J, not distinct.exact)
        ):
            distinct, distinct_tasks = solution, tasks
        return True

    fast_scores = {}

    def evaluate_fast(schedules):
        trial_check()
        key = tuple(schedules[sig] for sig in signatures)
        if key not in fast_scores:
            fast_scores[key] = yield from _dag_search(
                tasks, schedules, caps, prices, space.practice_lengths,
                _check_budget=trial_visit, _on_solution=accept,
            )
        return fast_scores[key]

    def fast():
        if not (space.max_steps or space.max_writes or space.max_sweeps or space.max_guards):
            return
        alternatives = len(signatures) > 1
        if (space.max_steps > 24 or min(caps.max_nodes, space.max_writes + space.max_steps
                                       + space.max_sweeps + space.max_guards) > 96):
            return
        if not alternatives:
            sig, = signatures
            for block in _fast_blocks(groups[sig], caps, space, offsets, alphabet, dummy,
                                      trial_visit, trial_check, False):
                if block is _PAUSE:
                    yield
                    continue
                yield from evaluate_fast({sig: block})
                yield
                if best is not None:
                    break
            return

        # Commit no table partition before fitting each signature on its own prompt stream.
        # Visit one proposal per signature before exploring alternatives for any signature.
        streams = {sig: _fast_blocks(group, caps, space, offsets, alphabet, dummy,
                                     trial_visit, trial_check, True) for sig, group in groups.items()}
        options = {sig: [] for sig in signatures}
        for sig, stream in streams.items():
            for block in stream:
                if block is not _PAUSE:
                    options[sig].append(block)
                    break
                yield
            else:
                return
        yield from evaluate_fast({sig: blocks[0] for sig, blocks in options.items()})
        yield
        for sig, stream in streams.items():
            unique = {frozenset(op.relation for op in _walk(options[sig][0])
                                if isinstance(op, Write))}
            for block in stream:
                if block is _PAUSE:
                    yield
                    continue
                key = frozenset(op.relation for op in _walk(block) if isinstance(op, Write))
                if key not in unique:
                    unique.add(key)
                    options[sig].append(block)
                if len(unique) >= 32:
                    break
            yield
        yield from _negotiate(options, groups, prices, evaluate_fast, trial_check)

    @lru_cache(maxsize=1024)
    def relation(rows):
        return Relation(rows)

    @lru_cache(maxsize=1024)
    def projection(rows, hole):
        indexed = {}
        for row in rows:
            query = (*row[:hole], None, *row[hole+1:])
            indexed[query] = () if query in indexed else row
        return indexed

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
                    row = projection(rows, observed.index(None)).get(observed)
                    if row is None:
                        raise _Need(slot, observed, answers.get(coordinate))
                    if not row:
                        raise _Inconsistent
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
                        if any((*row[:h], None, *row[h+1:]) in seen[slot]
                               for h in range(len(row))):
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
            for _ in _dag_search(tasks, schedules, caps, prices, space.practice_lengths,
                                 upper_bound=cutoff, _check_budget=visit, _exhaustive=True,
                                 _on_solution=lambda solution: accept(solution, distinct_fit)):
                yield _PAUSE


        yield solve(rows, [set() for _ in rows], 0, 0, initial_peaks,
                    {sig: set() for sig in signatures}, plans)

    def joint(index, scheduled=(), description=0):
        if description > caps.max_description or not worth(lower_bound(
            prices, description=description, ticks=len(cases),
            area=area, stages=len(signatures), breadth=len(signatures),
        )):
            return
        if index == len(signatures):
            skeletons = dict(zip(signatures, scheduled))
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
                                alphabet, visit, check_budget)
        for block in candidates:
            if block is _PAUSE:
                yield _PAUSE
                continue
            units, _, _ = _footprint(block)
            yield joint(index + 1, (*scheduled, block), description + units)

    def repairs():
        try:
            yield from fast()
        except _TrialReached:
            return

    try:
        trial = repairs()
        for _ in trial:
            if best is not None:
                break
        frontier = deque([joint(0)])
        while frontier:
            branch = frontier.popleft()
            child = next(branch, None)
            if child is _PAUSE:
                frontier.append(branch)
            elif child is not None:
                frontier.extend((child, branch))
            next(trial, None)
    except _BudgetReached:
        return SearchResult(best, best_tasks, False, nodes, distinct, distinct_tasks)
    exact = all(solution is None or solution.exact for solution in (best, distinct))
    return SearchResult(best, best_tasks, exact, nodes, distinct, distinct_tasks)
