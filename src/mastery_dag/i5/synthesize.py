"""Bounded joint search over local scripts, one-hole rows and preparation."""
from collections import defaultdict, deque
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from itertools import chain, combinations, permutations, product
from math import comb
from time import monotonic

from .board import (
    CORNERS, DIRECTIONS, BlankTest, CellEqTest, Exit, FrameTest, Guard,
    LitEqTest, Relation, Step, Sweep, TaskSpec, Write, _footprint, description_units,
)
from .dag import (Solution, _dag_search, _practice_windows, joint_execution, lower_bound,
                  peak_load, verify)
from .machine import UnresolvedWrite, _execute


@dataclass(frozen=True)
class SearchSpace:
    """Finite syntax bounds per signature, with arity tuples in syntax order.

    Without a configured alphabet, search uses the glyphs on the input and answer boards.
    Inputs-first writes sort inputs by offset and put the hole last on every visit.
    Shortest walks restrict consecutive explicit steps to shortest walks and omit
    final top-level steps. Exit is terminal within its block. The two sweep axes
    give a maximum nesting depth of two.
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


def _sites(caps, check):
    top, bottom, left, right = caps.window
    for row in range(top, bottom + 1):
        for i, col in enumerate(range(left, right + 1)):
            if i % 128 == 0:
                check()
            yield row, col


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


def _always_exits(block):
    if not block:
        return False
    last = block[-1]
    return isinstance(last, Exit) or (
        isinstance(last, Guard) and _always_exits(last.then_block) and _always_exits(last.else_block)
    )


def _corner(board, corner):
    return tuple((size - 1) * at_end
                 for size, at_end in zip(board.shape, CORNERS[corner]))


def _checked(items, check):
    for i, item in enumerate(items):
        if i % 256 == 0:
            check()
        yield item


def _occupied(board, check):
    for r, row in enumerate(board.rows):
        for c, mark in _checked(enumerate(row), check):
            if mark is not None:
                yield (r, c), mark


def _example(case, check):
    givens = dict(_occupied(case.board, check))
    answers = {}
    required, forbidden = set(), set()
    for site, mark in _checked(zip(case.answer_region, case.expected), check):
        if site in givens and givens[site] != mark:
            return None
        answers[site] = mark
        if mark is None:
            forbidden.add(site)
        elif site not in givens:
            required.add(site)
    return givens, answers, frozenset(required), frozenset(forbidden)


def _dependencies(cases, occupied, check):
    """A one-glyph change with an answer change certifies a necessary input."""
    if len(cases) <= 1:
        return frozenset()
    # Both callers group cases by shape and occupied sites.
    expected = [dict(_checked(zip(case.answer_region, case.expected), check))
                for case in _checked(cases, check)]
    inputs = []
    columns = []
    for i, (r, c) in enumerate(occupied):
        if i % 64 == 0:
            check()
        marks = tuple(case.board.rows[r][c] for case in _checked(cases, check))
        if any(mark != marks[0] for mark in marks):
            inputs.append((r, c))
            columns.append(marks)

    def refine(classes, marks):
        ids = {}
        return tuple(ids.setdefault(key, len(ids)) for key in _checked(zip(classes, marks), check))

    empty = (0,) * len(cases)
    suffix = empty
    suffixes = []
    for marks in reversed(columns):
        check()
        suffixes.append(suffix)
        suffix = refine(suffix, marks)

    prefix = empty
    necessary = defaultdict(set)
    for site, marks, suffix in zip(inputs, columns, reversed(suffixes)):
        check()
        groups = defaultdict(dict)
        for left, right, mark, answer in zip(prefix, suffix, marks, expected):
            check()
            known = groups[left, right]
            for j, (target, glyph) in enumerate(answer.items()):
                if j % 64 == 0:
                    check()
                earlier = known.setdefault(target, {})
                if any(other != mark and value != glyph for other, value in earlier.items()):
                    necessary[target].add(site)
                earlier[mark] = glyph
        prefix = refine(prefix, marks)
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
                # The tail is the only place an unconditional Exit can occur.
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
                        for no in blocks(e, f, h, i, moves, depth, inside):
                            if not (yes or no):
                                continue
                            rest = w-a-e, m-b-f, s-c-h, g-d-i-1
                            if _always_exits(yes) and _always_exits(no):
                                tails = () if any(rest) else ((),)
                            else:
                                tails = blocks(*rest, moves, depth, inside)
                            for tail in tails:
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


def _visits(block, board, corner, check_budget):
    """Trace a control proposal with tests on initial ink."""
    focus = _corner(board, corner)
    writes = []
    iterations = 0

    def cell(offset):
        r, c = _add(focus, offset)
        if not board.contains((r, c)):
            raise _Inconsistent
        return board.rows[r][c]

    def walk(block):
        nonlocal focus, iterations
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
                        iterations += 1
                        if iterations % 128 == 0:
                            check_budget()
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


def _layouts(paths, sites, offsets, arities, visit, check_budget, needs):
    """Intersect deposit and source domains, then try backward-live input selections."""
    ids = tuple(map(id, sites))
    domains = dict(zip(ids, arities))
    offset_set = frozenset(_checked(offsets, check_budget))

    groups = defaultdict(list)
    for path, shape, occupied, givens, answers, required, forbidden in _checked(paths, check_budget):
        groups[path, shape, occupied, required, forbidden].append((givens, answers))

    expansions = 0

    def place(holes, available):
        nonlocal expansions
        visit()
        expansions += 1
        if expansions % 64 == 0:
            yield _PAUSE
        layouts = []
        for (path, (height, width), givens, required, forbidden), rows in _checked(groups.items(), check_budget):
            deposits = {}
            uses = []
            missing = set(required)
            for i, (site, focus) in enumerate(path):
                if i % 128 == 127:
                    check_budget()
                if len(missing) > len(path)-i:
                    return
                sources = {o: deposits.get(p, p) for o in _checked(offsets, check_budget)
                           if (p := _add(focus, o)) in givens or p in deposits}
                available[site] = available[site].intersection(sources)
                if len(available[site]) + 1 < min(domains[site]):
                    return
                if site not in holes:
                    legal = [(o, p) for o in _checked(offsets, check_budget) if o not in sources
                             and 0 <= (p := _add(focus, o))[0] < height
                             and 0 <= p[1] < width and p not in forbidden]
                    for o, _ in sorted(legal, key=lambda item: item[1] not in missing):
                        yield from place({**holes, site: o}, available.copy())
                    return
                p = _add(focus, holes[site])
                if (holes[site] in sources or not (0 <= p[0] < height and 0 <= p[1] < width)
                        or p in forbidden):
                    return
                deposits[p] = i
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
                keys = [tuple(sources[o] for o in selected[site][:-1])
                        for site, sources, _ in _checked(uses, check_budget)]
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
                                     for (site, _, p), key in _checked(zip(uses, keys), check_budget))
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


def _admissible(tasks, schedules, caps, space, observed, check=None):
    """Check configured syntax and dynamic inputs-first independently of generation."""
    for block in schedules.values():
        counts = defaultdict(int)
        arities = []

        def allowed(sequence, depth):
            dr = dc = steps = 0
            for i, op in enumerate(sequence):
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
                if i < len(sequence) - 1 and _always_exits((op,)):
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
                    if check is not None:
                        check()
                    trace = _execute(schedules[task.signature], case.board, task.start_corner,
                                     caps, lookup, _check_budget=check)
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
        check_budget()
        example = _example(case, check_budget)
        if example is None:
            return
        givens, answers, required, forbidden = example
        if len(givens) > caps.max_ink or case.board.shape[0] * case.board.shape[1] > caps.max_area:
            return
        key = case if space.max_guards else (case.board.shape, frozenset(givens), required, forbidden)
        examples.setdefault(key, (case.board, givens, answers, required, forbidden))

    examples = tuple(examples.values())
    starts = tuple((i, _corner(board, corner), {p: {p} for p in _checked(givens, check_budget)})
                   for i, (board, givens, _, _, _) in enumerate(examples))
    required_cases = set(range(len(examples)))
    needs = {}
    if not space.max_guards and len(examples) == 1:
        needs = _dependencies(cases, starts[0][2], check_budget)

    def port_sets(states, arity, unconditional):
        # A body or arm may first be reached after writes change the board.
        if not unconditional:
            yield from combinations(offsets, arity)
            return
        feasible = {}
        for i, focus, ink in _checked(states, check_budget):
            if len(ink) == caps.max_ink:
                continue
            board, _, _, _, forbidden = examples[i]
            blanks, inputs = [], []
            for j, offset in enumerate(offsets):
                if j % 64 == 0:
                    check_budget()
                site = _add(focus, offset)
                if site in ink:
                    inputs.append(offset)
                elif site not in forbidden and board.contains(site):
                    blanks.append(offset)
            if blanks and len(inputs) >= arity - 1:
                feasible.setdefault(i, []).append((blanks, inputs))
        if feasible.keys() != required_cases:
            return
        witness = min(feasible.values(), key=lambda states: sum(
            len(blanks) * comb(len(inputs), arity - 1) for blanks, inputs in states
        ))
        for blanks, inputs in witness:
            for group in combinations(inputs, arity - 1):
                for blank in blanks:
                    yield tuple(sorted((*group, blank)))

    def deposit(states, ports):
        after = []
        holes = set()
        for index, (i, focus, ink) in enumerate(states):
            if index % 64 == 0:
                check_budget()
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
            if needs and not needs.get(target, set()) <= sources:
                continue
            after.append(((i, focus, {**ink, target: sources}), hole))
            holes.add(hole)
        return tuple(after), holes

    def advance(states, direction):
        delta = DIRECTIONS[direction]
        return tuple((i, moved, ink) for i, focus, ink in _checked(states, check_budget)
                     if examples[i][0].contains(moved := _add(focus, delta)))

    def split(states, test):
        arms = [], []
        for state in _checked(states, check_budget):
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
                    options = values(offset)
                    outcomes = (options[0] is None,) if options else ()
                case LitEqTest(offset, literal):
                    outcomes = {value == literal for value in _checked(values(offset), check_budget)}
                case CellEqTest(a, b):
                    outcomes = set()
                    for x, y in _checked(product(values(a), values(b)), check_budget):
                        outcomes.add(a == b or x == y)
                        if len(outcomes) == 2 or a == b:
                            break
            for outcome in outcomes:
                arms[not outcome].append(state)
        return tuple(map(tuple, arms))

    def unite(left, right):
        return tuple({(i, focus, frozenset((p, frozenset(sources)) for p, sources in
                                          _checked(ink.items(), check_budget))): (i, focus, ink)
                      for i, focus, ink in _checked(chain(left, right), check_budget)}.values())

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

    def extend(states, remaining, written, axes=(), unconditional=True, block=(), exited=(),
               walk=(), finish=None):
        nonlocal expansions
        visit()
        if unconditional and {i for i, _, _ in states} != required_cases:
            return
        expansions += 1
        if expansions % 128 == 0:
            yield ()
        writes, steps, sweeps, guards, nodes = remaining
        if finish is None:
            yield block, states, written
        else:
            yield from finish(block, states, exited, remaining, written)
        if not nodes or _always_exits(block):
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
                             axes, unconditional, (*block, Step(d)), exited, path, finish)
        if writes:
            for arity in arities:
                prefix = (*written, arity)
                if exact and not any(pattern[:len(prefix)] == prefix for pattern in exact):
                    continue
                tried = set()
                for ports in port_sets(states, arity, unconditional):
                    visit()
                    if ports in tried:
                        continue
                    tried.add(ports)
                    after, holes = deposit(states, ports)
                    if unconditional and {i for (i, _, _), _ in after} != required_cases:
                        continue
                    if space.inputs_first:
                        orders = ((*tuple(p for p in ports if p != ports[hole]), ports[hole])
                                  for hole in (sorted(holes) if unconditional else range(arity)))
                    else:
                        orders = permutations(ports)
                    for order in orders:
                        feasible = tuple(state for state, hole in after
                                         if not space.inputs_first or ports[hole] == order[-1])
                        yield extend(feasible, (writes-1, steps, sweeps, guards, nodes-1),
                                     prefix, axes, unconditional, (*block, Write(order, dummy[arity])),
                                     exited, finish=finish)
        if sweeps and len(axes) < space.max_nesting:
            for direction in moves:
                def finish_body(body, after, stopped, left, prefix):
                    for check in (True, False):
                        moved = replay_sweep(states, direction, check, body, (after, stopped))
                        yield extend(moved, left, prefix, axes, unconditional,
                                     (*block, Sweep(direction, check, body)), exited, finish=finish)

                yield extend(states, (writes, steps, sweeps-1, guards, nodes-1), written,
                             (*axes, _axis(direction)), False, finish=finish_body)
        if guards:
            for test in tests:
                yes, no = split(states, test)

                def finish_then(then, after, stopped, left, prefix):
                    def finish_else(otherwise, more, also_stopped, rest, arity_prefix):
                        yield extend(unite(after, more), rest, arity_prefix, axes, unconditional,
                                     (*block, Guard(test, then, otherwise)),
                                     exited + stopped + also_stopped, finish=finish)

                    yield extend(no, left, prefix, axes, False, finish=finish_else)

                yield extend(yes, (writes, steps, sweeps, guards-1, nodes-1), written, axes,
                             False, finish=finish_then)
        if axes and space.allow_exits:
            yield extend((), (writes, steps, sweeps, guards, nodes-1), written, axes,
                         unconditional, (*block, Exit()), exited + states, finish=finish)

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


def _relaxed_run(block, case, corner, caps, slots, unknown, check_budget):
    """Replay with all one-row retrievals and unconstrained scratch glyphs."""
    writes = []
    answers = dict(zip(case.answer_region, case.expected))

    def lookup(write, query, target):
        hole = query.index(None)
        writes.append((slots[id(write)], hole))
        glyph = answers.get(target) or unknown
        return Relation(frozenset({query[:hole] + (glyph,) + query[hole+1:]}))

    trace = _execute(block, case.board, corner, caps, lookup, _check_budget=check_budget)
    if any(pos.shape[0] == "guard" and isinstance(pos.shape[1], (CellEqTest, LitEqTest))
           and unknown in pos.pattern[1] for pos in trace.positions):
        return None
    if trace.error:
        raise _Inconsistent
    actions = iter(writes)
    path = []
    for pos in _checked(trace.positions, check_budget):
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
        for key, start, end in _practice_windows(shapes, actions, lengths, _check_budget=check_budget):
            fragment = path[start:end]
            witnesses[key].add((sig, board))
            loads[key] = max(loads[key], 1 + sum(part[2] for part in fragment))
            fragments[key] = frozenset(part[1][0] for part in fragment if part[1] is not None)
    eligible = tuple(key for key, prompts in _checked(witnesses.items(), check_budget) if len(prompts) >= 2)

    profiles = []
    for sig, path in dict.fromkeys((sig, path) for sig, _, path in paths):
        check_budget()
        shapes = tuple(shape for shape, _, _ in path)
        task_facts = set().union(*(items for other, items in tables.items() if other != sig))
        coverage = {}
        for key in _checked(eligible, check_budget):
            if key[0] == "action":
                coverage[key] = {i for i, (_, action, _) in _checked(enumerate(path), check_budget)
                                 if action == key[1:]}
            else:
                pattern = key[1]
                coverage[key] = {j for i in _checked(range(len(path) - len(pattern) + 1), check_budget)
                                 if shapes[i:i+len(pattern)] == pattern
                                 for j in range(i, i+len(pattern))}
        whole = set()
        for other, patterns in by_task.items():
            if other != sig:
                for pattern in patterns - {()}:
                    for i in _checked(range(len(path) - len(pattern) + 1), check_budget):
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
            for i, (_, action, cost) in _checked(enumerate(path), check_budget):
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
    cases = tuple(_checked((case for task in group for case in task.cases), check_budget))
    examples = []
    for case in cases:
        check_budget()
        example = _example(case, check_budget)
        if example is None:
            return
        givens, answers, required, forbidden = example
        examples.append((case.board, frozenset(givens), givens, answers, required, forbidden))
    shapes = {(board.shape, occupied) for board, occupied, *_ in _checked(examples, check_budget)}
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
    needs = _dependencies(cases, examples[0][1], check_budget) if not tests and len(shapes) == 1 else {}
    forms = _forms(arities, min(space.max_steps, caps.max_nodes),
                   min(space.max_sweeps, caps.max_nodes), min(space.max_guards, caps.max_nodes),
                   space.directions, tests, space.max_nesting, space.allow_exits, visit, check_budget)
    r0, r1, c0, c1 = caps.window

    def reaches(path, required):
        if not required:
            return True
        if len(offsets) < len(path):
            focuses = {focus for _, focus in _checked(path, check_budget)}
            return all(any((tr - dr, tc - dc) in focuses
                           for dr, dc in _checked(offsets, check_budget))
                       for tr, tc in required)
        return all(any(r0 <= tr - fr <= r1 and c0 <= tc - fc <= c1
                       for _, (fr, fc) in _checked(path, check_budget))
                   for tr, tc in required)

    for count, (block, sites, patterns) in enumerate(forms, 1):
        if count % 64 == 0:
            yield _PAUSE
        if sum(1 for _ in _walk(block)) > caps.max_nodes:
            continue
        paths = []
        paths_by_board = {}
        value_tests = any(isinstance(op, Guard) and isinstance(op.test, (LitEqTest, CellEqTest))
                          for op in _walk(block))
        try:
            for board, occupied, givens, answers, required, forbidden in examples:
                check_budget()
                key = board if value_tests else (board.shape, occupied)
                if key not in paths_by_board:
                    paths_by_board[key] = _visits(block, board, corner, check_budget)
                path = paths_by_board[key]
                if len(path) < len(required) or not reaches(path, required):
                    break
                paths.append((path, board.shape, occupied, givens, answers, required, forbidden))
            else:
                for pattern in patterns:
                    for layout in _layouts(paths, sites, offsets, pattern, visit, check_budget, needs):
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


def _shared_edits(schedules, check):
    """Propose joined tables across all users of either relation."""
    tables = dict.fromkeys(op.relation for block in schedules.values() for op in _walk(block)
                          if isinstance(op, Write))
    for left, right in combinations(tables, 2):
        check()
        if left.arity != right.arity:
            continue
        shared = Relation(left.rows | right.rows, left.arity)
        yield {sig: _rewrite(block, {id(op): replace(op, relation=shared)
                                     for op in _walk(block) if isinstance(op, Write)
                                     and op.relation in (left, right)})
               for sig, block in schedules.items()}


def _negotiate(options, prices, evaluate, check):
    """Use local replay to order proposals, then price each map with the joint DAG search."""
    @lru_cache(maxsize=None)
    def storage(tables):
        return prices.b * description_units((), tables)

    @lru_cache(maxsize=None)
    def local(sig, index, taught):
        _, tables, execution = options[sig][index]
        vertex = execution.tasks[sig]
        peak = peak_load(vertex, (execution.practices[key] for key in taught),
                         prices.rho, _check_budget=check)
        cost = lower_bound(prices, ticks=execution.ticks, stages=1, breadth=vertex.breadth,
                           peaks=(peak,))
        return peak, cost + prices.b * execution.description - storage(tables)

    def assignment(pool):
        selected, taught, stored = {}, set(), set()
        violations = excess = cost = 0
        for sig, choices in options.items():
            check()

            def rank(index):
                _, tables, execution = choices[index]
                grants = pool.intersection(execution.practices)
                peak, base = local(sig, index, grants)
                return peak > prices.H, max(0, peak-prices.H), base + storage(tables - stored)

            index = min(range(len(choices)), key=rank)
            bad, amount, charge = rank(index)
            block, tables, execution = choices[index]
            selected[sig] = block
            stored.update(tables)
            taught.update(pool.intersection(execution.practices))
            violations += bad
            excess += amount
            cost += charge
        return (violations, excess, cost), selected, frozenset(taught)

    moves = tuple(dict.fromkeys(frozenset(execution.practices) for choices in options.values()
                                for _, _, execution in choices))
    keys = tuple(dict.fromkeys(key for choices in options.values()
                               for _, _, execution in choices for key in execution.practices))
    current = assignment(frozenset())
    score = yield from evaluate(current[1])
    yield
    while True:
        check()
        rank, _, pool = current
        proposals = dict.fromkeys(pool | move for move in moves if not move <= pool)
        proposals.update(dict.fromkeys(pool - {key} for key in keys if key in pool))
        trials = sorted((assignment(proposal) for proposal in proposals), key=lambda t: t[0])
        for trial in trials:
            candidate = yield from evaluate(trial[1])
            yield
            if candidate is not None and (score is None or candidate.J < score.J):
                current, score = trial, candidate
                break
            if score is None and trial[0] < rank:
                # An infeasible trial can still suggest which rehearsal to try next.
                current = trial
                break
        else:
            break
        yield

    profiles = {sig: {block: execution for block, _, execution in choices}
                for sig, choices in options.items()}

    def alternatives(schedules):
        for sig, choices in profiles.items():
            for block in choices:
                if block == schedules[sig]:
                    continue
                check()
                amended = {**schedules, sig: block}
                if score is not None and all(block in profiles[key] for key, block in amended.items()):
                    executions = [profiles[key][block] for key, block in amended.items()]
                    if lower_bound(
                        prices, description=description_units(amended),
                        ticks=sum(execution.ticks for execution in executions),
                        area=max(execution.area for execution in executions), stages=len(amended),
                        breadth=sum(execution.tasks[key].breadth
                                    for key, execution in zip(amended, executions)),
                    ) >= score.J:
                        continue
                yield amended

    while True:
        schedules = current[1] if score is None else score.schedules
        for proposal in chain(_shared_edits(schedules, check), alternatives(schedules)):
            check()
            candidate = yield from evaluate(proposal)
            yield
            if candidate is not None and (score is None or candidate.J < score.J):
                score = candidate
                break
        else:
            return


def synthesize(tasks, caps, prices, space=SearchSpace()):
    """Return exact optima within the grammar when exhausted, else incumbents."""
    started = monotonic()
    deadline = None if space.time_budget is None else started + space.time_budget

    def check_time():
        if deadline is not None and monotonic() >= deadline:
            raise _BudgetReached

    groups = defaultdict(list)
    marks = set()
    area = 0
    cases = []
    try:
        if (any(d not in DIRECTIONS for d in _checked(space.directions, check_time))
                or min(space.max_steps, space.max_writes, space.max_sweeps, space.max_guards,
                       space.max_nesting) < 0
                or any(length <= 0 for length in _checked(space.practice_lengths, check_time))):
            raise ValueError("invalid search grammar")
        tasks = tuple(_checked(tasks, check_time))
        if not tasks:
            raise ValueError("search needs at least one required task")
        for task in _checked(tasks, check_time):
            group = groups[task.signature]
            if group and group[0].start_corner != task.start_corner:
                raise ValueError("one entry corner per signature")
            group.append(task)
        for task in _checked(tasks, check_time):
            for case in task.cases:
                check_time()
                for row in case.board.rows:
                    for start in range(0, len(row), 256):
                        check_time()
                        marks.update(row[start:start+256])
                answers = dict(_checked(zip(case.answer_region, case.expected), check_time))
                marks.update(_checked(answers.values(), check_time))
                h, w = case.board.shape
                area = max(area, h * w)
                cases.append((task.signature, task.start_corner, case, answers))
        marks.discard(None)
        offsets = tuple(_sites(caps, check_time))
        dummy = {}
        for k in range(1, min(len(offsets), caps.k) + 1):
            if k % 128 == 0:
                check_time()
            dummy[k] = Relation(frozenset(), k)
        glyphs = frozenset(marks if caps.alphabet is None else _checked(caps.alphabet, check_time))
        if not marks <= glyphs:
            raise ValueError("prompt or answer outside configured alphabet")
        alphabet = tuple(sorted(_checked(glyphs, check_time)))
        caps = replace(caps, alphabet=glyphs)
        unknown = "?"
        while unknown in glyphs:
            check_time()
            unknown += "?"
        allowed = {FrameTest, BlankTest, CellEqTest, LitEqTest}
        if any(test not in allowed for test in _checked(space.guard_tests, check_time)):
            raise ValueError("unknown guard test")
        kinds = set()
        for spec in _checked(space.write_arities, check_time):
            pattern = isinstance(spec, tuple)
            kinds.add(pattern)
            if len(kinds) > 1 or any(a < 1 for a in _checked(spec if pattern else (spec,), check_time)):
                raise ValueError("write arities must be positive and use one convention")
    except _BudgetReached:
        return SearchResult(None, (), False, 0)

    best = distinct = None
    best_tasks = distinct_tasks = ()
    nodes = 0
    trial_deadline = None if deadline is None else started + space.time_budget * 0.85
    trial_nodes = 0
    trial_limit = min(42_000, 3 * space.node_budget // 4) if space.node_budget is not None else 42_000

    def trial_check():
        check_budget()
        if trial_nodes >= trial_limit or (best is None and trial_deadline is not None
                                          and monotonic() >= trial_deadline):
            raise _TrialReached

    def trial_visit():
        nonlocal trial_nodes
        trial_check()
        trial_nodes += 1
        visit()

    signatures = tuple(groups)

    def check_budget():
        if space.node_budget is not None and nodes >= space.node_budget:
            raise _BudgetReached
        check_time()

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
        if (not _admissible(tasks, solution.schedules, caps, space, observed, check_time)
                or not verify(tasks, solution, caps, prices, space.practice_lengths,
                              _check_budget=check_time)):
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
                _check_budget=trial_visit, _check_work_budget=trial_check, _on_solution=accept,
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

        def profile(sig, block):
            trial_check()
            if not _admissible(groups[sig], {sig: block}, caps, space, None, trial_check):
                return None
            try:
                execution = joint_execution(groups[sig], {sig: block}, caps,
                                            space.practice_lengths, _check_budget=trial_check,
                                            _include_single_prompt=True)
            except ValueError:
                return None
            return block, frozenset(_footprint(block)[2]), execution

        for sig, stream in streams.items():
            for block in stream:
                if block is not _PAUSE:
                    choice = profile(sig, block)
                    if choice is not None:
                        options[sig].append(choice)
                        break
                else:
                    yield
            else:
                return
        yield from evaluate_fast({sig: choices[0][0] for sig, choices in options.items()})
        yield
        seen = {sig: {choices[0][0]} for sig, choices in options.items()}
        while streams:
            changed = False
            for _ in range(8):
                for sig, stream in tuple(streams.items()):
                    block = next(stream, None)
                    if block is None:
                        del streams[sig]
                    elif block is not _PAUSE and block not in seen[sig]:
                        seen[sig].add(block)
                        choice = profile(sig, block)
                        if choice is not None:
                            options[sig].append(choice)
                            changed = True
                            if len(options[sig]) == 32:
                                del streams[sig]
                if not streams:
                    break
                yield
            if changed or not streams:
                yield from _negotiate(options, prices, evaluate_fast, trial_check)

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

    def fit(arities, slots, skeletons, syntax, value_guards):
        rows = tuple(frozenset() for _ in arities)
        paths = []
        floors = []
        relaxed = {}
        complete = True
        for sig, corner, case, _ in cases:
            check_budget()
            key = sig, case if sig in value_guards else (
                case.board.shape, frozenset(site for site, _ in _occupied(case.board, check_budget)))
            if key not in relaxed:
                try:
                    relaxed[key] = _relaxed_run(skeletons[sig], case, corner, caps, slots, unknown, check_budget)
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
                check_budget()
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
                    trace = _execute(skeletons[sig], case.board, corner, caps, lookup,
                                     _check_budget=check_budget)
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
                                 upper_bound=cutoff, _check_budget=visit,
                                 _check_work_budget=check_budget, _exhaustive=True,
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
        group_cases = tuple(_checked((case for task in group for case in task.cases), check_budget))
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
