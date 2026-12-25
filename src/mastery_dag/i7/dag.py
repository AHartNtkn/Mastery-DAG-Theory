"""Independent execution evidence, transfer pricing and teaching orders."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from .machine import (
    Program, RunFailure, SearchSpace, Sites, Tasks, VisitLimit,
    _run, description, metered, poll, validate,
)


@dataclass(frozen=True)
class Solution:
    """Verified incumbent. Exactness describes teaching for this fixed code."""

    J: Fraction
    code: Program
    ancestors: dict[str, frozenset[str]]
    exact: bool
    components: tuple[int, ...]
    physical: tuple[int, int, int]


class InvalidOrder(ValueError):
    """The supplied teaching order violates the I7 constraints."""


@dataclass
class Evidence:
    length: int
    ticks: int
    area: int
    breadth: dict
    loads: dict
    possible: dict

    @property
    def physical(self):
        return self.length, self.ticks, self.area


def peak_load(exercises, ancestors, rho):
    """Maximum load over exercises, with suppliers grouped by body unit."""
    peak = Fraction(0)
    for weights in metered(exercises):
        warm = cold = 0
        for suppliers, weight in metered(weights.items()):
            if suppliers.isdisjoint(ancestors):
                cold += weight
            else:
                warm += weight
        peak = max(peak, 1 + Fraction(cold + rho * warm, 8))
    return peak


def _coverage(exercises, patterns, facts):
    # Match all contiguous strings, then sweep interval endpoints per supplier.
    trie = [{}]
    exports = [()]
    for pattern, suppliers in metered(patterns.items()):
        node = 0
        for position in metered(pattern):
            edges = trie[node]
            if position not in edges:
                edges[position] = len(trie)
                trie.append({})
                exports.append(())
            node = edges[position]
        exports[node] = suppliers

    loads = defaultdict(list)
    possible = {name: set() for name in exercises}
    for name, cases in exercises.items():
        for case in metered(cases):
            changes = defaultdict(Counter)
            for start in metered(range(len(case))):
                node = 0
                for end in range(start, len(case)):
                    poll()
                    node = trie[node].get(case[end][0])
                    if node is None:
                        break
                    for supplier in metered(exports[node]):
                        changes[start][supplier] += 1
                        changes[end + 1][supplier] -= 1
            active = Counter()
            weights = Counter()
            whole = frozenset()
            for i, (_, eighths, fact, _) in enumerate(metered(case)):
                if i in changes:
                    active.update(changes[i])
                    active = +active
                    whole = frozenset(active)
                if eighths:
                    weights[whole] += eighths - 8 * bool(fact)
                    if fact:
                        weights[whole | facts.get(fact, set())] += 8
            for suppliers in metered(weights):
                possible[name].update(suppliers - {name})
            loads[name].append(weights)
    return loads, possible


def analyze(tasks: Tasks, code: Program, space: SearchSpace, *, lessons=None) -> Evidence:
    """Derive all evidence from external prompts and executed lesson intervals."""
    validate(tasks, space)
    if lessons is None:
        lessons = code.keys() - tasks.keys()
    else:
        lessons = frozenset(metered(lessons))
        if any(name in tasks for name in metered(lessons)):
            raise ValueError("roots cannot be optional lessons")
    length, tables = description(tasks, code, space)
    ticks = area = 0
    exercises, marks = defaultdict(list), defaultdict(set)
    index = {}
    sheets = {}
    sites = Sites()
    for root, cases in tasks.items():
        for sheet, answer in metered(cases):
            sheet_id = sheets.setdefault(sheet, len(sheets))
            original = _run(root, sheet, answer, code, space, index=index, sites=sites, lessons=lessons)
            ticks += original.ticks
            area = max(area, original.area)
            n = len(original.visits)
            marked = [False] * n
            for visit, (parent, _) in enumerate(original.visits):
                poll()
                try:
                    _run(root, sheet, answer, code, space, skip=visit, limit=n, index=index)
                except RunFailure:
                    marked[visit] = parent is None or marked[parent]
                except VisitLimit:
                    pass

            def exercise(name, lo, hi, first, end, prefix):
                relative = {}
                for i in range(lo, hi):
                    poll()
                    if marked[i]:
                        site = original.visits[i][1]
                        if site not in relative:
                            relative[site] = sites.relative(site, prefix)
                            marks[name, relative[site]].add(sheet_id)
                exercises[name].append(tuple(
                    (position, cost, fact, relative[original.visits[owner][1]] if marked[owner] else None)
                    for owner, position, cost, fact in metered(original.events[first:end])
                ))

            exercise(root, 0, n, 0, len(original.events), 0)
            for call in metered(original.calls):
                exercise(call.name, call.visit + 1, call.end_visit, call.first_event, call.end_event, call.site)

    breadth, patterns, facts, used = {}, defaultdict(set), defaultdict(set), set()
    for name, cases in exercises.items():
        strings, rows = set(), set()
        for case in metered(cases):
            pattern = tuple(position for position, *_ in metered(case))
            strings.add(pattern)
            export = True
            for _, cost, fact, site in metered(case):
                if fact:
                    rows.add(fact)
                if cost and len(marks.get((name, site), ())) < 2:
                    export = False
                elif fact:
                    facts[fact].add(name)
            if pattern and export:
                patterns[pattern].add(name)
        used.update(rows)
        breadth[name] = len(strings) + len(rows)
    for table in tables:
        for row in metered(table):
            if (table, row) not in used:
                raise RunFailure("stored table contains an unused row")
    loads, possible = _coverage(exercises, patterns, facts)
    return Evidence(length, ticks, area, breadth, loads, possible)


def verify(tasks: Tasks, code: Program, space: SearchSpace, ancestors) -> Fraction:
    """Score a selected strict order from scratch. Values are full ancestor sets."""
    lessons = ancestors.keys() - tasks.keys()
    data = analyze(tasks, code, space, lessons=lessons)
    selected = ancestors.keys()
    if not tasks.keys() <= selected <= data.breadth.keys():
        raise InvalidOrder("missing root or uninvoked lesson")
    if any(not any(name in ancestors[root] for root in metered(tasks)) for name in metered(lessons)):
        raise InvalidOrder("lesson reaches no root")
    p = space.prices
    score = p.b * data.length + p.t * data.ticks + p.p * data.area + p.s * len(selected)
    for name, above in metered(ancestors.items()):
        if name in above or not above <= selected or any(
                not ancestors[u] <= above for u in metered(above)):
            raise InvalidOrder("ancestor sets do not form a strict order of down-sets")
        parents = above.difference(*(ancestors[u] for u in metered(above)))
        peak = peak_load(data.loads[name], above, p.rho)
        if peak > p.H or any(peak_load(data.loads[name], above - {u}, p.rho) <= peak
                             for u in metered(parents)):
            raise InvalidOrder("peak exceeds ceiling or cover gives no peak relief")
        score += p.e * len(parents) + p.alpha * data.breadth[name] + p.gamma * max(0, peak - p.c)
    return Fraction(score)


def teaching_order(tasks, space, data, *, complete=False):
    """Optimize independently over connected components of potential transfer."""
    p = space.prices
    peaks = {}

    def peak(name, above):
        key = name, frozenset(above)
        if key not in peaks:
            peaks[key] = peak_load(data.loads[name], above, p.rho)
        return peaks[key]

    graph = {v: set() for v in metered(data.possible)}
    for v, suppliers in metered(data.possible.items()):
        for u in metered(suppliers):
            graph[v].add(u)
            graph[u].add(v)
    order, exact, sizes, tuition = {}, True, [], Fraction(0)
    todo = set(metered(graph))
    while todo:
        poll()
        seen = {min(todo)}
        frontier = list(seen)
        while frontier:
            poll()
            for neighbor in metered(graph[frontier.pop()]):
                if neighbor not in seen:
                    seen.add(neighbor)
                    frontier.append(neighbor)
        todo -= seen
        roots = seen.intersection(tasks)
        if not roots:
            continue
        sizes.append(len(seen))
        best = None

        def append(placed, name, cap):
            supply = sorted(graph[name].intersection(placed).intersection(data.possible[name]))
            for n in range(min(cap, len(supply)) + 1):
                for covers in metered(combinations(supply, n)):
                    parents = frozenset(covers)
                    inherited = frozenset().union(*(placed[u] for u in covers))
                    if parents & inherited:
                        continue
                    above = parents | inherited
                    load = peak(name, above)
                    if load <= p.H and all(peak(name, above - {u}) > load for u in metered(covers)):
                        yield p.s + p.alpha * data.breadth[name] + p.e * n + p.gamma * max(0, load - p.c), above

        def finish(placed, cost):
            nonlocal best
            used = set().union(*(placed[v] for v in roots))
            if placed.keys() - roots <= used and (best is None or cost < best[0]):
                best = cost, placed

        if complete or len(seen) <= 4:
            def search(placed, cost):
                poll()
                if best is not None and cost >= best[0]:
                    return
                if roots <= placed.keys():
                    finish(placed, cost)
                    return
                for name in sorted(seen - placed.keys()):
                    for delta, above in append(placed, name, len(placed)):
                        search({**placed, name: above}, cost + delta)

            search({}, 0)
        else:
            exact = False

            def evaluate(sequence):
                placed = {}
                cost = 0
                for name in metered(sequence):
                    choice = min(append(placed, name, 3), key=lambda item: item[0], default=None)
                    if choice is None:
                        return
                    delta, placed[name] = choice
                    cost += delta
                finish(placed, cost)

            def repair(vertices):
                seq = sorted(vertices, key=lambda v: (v in roots, peak(v, ()), v))
                evaluate(seq)
                for i, name in enumerate(seq):
                    rest = seq[:i] + seq[i + 1:]
                    if name not in roots:
                        evaluate(rest)
                    for j in metered(range(len(seq))):
                        evaluate(rest[:j] + [name] + rest[j:])

            repair(roots)
            repair(seen)
        if best is None:
            return None
        tuition += best[0]
        order.update(best[1])
    return order, exact, tuple(sizes), tuition
