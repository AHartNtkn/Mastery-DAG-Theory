"""Exact transfer, prerequisite orders, and direct verification for I5."""

from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import chain

from .board import Block, _footprint, description_units
from .machine import Position, run


@dataclass(frozen=True)
class Vertex:
    exercises: tuple[tuple[Position, ...], ...]
    patterns: frozenset
    facts: frozenset
    single_action: bool = False

    @property
    def breadth(self):
        return len(self.patterns) + len(self.facts)


@dataclass(frozen=True)
class Execution:
    tasks: dict
    practices: dict
    description: int
    ticks: int
    area: int


@dataclass(frozen=True)
class Solution:
    schedules: Mapping[str, Block]
    practices: frozenset
    edges: frozenset
    J: Fraction


def _vertex(exercises, single_action=False):
    patterns = frozenset(
        exercise[0].action if single_action else tuple(pos.pattern for pos in exercise)
        for exercise in exercises
    )
    facts = frozenset(
        (pos.action[0], pos.action[2])
        for exercise in exercises for pos in exercise if pos.action is not None
    )
    return Vertex(tuple(exercises), patterns, facts, single_action)


def _practice_windows(shapes, actions, lengths):
    for start, action in enumerate(actions):
        if action is not None and 1 in lengths:
            yield ("action", *action), start, start + 1
        for length in lengths:
            end = start + length
            if length > 1 and end <= len(shapes):
                yield ("spatial", shapes[start:end]), start, end


def joint_execution(tasks, schedules, caps, practice_lengths=(1,)):
    """Replay and collect all exercise occurrences, indexed by signature or practice shape."""
    lengths = tuple(sorted(set(practice_lengths)))
    if any(length < 1 for length in lengths):
        raise ValueError("practice lengths must be positive")
    signatures = {task.signature for task in tasks}
    if not signatures or set(schedules) != signatures:
        raise ValueError("provide exactly one schedule per public signature")

    tables = set().union(*(_footprint(block)[2] for block in schedules.values()))
    description = description_units(schedules)
    if description > caps.max_description:
        raise ValueError("description exceeds cap")
    ticks = area = 0
    corners = {}
    required = defaultdict(list)
    rehearsal = defaultdict(list)
    witnesses = defaultdict(set)
    used_rows = defaultdict(set)
    for task in tasks:
        signature = task.signature
        if corners.setdefault(signature, task.start_corner) != task.start_corner:
            raise ValueError("a signature must have one starting corner")
        for case in task.cases:
            trace = run(schedules[signature], case.board, task.start_corner, caps)
            if trace.error is not None:
                raise ValueError(trace.error)
            if not case.accepts(trace.board):
                raise ValueError("answer mismatch")
            ticks += trace.ticks
            height, width = case.board.shape
            area = max(area, height * width)
            script = trace.positions
            required[signature].append(script)
            prompt = signature, case.board
            for pos in script:
                if pos.action is not None:
                    relation, _, row = pos.action
                    used_rows[relation].add(row)
            shapes = tuple(pos.shape for pos in script)
            actions = tuple(pos.action[:2] if pos.action is not None else None for pos in script)
            for key, start, end in _practice_windows(shapes, actions, lengths):
                rehearsal[key].append(script[start:end])
                witnesses[key].add(prompt)

    if set(required) != signatures:
        raise ValueError("each signature requires cases")
    if any(relation.rows != used_rows[relation] for relation in tables):
        raise ValueError("a stored row is unused")
    return Execution(
        {key: _vertex(exercises) for key, exercises in required.items()},
        {key: _vertex(exercises, key[0] == "action")
         for key, exercises in rehearsal.items() if len(witnesses[key]) >= 2},
        description, ticks, area,
    )


def _coverage(exercise, grant, script=None):
    """Return masks for whole positions and individual support units."""
    whole = facts = 0
    if grant.single_action:
        for i, pos in enumerate(exercise):
            if pos.action in grant.patterns:
                whole |= 1 << i
    else:
        if script is None:
            script = tuple(pos.pattern for pos in exercise)
        for length in {len(pattern) for pattern in grant.patterns} - {0}:
            for i in range(len(script) - length + 1):
                if script[i:i + length] in grant.patterns:
                    whole |= ((1 << length) - 1) << i
    for i, pos in enumerate(exercise):
        if pos.action is not None and (pos.action[0], pos.action[2]) in grant.facts:
            facts |= 1 << i
    return whole, facts


def _cost(weights, cold, coverage, rho):
    whole, facts = coverage
    saved = 0
    while whole:
        bit = whole & -whole
        saved += weights[bit.bit_length() - 1]
        whole ^= bit
    return cold - (1 - rho) * (saved + facts.bit_count())


def exercise_cost(exercise, mastered, rho):
    """Price one exercise body, including the deliberate entry."""
    script = tuple(pos.pattern for pos in exercise)
    weights = tuple(pos.cold for pos in exercise)
    whole = facts = 0
    for grant in mastered:
        positions, support = _coverage(exercise, grant, script)
        whole |= positions
        facts |= support
    return _cost(weights, 1 + sum(weights), (whole, facts & ~whole), rho)


def peak_load(vertex, mastered, rho):
    grants = tuple(mastered)
    return max(exercise_cost(exercise, grants, rho) for exercise in vertex.exercises)


def lower_bound(prices, *, description=0, ticks=0, area=0, stages=0, covers=0,
                breadth=0, peaks=()):
    """Price forced quantities and optimistic prepared peak loads."""
    return Fraction(
        prices.b * description + prices.t * ticks + prices.p * area
        + prices.s * stages + prices.e * covers + prices.alpha * breadth
        + prices.gamma * sum(max(0, peak - prices.c) for peak in peaks)
    )


def evaluate(tasks, solution, caps, prices, practice_lengths=(1,)):
    """Check a proposed order by replay and return its exact score."""
    execution = joint_execution(tasks, solution.schedules, caps, practice_lengths)
    vertices = dict(execution.tasks)
    for key in solution.practices:
        if key not in execution.practices:
            raise ValueError("practice is ineligible")
        vertices[key] = execution.practices[key]

    parents = {key: set() for key in vertices}
    for a, b in solution.edges:
        if a not in vertices or b not in vertices:
            raise ValueError("edge endpoint is absent")
        parents[b].add(a)

    ancestors = {}
    peaks = []
    while len(ancestors) < len(vertices):
        ready = [key for key in vertices if key not in ancestors and parents[key] <= ancestors.keys()]
        if not ready:
            raise ValueError("prerequisites must be acyclic")
        for key in ready:
            direct = parents[key]
            indirect = set().union(*(ancestors[parent] for parent in direct))
            if direct & indirect:
                raise ValueError("a prerequisite edge is not a cover")
            earlier = direct | indirect
            ancestors[key] = earlier
            vertex = vertices[key]
            peak = peak_load(vertex, (vertices[a] for a in earlier), prices.rho)
            if peak > prices.H:
                raise ValueError("peak load exceeds ceiling")
            for parent in direct:
                withdrawn = peak_load(vertex, (vertices[a] for a in earlier - {parent}), prices.rho)
                if withdrawn <= peak:
                    raise ValueError("cover does not strictly improve peak load")
            peaks.append(peak)

    if not solution.practices <= set().union(*(ancestors[key] for key in execution.tasks)):
        raise ValueError("a practice is not an ancestor of any task")
    return lower_bound(
        prices, description=execution.description, ticks=execution.ticks, area=execution.area,
        stages=len(vertices), covers=len(solution.edges), peaks=peaks,
        breadth=sum(vertex.breadth for vertex in vertices.values()),
    )


def verify(tasks, solution, caps, prices, practice_lengths=(1,)):
    """Replay the proposed solution and check its claimed exact score."""
    if solution is None or not isinstance(solution.J, Fraction):
        return False
    try:
        return evaluate(tasks, solution, caps, prices, practice_lengths) == solution.J
    except ValueError:
        return False


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def optimal_dag(tasks, schedules, caps, prices, practice_lengths=(1,), *,
                upper_bound=None, _check_budget=None, _on_solution=None):
    """Find the exact minimum for fixed schedules, below an optional strict bound."""
    practice_lengths = tuple(sorted(set(practice_lengths)))
    try:
        execution = joint_execution(tasks, schedules, caps, practice_lengths)
    except ValueError:
        return None
    names = tuple(chain(execution.tasks, execution.practices))
    vertices = tuple(chain(execution.tasks.values(), execution.practices.values()))
    tasks_mask = (1 << len(execution.tasks)) - 1
    all_mask = (1 << len(vertices)) - 1

    physical = lower_bound(
        prices, description=execution.description, ticks=execution.ticks, area=execution.area,
    )
    base = tuple(prices.s + prices.alpha * v.breadth for v in vertices)
    data = []
    possible = [0] * len(vertices)
    for i, vertex in enumerate(vertices):
        exercises = []
        for exercise in vertex.exercises:
            script = tuple(pos.pattern for pos in exercise)
            weights = tuple(pos.cold for pos in exercise)
            positive = sum(1 << j for j, weight in enumerate(weights) if weight)
            covers = []
            for j, grant in enumerate(vertices):
                whole, facts = (0, 0) if i == j else _coverage(exercise, grant, script)
                possible[i] |= (1 << j) if (whole & positive or facts) else 0
                covers.append((whole, facts))
            exercises.append((weights, 1 + sum(weights), tuple(covers)))
        # Repeated exercise observations can affect deployment, but not the peak.
        data.append(tuple(set(exercises)))

    @lru_cache(maxsize=None)
    def peak(i, ancestors):
        costs = []
        for weights, cold, covers in data[i]:
            whole = facts = 0
            for j in _bits(ancestors):
                positions, support = covers[j]
                whole |= positions
                facts |= support
            costs.append(_cost(weights, cold, (whole, facts & ~whole), prices.rho))
        return max(costs)

    optimistic = tuple(peak(i, possible[i]) for i in range(len(vertices)))
    if any(optimistic[i] > prices.H for i in _bits(tasks_mask)):
        return None
    task_floor = tuple(
        base[i] + prices.gamma * max(0, optimistic[i] - prices.c)
        + prices.e * (peak(i, 0) > prices.H)
        for i in _bits(tasks_mask)
    )
    incumbent = upper_bound
    best = None
    visited = set()
    earlier = [-1] * len(vertices)
    incoming = [0] * len(vertices)

    def antichains(pool):
        # The maximal elements of a down-set are exactly its incoming covers.
        if not pool:
            yield 0, 0
            return
        i = (pool & -pool).bit_length() - 1
        rest = pool ^ (1 << i)
        incomparable = rest & ~earlier[i]
        for j in _bits(incomparable):
            if earlier[j] & (1 << i):
                incomparable ^= 1 << j
        for direct, indirect in antichains(incomparable):
            yield direct | (1 << i), indirect | earlier[i] | (1 << i)
        yield from antichains(rest)

    def search(placed, cost):
        nonlocal incumbent, best
        if _check_budget is not None:
            _check_budget()
        remaining = tasks_mask & ~placed
        bound = cost + sum(task_floor[i] for i in _bits(remaining))
        if incumbent is not None and bound >= incumbent:
            return
        if not remaining:
            useful = 0
            for i in _bits(tasks_mask):
                useful |= earlier[i]
            optional = placed & ~tasks_mask
            if optional & ~useful:
                return
            incumbent = cost
            best = Solution(
                dict(schedules), frozenset(names[i] for i in _bits(optional)),
                frozenset((names[j], names[i]) for i in _bits(placed) for j in _bits(incoming[i])),
                Fraction(cost),
            )
            if _on_solution is not None:
                _on_solution(best)
            return

        state = tuple(earlier)
        if state in visited:
            return
        # The same ancestor sets can arise from different topological orders.
        visited.add(state)
        for i in _bits(all_mask & ~placed):
            if optimistic[i] > prices.H or peak(i, placed & possible[i]) > prices.H:
                continue
            for direct, ancestors in antichains(placed & possible[i]):
                load = peak(i, ancestors)
                if load > prices.H or any(peak(i, ancestors ^ (1 << j)) <= load for j in _bits(direct)):
                    continue
                earlier[i] = ancestors
                incoming[i] = direct
                charge = base[i] + prices.e * direct.bit_count() + prices.gamma * max(0, load - prices.c)
                search(placed | (1 << i), cost + charge)
                earlier[i] = -1

    search(0, physical)
    return best
