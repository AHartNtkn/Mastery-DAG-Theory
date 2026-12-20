"""Exact mastery DAG optimization using M3's component lemma."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import inf
from types import MappingProxyType
from typing import Callable, Generic, Iterable, Iterator, Mapping, Protocol, Sequence, TypeAlias, TypeVar

from .candidates import Candidate
from .dag import Budgets, MasteryDAG, Rational, ValidationReport, validate_dag
from .effort import Accounting, Cost, DEFAULT_PARAMS, EffortParams, learn, solve
from .spec import Request
from .trace import Observations

Graph = TypeVar("Graph")
Report = TypeVar("Report")
Mask: TypeAlias = int
IndexEdge: TypeAlias = tuple[int, int]
OrderKey: TypeAlias = tuple[int, Fraction, tuple[IndexEdge, ...]]
CanonicalKey: TypeAlias = tuple[
    Fraction, int, int, int, Fraction, Fraction, tuple[int, ...], tuple[IndexEdge, ...],
]


@dataclass(frozen=True, init=False)
class ObjectiveWeights:
    w_V: Fraction
    w_E: Fraction
    w_L: Fraction
    w_D: Fraction
    task_weights: Mapping[Request, Fraction] | None

    def __init__(
        self, w_V: Rational, w_E: Rational, w_L: Rational, w_D: Rational,
        task_weights: Mapping[Request, Rational] | None = None,
    ) -> None:
        weights = (w_V, w_E, w_L, w_D)
        if any(type(value) not in (int, Fraction) or value < 0 for value in weights) or not any(weights):
            raise ValueError("Objective weights must be nonnegative rationals with at least one positive")
        for field, value in zip(("w_V", "w_E", "w_L", "w_D"), weights):
            object.__setattr__(self, field, Fraction(value))
        if task_weights is not None:
            if not isinstance(task_weights, Mapping) or any(
                not isinstance(request, Request) or type(value) not in (int, Fraction) or value <= 0
                for request, value in task_weights.items()
            ):
                raise ValueError("Task weights must be positive rationals keyed by Request identities")
            task_weights = MappingProxyType({q: Fraction(value) for q, value in task_weights.items()})
        object.__setattr__(self, "task_weights", task_weights)

    def weights_for(self, observed: Observations) -> Mapping[Request, Fraction]:
        requests = observed.space.specification.requests
        if self.task_weights is None:
            return MappingProxyType(dict.fromkeys(requests, Fraction(1)))
        missing = [request.name for request in requests if request not in self.task_weights]
        extra = [request.name for request in self.task_weights if request not in requests]
        if missing or extra:
            raise ValueError(f"Task weights must index every task. Missing {missing}, extra {extra}")
        return MappingProxyType({q: self.task_weights[q] for q in requests})


def description_bits(h: int, n: int, e: int) -> int:
    """Length of M3's prefix code relative to a dictionary of h identities."""
    def width(count: int) -> int:
        return (max(1, count) - 1).bit_length()

    return width(h + 1) + width(h * h + 1) + n * width(h) + 2 * e * width(n)


@dataclass(frozen=True)
class _Projection:
    task: int
    required: Mask
    allowed: Mask


@dataclass(frozen=True)
class _TaskClosed:
    task: int


@dataclass(frozen=True)
class _StepClosed:
    skill: int
    cost: Fraction


@dataclass(frozen=True)
class _Conflict:
    pass


@dataclass(frozen=True)
class _Branch:
    skill: int
    absent: _Decision
    present: _Decision


_Decision: TypeAlias = _TaskClosed | _StepClosed | _Conflict | _Branch


@dataclass(frozen=True)
class InfeasibilityCertificate:
    """Root task projections and a closed tree, indexed by the supplied observations."""

    propagations: tuple[_Projection, ...]
    root: _Decision


@dataclass(frozen=True)
class OptimalResult(Generic[Graph, Report]):
    feasible: bool
    dag: Graph | None = None
    report: Report | None = None
    objective: Fraction | None = None
    n: int | None = None
    e: int | None = None
    r: int | None = None
    L: Fraction | None = None
    D: Fraction | None = None
    bits: int | None = None
    key: CanonicalKey | None = None
    certificate: InfeasibilityCertificate | None = None


def _indices(mask: Mask) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _subsets(required: Mask, allowed: Mask) -> Iterator[Mask]:
    free = allowed & ~required
    subset = 0
    while True:
        yield required | subset
        if subset == free:
            return
        subset = (subset - free) & free


def _mask(indices: Iterable[int]) -> Mask:
    result = 0
    for index in indices:
        result |= 1 << index
    return result


def _task_supports(observed: Observations) -> tuple[Mask, ...]:
    masks_by_cue = {}
    for i, skill in enumerate(observed.candidates):
        masks_by_cue[skill.cue] = masks_by_cue.get(skill.cue, 0) | (1 << i)
    supports = []
    for task in observed.space.specification.requests:
        support = 0
        for traces in observed.target_runs[task]:
            for trace in traces:
                if trace.answer is not None:
                    for frame in trace.frames():
                        support |= masks_by_cue[frame.candidate.cue]
        supports.append(support)
    return tuple(supports)


def _task_order(supports: tuple[Mask, ...]) -> list[int]:
    return sorted(range(len(supports)), key=lambda q: supports[q].bit_count())


class _Costs:
    """Compile M1 accounting once and cache costs at their projected masks."""

    def __init__(self, observed: Observations, params: EffortParams) -> None:
        self.candidates = observed.candidates
        self.index = {skill: i for i, skill in enumerate(self.candidates)}
        self.requests = observed.space.specification.requests
        self.replays = tuple(
            tuple(tuple(Accounting.from_trace(trace, params) for trace in traces)
                  for traces in observed.replays[skill].values())
            for skill in self.candidates
        )
        self.helpers = tuple(
            _mask(self.index[label] for group in contexts for stats in group for label, _ in stats.local
                  if label != skill)
            for skill, contexts in zip(self.candidates, self.replays)
        )
        self.supports = _task_supports(observed)
        self.routes = tuple(
            tuple(tuple(
                (_mask(self.index[frame.candidate] for frame in trace.attempts), Accounting.from_trace(trace, params))
                for trace in traces if trace.answer is not None
            ) for traces in observed.target_runs[q])
            for q in self.requests
        )
        self.learn_cache: dict[tuple[int, Mask], Fraction] = {}
        self.task_cache: dict[tuple[int, Mask], tuple[Cost, Cost]] = {}

    def selected(self, mask: Mask) -> frozenset[Candidate]:
        return frozenset(self.candidates[i] for i in _indices(mask))

    def learning(self, skill: int, preparation: Mask) -> Fraction:
        active = preparation & self.helpers[skill]
        key = skill, active
        if key not in self.learn_cache:
            selected = self.selected(active)
            self.learn_cache[key] = max(
                min(stats.work(selected) for stats in group) for group in self.replays[skill]
            )
        return self.learn_cache[key]

    def task(self, q: int, vertices: Mask) -> tuple[Cost, Cost]:
        active = vertices & self.supports[q]
        key = q, active
        if key not in self.task_cache:
            selected = self.selected(active)
            minima = tuple(
                min((stats.price(selected).total for outer, stats in group if outer & active == outer), default=inf)
                for group in self.routes[q]
            )
            worst = max(minima)
            masses = self.requests[q].masses
            assert masses is not None
            mean = inf if worst == inf else sum(
                (mass * cost for mass, cost in zip(masses, minima)), Fraction()
            )
            self.task_cache[key] = worst, mean
        return self.task_cache[key]


class _SearchCosts(Protocol):
    @property
    def candidates(self) -> Sequence[object]: ...

    @property
    def requests(self) -> tuple[Request, ...]: ...

    @property
    def helpers(self) -> tuple[Mask, ...]: ...

    @property
    def supports(self) -> tuple[Mask, ...]: ...

    def learning(self, skill: int, preparation: Mask) -> Fraction: ...

    def task(self, q: int, vertices: Mask) -> tuple[Cost, Cost]: ...


def _forced_masks(rows: Iterable[Mask], required: Mask, allowed: Mask, support: Mask) -> tuple[Mask, Mask]:
    intersection, union = support, 0
    for mask in rows:
        intersection &= mask
        union |= mask
    return required | intersection, allowed & (~support | union)


def _weighted_mean(mean: Cost, weight: Fraction) -> Fraction:
    # A passing row has finite costs at every input.
    assert isinstance(mean, Fraction)
    return weight * mean


def _within(required: Mask, allowed: Mask, mask: Mask) -> bool:
    return required & mask == required and mask & allowed == mask


def _components(vertices: Mask, links: list[Mask]) -> Iterator[Mask]:
    remaining = vertices
    while remaining:
        pending = remaining & -remaining
        component = 0
        while pending:
            component |= pending
            neighbors = 0
            for i in _indices(pending):
                neighbors |= links[i]
            pending = neighbors & remaining & ~component
        yield component
        remaining ^= component


def _link(links: list[Mask], x: int, s: int) -> None:
    links[x] |= 1 << s
    links[s] |= 1 << x


def _closure(vertices: tuple[int, ...], edges: Iterable[IndexEdge]) -> dict[int, Mask]:
    predecessors = dict.fromkeys(vertices, 0)
    for x, s in edges:
        predecessors[s] |= 1 << x
    for x in vertices:
        for s in vertices:
            if predecessors[s] & (1 << x):
                predecessors[s] |= predecessors[x]
    return predecessors


def _covers(predecessors: Mapping[int, Mask]) -> tuple[IndexEdge, ...]:
    edges = []
    for s, ancestors in predecessors.items():
        maximal = ancestors
        for x in _indices(ancestors):
            maximal &= ~predecessors[x]
        edges.extend((x, s) for x in _indices(maximal))
    return tuple(sorted(edges))


def _tree_orientations(vertices: tuple[int, ...]) -> Iterator[tuple[IndexEdge, ...]]:
    root, *children = vertices
    choices = (tuple(v for v in vertices if v != child) for child in children)
    for assignment in product(*choices):
        parents = dict(zip(children, assignment))
        reached = {root}
        for child in children:
            path: set[int] = set()
            while child not in reached and child not in path:
                path.add(child)
                child = parents[child]
            if child in path:
                break
            reached.update(path)
        else:
            for directions in product((False, True), repeat=len(children)):
                yield tuple((x, s) if forward else (s, x)
                            for x, s, forward in zip(assignment, children, directions))


def _reconstruct(
    block: Mask, costs: _SearchCosts, budget: Fraction, learning_priced: bool,
) -> OrderKey:
    vertices = tuple(_indices(block))
    limits = {s: costs.learning(s, block) if learning_priced else budget for s in vertices}
    forced = _closure(vertices, (
        (x, s) for s in vertices for x in _indices(block & costs.helpers[s])
        if costs.learning(s, block ^ (1 << x)) > limits[s]
    ))
    # A passing order includes F and at least one minimum-size addition at
    # every vertex. Unique additions determine every pair if this bound is met.
    minimum = {}
    for s in vertices:
        available = tuple(_indices(block & costs.helpers[s] & ~forced[s]))
        for size in range(len(available) + 1):
            preparations = (forced[s] | _mask(group) for group in combinations(available, size))
            passing = tuple(prep for prep in preparations if costs.learning(s, prep) <= limits[s])
            if passing:
                if len(passing) == 1:
                    minimum[s] = passing[0]
                break
    if len(minimum) == len(vertices) and all(
        not ancestors & (1 << s) and all(not minimum[x] & ~ancestors for x in _indices(ancestors))
        for s, ancestors in minimum.items()
    ):
        covers = _covers(minimum)
        if len(covers) == len(vertices) - 1:
            links = [0] * len(costs.candidates)
            for x, s in covers:
                _link(links, x, s)
            if next(_components(block, links)) == block:
                return (
                    sum(mask.bit_count() for mask in minimum.values()),
                    sum((costs.learning(s, prep) for s, prep in minimum.items()), Fraction()),
                    covers,
                )

    best: OrderKey | None = None
    for edges in _tree_orientations(vertices):
        predecessors = _closure(vertices, edges)
        if any(forced[s] & ~predecessors[s] for s in vertices):
            continue
        r = sum(mask.bit_count() for mask in predecessors.values())
        if best is not None and r > best[0]:
            continue
        prices = tuple(costs.learning(s, predecessors[s]) for s in vertices)
        if any(price > limits[s] for s, price in zip(vertices, prices)):
            continue
        key = r, sum(prices, Fraction()), tuple(sorted(edges))
        if best is None or key < best:
            best = key
    if best is None:
        raise RuntimeError("An affordable component must admit a chain in increasing helper order")
    return best


def _merge_orders(orders: Iterable[OrderKey]) -> OrderKey:
    r, total, edges = 0, Fraction(), []
    for pairs, learning, covers in orders:
        r += pairs
        total += learning
        edges.extend(covers)
    return r, total, tuple(sorted(edges))


def _partition_component(
    component: Mask, vertices: Mask, links: list[Mask], costs: _SearchCosts,
    budget: Fraction, weights: ObjectiveWeights,
) -> OrderKey:
    forced = [0] * len(links)
    for s in _indices(component):
        for x in _indices(component & costs.helpers[s]):
            if costs.learning(s, vertices ^ (1 << x)) > budget:
                _link(forced, x, s)
    atoms = tuple(_components(component, forced))
    placed = [0]
    for atom in atoms:
        placed.append(placed[-1] + atom.bit_count())
    relaxed_L = sum((costs.learning(s, vertices) for s in _indices(component)), Fraction())
    block_costs: dict[Mask, Fraction | None] = {}
    best: tuple[Fraction, int] | None = None
    minima: list[tuple[Mask, ...]] = []
    stack: list[tuple[int, tuple[Mask, ...]]] = [(0, ())]
    while stack:
        index, blocks = stack.pop()
        # Each unplaced atom can create at most one new block. The current
        # excess of vertices over blocks is already committed to covers.
        e = placed[index] - len(blocks)
        lower = weights.w_E * e + weights.w_L * relaxed_L, e
        if best is not None and lower > best:
            continue
        if index < len(atoms):
            atom = atoms[index]
            stack.append((index + 1, (*blocks, atom)))
            for j, block in enumerate(blocks):
                stack.append((index + 1, (*blocks[:j], block | atom, *blocks[j + 1:])))
            continue
        total = Fraction()
        for block in blocks:
            if block not in block_costs:
                prices = tuple(costs.learning(s, block) for s in _indices(block))
                block_costs[block] = (
                    sum(prices, Fraction())
                    if max(prices) <= budget and next(_components(block, links)) == block else None
                )
            price = block_costs[block]
            if price is None:
                break
            total += price
        else:
            key = weights.w_E * e + weights.w_L * total, e
            if best is None or key < best:
                best, minima = key, []
            if key == best:
                minima.append(blocks)

    reconstructed: dict[Mask, OrderKey] = {}
    for partition in minima:
        for block in partition:
            if block not in reconstructed:
                reconstructed[block] = _reconstruct(block, costs, budget, weights.w_L > 0)
    return min(_merge_orders(reconstructed[block] for block in partition) for partition in minima)


def _fixed_key(
    vertices: Mask, costs: _SearchCosts, budget: Fraction, weights: ObjectiveWeights, D: Fraction,
) -> CanonicalKey:
    links = [0] * len(costs.candidates)
    for s in _indices(vertices):
        for x in _indices(vertices & costs.helpers[s]):
            _link(links, x, s)
    r, L, edges = _merge_orders(
        _partition_component(component, vertices, links, costs, budget, weights)
        for component in _components(vertices, links)
    )
    n, e = vertices.bit_count(), len(edges)
    J = weights.w_V * n + weights.w_E * e + weights.w_L * L + weights.w_D * D
    return J, n, e, r, L, D, tuple(_indices(vertices)), edges


def _validated_result(
    observed: Observations, budgets: Budgets, params: EffortParams,
    alphas: Mapping[Request, Fraction], key: CanonicalKey,
) -> OptimalResult:
    J, n, e, r, L, D, vertices, edges = key
    candidates = observed.candidates
    dag = MasteryDAG(observed, (candidates[i] for i in vertices),
                     ((candidates[x], candidates[s]) for x, s in edges))
    report = validate_dag(observed, dag, budgets, params)
    if (
        not report.admissible or dag.edges != report.covers or len(dag.transitive_closure) != r
        or report.total_learn_effort != L
        or sum((_weighted_mean(report.task_solutions[q].mean, alphas[q]) for q in alphas), Fraction()) != D
    ):
        raise RuntimeError("Constructed optimum disagrees with M2 validation")
    return OptimalResult(
        feasible=True, dag=dag, report=report, objective=J, n=n, e=e, r=r, L=L, D=D,
        bits=description_bits(len(candidates), n, e), key=key,
    )


def solve_fixed_repertoire(
    observed: Observations, vertices: Iterable[Candidate], budgets: Budgets,
    weights: ObjectiveWeights, params: EffortParams = DEFAULT_PARAMS,
) -> OptimalResult | None:
    """Return the canonical optimum on exactly these vertices, or None if they are infeasible."""
    bounds = budgets.bounds_for(observed)
    alphas = weights.weights_for(observed)
    costs = _Costs(observed, params)
    selected = frozenset(vertices)
    if selected - costs.index.keys():
        raise ValueError("Repertoire contains unknown candidate identities")
    mask = _mask(costs.index[skill] for skill in selected)
    if any(costs.learning(s, mask) > budgets.learn_budget for s in _indices(mask)):
        return None
    D = Fraction()
    for index, q in enumerate(costs.requests):
        worst, mean = costs.task(index, mask)
        if worst > bounds[q]:
            return None
        D += _weighted_mean(mean, alphas[q])
    key = _fixed_key(mask, costs, budgets.learn_budget, weights, D)
    return _validated_result(observed, budgets, params, alphas, key)


def construct_optimal_dag(
    observed: Observations, budgets: Budgets, weights: ObjectiveWeights,
    params: EffortParams = DEFAULT_PARAMS,
) -> OptimalResult:
    """Find the exact global optimum, or certify that each repertoire is infeasible."""
    bounds = budgets.bounds_for(observed)
    alphas = weights.weights_for(observed)
    costs = _Costs(observed, params)
    return _search(
        costs, budgets.learn_budget, weights, bounds, alphas,
        lambda key: _validated_result(observed, budgets, params, alphas, key),
    )


def _search(
    costs: _SearchCosts, budget: Fraction, weights: ObjectiveWeights,
    bounds: Mapping[Request, Fraction], alphas: Mapping[Request, Fraction],
    validate: Callable[[CanonicalKey], OptimalResult[Graph, Report]],
) -> OptimalResult[Graph, Report]:
    required, allowed = 0, (1 << len(costs.candidates)) - 1
    projections = []
    tables: dict[int, list[tuple[Mask, Fraction]]] = {}
    for q in _task_order(costs.supports):
        support = costs.supports[q]
        projection = _Projection(q, required & support, allowed & support)
        projections.append(projection)
        rows = []
        request = costs.requests[q]
        for mask in _subsets(projection.required, projection.allowed):
            worst, mean = costs.task(q, mask)
            if worst <= bounds[request]:
                rows.append((mask, _weighted_mean(mean, alphas[request])))
        if not rows:
            return OptimalResult(False, certificate=InfeasibilityCertificate(tuple(projections), _TaskClosed(q)))
        tables[q] = rows
        required, allowed = _forced_masks((mask for mask, _ in rows), required, allowed, support)

    root = required, allowed
    pending = [root]
    decisions: dict[tuple[Mask, Mask], _Decision | int] = {}
    best: CanonicalKey | None = None
    while pending:
        required, allowed = state = pending.pop()
        if required & ~allowed:
            if best is None:
                decisions[state] = _Conflict()
            continue
        step_sum = Fraction()
        for s in _indices(required):
            price = costs.learning(s, allowed)
            if price > budget:
                if best is None:
                    decisions[state] = _StepClosed(s, price)
                break
            step_sum += price
        else:
            D = Fraction()
            for q, rows in tables.items():
                support = costs.supports[q]
                minimum = min((mean for mask, mean in rows if _within(required & support, allowed & support, mask)),
                              default=None)
                if minimum is None:
                    if best is None:
                        decisions[state] = _TaskClosed(q)
                    break
                D += minimum
            else:
                lower = weights.w_V * required.bit_count() + weights.w_L * step_sum + weights.w_D * D
                # Equal objectives can still improve the rest of the canonical key.
                if best is not None and lower > best[0]:
                    continue
                if required == allowed:
                    key = _fixed_key(required, costs, budget, weights, D)
                    if best is None or key < best:
                        best = key
                        decisions.clear()
                    continue
                skill = next(_indices(allowed & ~required))
                bit = 1 << skill
                if best is None:
                    decisions[state] = skill
                pending.append((required | bit, allowed))
                pending.append((required, allowed ^ bit))

    if best is not None:
        return validate(best)
    # The depth-first visitation put each parent before its children. Build
    # the immutable certificate from the closed leaves back to the root.
    closed: dict[tuple[Mask, Mask], _Decision] = {}
    for (required, allowed), decision in reversed(decisions.items()):
        if isinstance(decision, int):
            bit = 1 << decision
            absent = closed.pop((required, allowed ^ bit))
            present = closed.pop((required | bit, allowed))
            decision = _Branch(decision, absent, present)
        closed[required, allowed] = decision
    return OptimalResult(False, certificate=InfeasibilityCertificate(tuple(projections), closed[root]))


def verify_infeasibility_certificate(
    observed: Observations, budgets: Budgets, certificate: InfeasibilityCertificate,
    params: EffortParams = DEFAULT_PARAMS,
) -> bool:
    """Replay projections and both children of every decision using native M1 queries."""
    candidates = observed.candidates

    def selected(mask: Mask) -> frozenset[Candidate]:
        return frozenset(candidates[i] for i in _indices(mask))

    def step(skill: int, mask: Mask) -> Fraction:
        return learn(observed, candidates[skill], selected(mask & ~(1 << skill)), params)

    def passing(task: int, mask: Mask) -> bool:
        request = observed.space.specification.requests[task]
        return solve(observed, request, selected(mask), params).worst <= bounds[request]

    bounds = budgets.bounds_for(observed)
    return _verify_certificate(
        certificate, len(candidates), _task_supports(observed), budgets.learn_budget, step, passing,
    )


def _verify_certificate(
    certificate: InfeasibilityCertificate, count: int, supports: tuple[Mask, ...], budget: Fraction,
    step: Callable[[int, Mask], Fraction], passing: Callable[[int, Mask], bool],
) -> bool:
    if not isinstance(certificate, InfeasibilityCertificate):
        return False
    order = _task_order(supports)
    if len(certificate.propagations) > len(order):
        return False
    required, allowed = 0, (1 << count) - 1
    tables: dict[int, list[Mask]] = {}
    for index, projection in enumerate(certificate.propagations):
        q = order[index]
        support = supports[q]
        if projection != _Projection(q, required & support, allowed & support):
            return False
        rows = [
            mask for mask in _subsets(projection.required, projection.allowed)
            if passing(q, mask)
        ]
        if not rows:
            return index + 1 == len(certificate.propagations) and certificate.root == _TaskClosed(q)
        tables[q] = rows
        required, allowed = _forced_masks(rows, required, allowed, support)
    if len(tables) != len(order):
        return False

    pending = [(required, allowed, certificate.root)]
    while pending:
        required, allowed, node = pending.pop()
        if isinstance(node, _Conflict):
            if not required & ~allowed:
                return False
        elif isinstance(node, _StepClosed):
            if type(node.skill) is not int or not 0 <= node.skill < count or not required & (1 << node.skill):
                return False
            price = step(node.skill, allowed)
            if price != node.cost or price <= budget:
                return False
        elif isinstance(node, _TaskClosed):
            if node.task not in tables:
                return False
            support = supports[node.task]
            if any(_within(required & support, allowed & support, mask) for mask in tables[node.task]):
                return False
        elif isinstance(node, _Branch):
            undecided = allowed & ~required
            if not undecided or node.skill != next(_indices(undecided)):
                return False
            bit = 1 << node.skill
            pending.append((required | bit, allowed, node.present))
            pending.append((required, allowed ^ bit, node.absent))
        else:
            return False
    return True
