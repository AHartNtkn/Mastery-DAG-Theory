"""Exact mastery DAG optimization over supported Hasse orders."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import inf
from types import MappingProxyType
from typing import Callable, Generic, Iterable, Iterator, Mapping, Protocol, Sequence, TypeAlias, TypeVar

from .candidates import Candidate
from .dag import Budgets, MasteryDAG, Rational, validate_dag
from .effort import Accounting, Cost, DEFAULT_PARAMS, EffortParams, learn, learning_charge, reference_load, solve
from .spec import Request
from .trace import Observations

Graph = TypeVar("Graph")
Report = TypeVar("Report")
Mask: TypeAlias = int
IndexEdge: TypeAlias = tuple[int, int]
OrderKey: TypeAlias = tuple[int, Fraction, tuple[IndexEdge, ...]]
CanonicalKey: TypeAlias = tuple[
    Fraction, int, int, Fraction, Fraction, int, tuple[int, ...], tuple[IndexEdge, ...],
]


@dataclass(frozen=True, init=False)
class ObjectiveWeights:
    w_V: Fraction
    w_R: Fraction
    w_L: Fraction
    w_D: Fraction
    task_weights: Mapping[Request, Fraction] | None

    def __init__(
        self, w_V: Rational, w_R: Rational, w_L: Rational, w_D: Rational,
        task_weights: Mapping[Request, Rational] | None = None,
    ) -> None:
        weights = (w_V, w_R, w_L, w_D)
        if any(type(value) not in (int, Fraction) or value < 0 for value in weights) or not any(weights):
            raise ValueError("Objective weights must be nonnegative rationals with at least one positive")
        for field, value in zip(("w_V", "w_R", "w_L", "w_D"), weights):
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


@dataclass(frozen=True)
class StructuralExhaustion:
    """The fixed repertoire has no passing supported Hasse order."""


_Decision: TypeAlias = _TaskClosed | _StepClosed | _Conflict | StructuralExhaustion | _Branch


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

    @property
    def Phi(self) -> Fraction | None:
        return None if self.key is None else self.key[3]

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
        self.params = params
        self.candidates = observed.candidates
        self.references = tuple(reference_load(observed, skill, params) for skill in self.candidates)
        self.index = {skill: i for i, skill in enumerate(self.candidates)}
        self.requests = observed.space.specification.requests
        self.replays = tuple(
            tuple(tuple(Accounting.from_trace(trace, params) for trace in traces)
                  for traces in observed.replays[skill].values())
            for skill in self.candidates
        )
        self.order_support = tuple(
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
        active = preparation & self.order_support[skill]
        key = skill, active
        if key not in self.learn_cache:
            selected = self.selected(active)
            self.learn_cache[key] = max(
                min(stats.work(selected) for stats in group) for group in self.replays[skill]
            )
        return self.learn_cache[key]

    def charge(self, skill: int, load: Fraction) -> Fraction:
        return learning_charge(load, self.references[skill], self.params)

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
    def order_support(self) -> tuple[Mask, ...]: ...

    @property
    def supports(self) -> tuple[Mask, ...]: ...

    def learning(self, skill: int, preparation: Mask) -> Fraction: ...

    def charge(self, skill: int, load: Fraction) -> Fraction: ...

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


def _topological_help(helpers: tuple[Mask, ...], vertices: Mask) -> tuple[int, ...] | None:
    order = []
    while vertices:
        head = next((s for s in _indices(vertices) if not helpers[s] & vertices), None)
        if head is None:
            return None
        order.append(head)
        vertices ^= 1 << head
    return tuple(order)


def _order_choices(
    vertices: Mask, helpers: tuple[Mask, ...], learning: Callable[[int, Mask], Fraction],
    budget: Fraction, culmination: tuple[IndexEdge, ...] = (),
    *, charge: Callable[[int, Fraction], Fraction],
) -> Iterator[OrderKey]:
    """Enumerate passing orders from support, independently of their objective."""
    ids = tuple(_indices(vertices))
    arcs = tuple((x, s) for s in ids for x in _indices(helpers[s] & vertices))
    possible = _closure(ids, arcs)
    obligations = tuple((x, s) for x, s in culmination if vertices & (1 << x))
    if any(not possible.get(s, 0) & (1 << x) for x, s in obligations):
        return

    forced = _closure(ids, (*obligations, *(
        (x, s) for x, s in arcs if learning(s, vertices & ~(1 << x)) > budget
    )))
    if any(prep & (1 << s) or prep & ~possible[s] or learning(s, possible[s]) > budget
           for s, prep in forced.items()):
        return

    order = _topological_help(helpers, vertices)
    if order is None:
        # Reciprocal support need not be reciprocal in a selected order.
        for mask in _subsets(0, (1 << len(arcs)) - 1):
            edges = tuple(sorted(arcs[i] for i in _indices(mask)))
            prep = _closure(ids, edges)
            if any(p & ((1 << s) | forced[s]) != forced[s] for s, p in prep.items()):
                continue
            if _covers(prep) != edges:
                continue
            prices = {s: learning(s, p) for s, p in prep.items()}
            if any(price > budget for price in prices.values()) or any(
                learning(s, prep[s] ^ (1 << x)) <= prices[s] for x, s in edges
            ):
                continue
            yield (
                sum(p.bit_count() for p in prep.values()),
                sum((charge(s, price) for s, price in prices.items()), Fraction()),
                edges,
            )
        return

    # Only possible earlier helpers can supply incoming covers. An antichain
    # uniquely determines the head's predecessor ideal.
    def incoming(s: int, prep: dict[int, Mask]) -> Iterator[tuple[Mask, Fraction, tuple[IndexEdge, ...]]]:
        available = helpers[s] & vertices
        pending = [(available, 0, 0)]
        while pending:
            remaining, tails, ancestors = pending.pop()
            if remaining:
                candidates = tuple(_indices(remaining))
                upper = ancestors | remaining
                for x in candidates:
                    upper |= prep[x]
                if forced[s] & ~upper:
                    continue
                # Consider larger ideals first so an inherited requirement can
                # be resolved before branching on its individual ancestors.
                x = max(candidates, key=lambda u: (prep[u].bit_count(), u))
                rest = remaining ^ (1 << x)
                incomparable = rest & ~prep[x] & ~_mask(u for u in candidates if prep[u] & (1 << x))
                pending.append((rest, tails, ancestors))
                pending.append((incomparable, tails | (1 << x), ancestors | prep[x] | (1 << x)))
                continue
            if forced[s] & ~ancestors:
                continue
            price = learning(s, ancestors)
            if price <= budget and all(
                learning(s, ancestors ^ (1 << x)) > price for x in _indices(tails)
            ):
                yield ancestors, charge(s, price), tuple((x, s) for x in _indices(tails))

    # The explicit stack keeps the depth independent of Python's recursion limit.
    prep: dict[int, Mask] = {}
    stack = [iter(((0, Fraction(), ()),))]
    totals = [(0, Fraction(), ())]
    while stack:
        choice = next(stack[-1], None)
        if choice is None:
            stack.pop()
            totals.pop()
            continue
        pos = len(stack) - 1
        ancestors, price, edges = choice
        r, Phi, previous = totals[-1]
        if pos:
            prep[order[pos - 1]] = ancestors
        total = r + ancestors.bit_count(), Phi + price, previous + edges
        if pos == len(order):
            yield total[0], total[1], tuple(sorted(total[2]))
        else:
            stack.append(incoming(order[pos], prep))
            totals.append(total)


def _objective(weights: ObjectiveWeights, n: int, r: int, Phi: Fraction, D: Fraction) -> Fraction:
    return weights.w_V * n + weights.w_R * r + weights.w_L * Phi + weights.w_D * D


def _fixed_key(
    vertices: Mask, costs: _SearchCosts, budget: Fraction, weights: ObjectiveWeights, D: Fraction,
    culmination: tuple[IndexEdge, ...] = (),
) -> CanonicalKey | None:
    helpers = costs.order_support
    links = [0] * len(costs.candidates)
    for s in _indices(vertices):
        for x in _indices(vertices & helpers[s]):
            _link(links, x, s)
    r, Phi, edges = 0, Fraction(), []
    for component in _components(vertices, links):
        choices = _order_choices(
            component, helpers, costs.learning, budget,
            tuple((x, s) for x, s in culmination if component & (1 << x)),
            charge=costs.charge,
        )
        best = min(choices, key=lambda row: (
            weights.w_R * row[0] + weights.w_L * row[1], row[0], row[1], len(row[2]), row[2],
        ), default=None)
        if best is None:
            return None
        r += best[0]
        Phi += best[1]
        edges.extend(best[2])
    n = vertices.bit_count()
    return _objective(weights, n, r, Phi, D), n, r, Phi, D, len(edges), tuple(_indices(vertices)), tuple(sorted(edges))


def _propagate_culmination(
    required: Mask, allowed: Mask, culmination: tuple[IndexEdge, ...],
) -> tuple[Mask, Mask]:
    for stage, full in culmination:
        if required & (1 << stage):
            required |= 1 << full
        if not allowed & (1 << full):
            allowed &= ~(1 << stage)
    return required, allowed


def _full_mask(count: int, culmination: tuple[IndexEdge, ...]) -> Mask:
    return ((1 << count) - 1) & ~_mask(stage for stage, _ in culmination)


def _validated_result(
    observed: Observations, budgets: Budgets, params: EffortParams,
    weights: ObjectiveWeights, key: CanonicalKey,
) -> OptimalResult:
    J, n, r, Phi, D, e, vertices, edges = key
    candidates = observed.candidates
    dag = MasteryDAG(observed, (candidates[i] for i in vertices),
                     ((candidates[x], candidates[s]) for x, s in edges))
    report = validate_dag(observed, dag, budgets, params)
    alphas = weights.weights_for(observed)
    if (
        not report.admissible or dag.edges != report.covers or len(dag.transitive_closure) != r
        or (len(dag.vertices), len(report.covers)) != (n, e) or report.Phi != Phi
        or J != _objective(weights, n, r, Phi, D)
        or sum((_weighted_mean(report.task_solutions[q].mean, alphas[q]) for q in alphas), Fraction()) != D
    ):
        raise RuntimeError("Constructed optimum disagrees with design validation")
    return OptimalResult(
        feasible=True, dag=dag, report=report, objective=J, n=n, e=e, r=r, L=report.total_learn_effort, D=D,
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
    return None if key is None else _validated_result(observed, budgets, params, weights, key)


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
        lambda key: _validated_result(observed, budgets, params, weights, key),
    )


def _search(
    costs: _SearchCosts, budget: Fraction, weights: ObjectiveWeights,
    bounds: Mapping[Request, Fraction], alphas: Mapping[Request, Fraction],
    validate: Callable[[CanonicalKey], OptimalResult[Graph, Report]],
    culmination: tuple[IndexEdge, ...] = (),
) -> OptimalResult[Graph, Report]:
    required, allowed = 0, (1 << len(costs.candidates)) - 1
    projections = []
    tables: dict[int, list[tuple[Mask, Fraction]]] = {}
    full = _full_mask(len(costs.candidates), culmination)
    supports = tuple(support & full for support in costs.supports)
    for q in _task_order(supports):
        support = supports[q]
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
        required, allowed = _propagate_culmination(required, allowed, culmination)

    root = required, allowed
    pending = [root]
    decisions: dict[tuple[Mask, Mask], _Decision | int] = {}
    best: CanonicalKey | None = None
    while pending:
        state = pending.pop()
        required, allowed = _propagate_culmination(*state, culmination)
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
            step_sum += costs.charge(s, price)
        else:
            D = Fraction()
            for q, rows in tables.items():
                support = supports[q]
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
                    key = _fixed_key(required, costs, budget, weights, D, culmination)
                    if key is None:
                        if best is None:
                            decisions[state] = StructuralExhaustion()
                    elif best is None or key < best:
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
    for state, decision in reversed(decisions.items()):
        required, allowed = _propagate_culmination(*state, culmination)
        if isinstance(decision, int):
            bit = 1 << decision
            absent = closed.pop((required, allowed ^ bit))
            present = closed.pop((required | bit, allowed))
            decision = _Branch(decision, absent, present)
        closed[state] = decision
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
    costs = _Costs(observed, params)
    return _verify_certificate(
        certificate, len(candidates), costs.supports, budgets.learn_budget, step, passing, costs.order_support,
        charge=costs.charge,
    )


def _verify_certificate(
    certificate: InfeasibilityCertificate, count: int, supports: tuple[Mask, ...], budget: Fraction,
    step: Callable[[int, Mask], Fraction], passing: Callable[[int, Mask], bool],
    helpers: tuple[Mask, ...], culmination: tuple[IndexEdge, ...] = (),
    *, charge: Callable[[int, Fraction], Fraction],
) -> bool:
    if not isinstance(certificate, InfeasibilityCertificate):
        return False
    full = _full_mask(count, culmination)
    supports = tuple(support & full for support in supports)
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
        required, allowed = _propagate_culmination(required, allowed, culmination)
    if len(tables) != len(order):
        return False

    pending = [(required, allowed, certificate.root)]
    while pending:
        required, allowed, node = pending.pop()
        required, allowed = _propagate_culmination(required, allowed, culmination)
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
        elif isinstance(node, StructuralExhaustion):
            if required != allowed or next(_order_choices(
                allowed, helpers, step, budget, culmination, charge=charge,
            ), None) is not None:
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
