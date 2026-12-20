"""Compulsory mastery orders and native readiness over fixed M1 observations."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from types import MappingProxyType
from typing import AbstractSet, Callable, Generic, Iterable, Mapping, Protocol, TypeAlias, TypeVar

from .candidates import Candidate
from .effort import (
    DEFAULT_PARAMS, Cost, EffortParams, InputSolution, Rational, Solution,
    excess_load, learn, learning_charge, reference_load, solve,
)
from .spec import Request
from .trace import Observations

TargetBounds: TypeAlias = Rational | Mapping[Request, Rational]


class _NamedSkill(Protocol):
    @property
    def name(self) -> str: ...


Skill = TypeVar("Skill", bound=_NamedSkill)
Order = TypeVar("Order", bound="_PrerequisiteOrder")
State: TypeAlias = frozenset[Skill]
Edge: TypeAlias = tuple[Skill, Skill]
Cycle: TypeAlias = tuple[Skill, ...]

def _positive(value: Rational, label: str) -> Fraction:
    if type(value) not in (int, Fraction) or value <= 0:
        raise ValueError(f"{label} must be a positive rational, got {value!r}")
    return Fraction(value)


@dataclass(frozen=True, init=False)
class Budgets:
    learn_budget: Fraction
    target_bounds: Fraction | Mapping[Request, Fraction]

    def __init__(self, learn_budget: Rational, target_bounds: TargetBounds) -> None:
        object.__setattr__(self, "learn_budget", _positive(learn_budget, "Learn budget"))
        bounds: Fraction | Mapping[Request, Fraction]
        if isinstance(target_bounds, Mapping):
            if any(not isinstance(request, Request) for request in target_bounds):
                raise ValueError("Target bounds must be keyed by Request identities")
            bounds = MappingProxyType({
                request: _positive(value, f"Target bound for {request.name}")
                for request, value in target_bounds.items()
            })
        else:
            bounds = _positive(target_bounds, "Target bound")
        object.__setattr__(self, "target_bounds", bounds)

    def bounds_for(self, observed: Observations) -> Mapping[Request, Fraction]:
        """Resolve a scalar broadcast or require exactly the declared request identities."""
        requests = observed.space.specification.requests
        bounds = self.target_bounds
        if not isinstance(bounds, Mapping):
            return MappingProxyType(dict.fromkeys(requests, bounds))
        missing = [request.name for request in requests if request not in bounds]
        extra = [request.name for request in bounds if request not in requests]
        if missing or extra:
            raise ValueError(f"Target bounds must index every task. Missing {missing}, extra {extra}")
        return MappingProxyType({request: bounds[request] for request in requests})


def _require_subset(selected: State[Skill], ground: AbstractSet[Skill], label: str) -> None:
    if unknown := selected - ground:
        names = ", ".join(sorted(skill.name for skill in unknown))
        raise ValueError(f"{label} contains unknown candidate identities: {names}")


def _topological_order(
    vertices: State[Skill], edges: frozenset[Edge[Skill]],
) -> tuple[list[Skill], dict[Skill, set[Skill]], Cycle[Skill] | None]:
    parents: dict[Skill, set[Skill]] = {skill: set() for skill in vertices}
    children: dict[Skill, set[Skill]] = {skill: set() for skill in vertices}
    for source, target in edges:
        parents[target].add(source)
        children[source].add(target)

    remaining = {skill: len(parents[skill]) for skill in vertices}
    ready = [skill for skill in remaining if remaining[skill] == 0]
    order = []
    while ready:
        skill = ready.pop()
        order.append(skill)
        del remaining[skill]
        for child in children[skill]:
            remaining[child] -= 1
            if remaining[child] == 0:
                ready.append(child)

    if not remaining:
        return order, parents, None

    # Every unprocessed vertex has an unprocessed parent. Following parents finds
    # a cycle even if the starting vertex is only downstream of one.
    path: list[Skill] = []
    positions: dict[Skill, int] = {}
    skill = next(iter(remaining))
    while skill not in positions:
        positions[skill] = len(path)
        path.append(skill)
        skill = next(parent for parent in parents[skill] if parent in remaining)
    return order, parents, (skill, *reversed(path[positions[skill]:]))


def _covers(predecessors: Mapping[Skill, State[Skill]]) -> frozenset[Edge[Skill]]:
    # The sources of covers are the maximal elements of each predecessor set.
    return frozenset(
        (source, target)
        for target, ancestors in predecessors.items()
        for source in ancestors.difference(*(predecessors[middle] for middle in ancestors))
    )


@dataclass(frozen=True, init=False)
class _PrerequisiteOrder(Generic[Skill]):
    """A labeled graph proposal, retaining a cycle witness for inadmissible inputs."""

    vertices: State[Skill]
    edges: frozenset[Edge[Skill]]
    cycle: Cycle[Skill] | None = field(compare=False)
    _predecessors: Mapping[Skill, State[Skill]] = field(repr=False, compare=False)
    _closure: frozenset[Edge[Skill]] = field(repr=False, compare=False)
    _hasse_edges: frozenset[Edge[Skill]] = field(repr=False, compare=False)

    def __init__(
        self, ground: Iterable[Skill], vertices: Iterable[Skill], edges: Iterable[Edge[Skill]] = (),
    ) -> None:
        candidates = {skill: skill for skill in ground}
        selected = frozenset(vertices)
        _require_subset(selected, frozenset(candidates), "Graph")
        selected = frozenset(candidates[skill] for skill in selected)
        edge_set = set()
        for source, target in edges:
            if source not in selected or target not in selected:
                raise ValueError(f"Edge endpoint outside the graph: {source.name} -> {target.name}")
            edge_set.add((candidates[source], candidates[target]))
        frozen_edges = frozenset(edge_set)

        order, parents, cycle = _topological_order(selected, frozen_edges)
        predecessors: dict[Skill, State[Skill]] = {}
        if cycle is None:
            for skill in order:
                predecessors[skill] = frozenset(parents[skill]).union(
                    *(predecessors[parent] for parent in parents[skill])
                )

        object.__setattr__(self, "vertices", selected)
        object.__setattr__(self, "edges", frozen_edges)
        object.__setattr__(self, "cycle", cycle)
        object.__setattr__(self, "_predecessors", MappingProxyType(predecessors))
        object.__setattr__(self, "_closure", frozenset(
            (source, target) for target, ancestors in predecessors.items() for source in ancestors
        ))
        object.__setattr__(self, "_hasse_edges", _covers(predecessors))

    def _require_order(self) -> None:
        if self.cycle is not None:
            raise ValueError("A cyclic graph has no strict prerequisite order")

    @property
    def transitive_closure(self) -> frozenset[Edge[Skill]]:
        self._require_order()
        return self._closure

    @property
    def hasse_edges(self) -> frozenset[Edge[Skill]]:
        self._require_order()
        return self._hasse_edges

    @property
    def covers(self) -> frozenset[Edge[Skill]]:
        return self.hasse_edges

    @property
    def transitively_redundant_edges(self) -> frozenset[Edge[Skill]]:
        return self.edges - self.hasse_edges

    def predecessors(self, skill: Skill) -> State[Skill]:
        self._require_order()
        return self._predecessors[skill]

    @property
    def foundations(self) -> State[Skill]:
        self._require_order()
        return frozenset(skill for skill, parents in self._predecessors.items() if not parents)

    def _frontier(self, mastered: State[Skill]) -> State[Skill]:
        return frozenset(skill for skill in self.vertices - mastered if self.predecessors(skill) <= mastered)

    def frontier(self, mastered: Iterable[Skill]) -> State[Skill]:
        self._require_order()
        selected = frozenset(mastered)
        _require_subset(selected, self.vertices, "Mastery state")
        if any(not self.predecessors(skill) <= selected for skill in selected):
            raise ValueError("Mastery state must be an order ideal")
        return self._frontier(selected)

    def ideals(self) -> frozenset[State[Skill]]:
        """Enumerate the order ideals by single-skill frontier additions."""
        self._require_order()
        states: set[State[Skill]] = {frozenset()}
        pending = deque(states)
        while pending:
            state = pending.popleft()
            for skill in self._frontier(state):
                following = state | {skill}
                if following not in states:
                    states.add(following)
                    pending.append(following)
        return frozenset(states)

    def restrict(self: Order, subset: Iterable[Skill]) -> Order:
        """Take the induced order on a subset and return its Hasse presentation."""
        self._require_order()
        selected = frozenset(subset)
        _require_subset(selected, self.vertices, "Restriction")
        predecessors = {skill: self.predecessors(skill) & selected for skill in selected}
        return self._with_order(selected, _covers(predecessors))

    def relax_cover(self: Order, source: Skill, target: Skill) -> Order:
        """Remove one comparable pair from the order and take the new covers."""
        if (source, target) not in self.hasse_edges:
            raise ValueError("Order relaxation requires a cover")
        predecessors = dict(self._predecessors)
        predecessors[target] -= {source}
        return self._with_order(self.vertices, _covers(predecessors))


    def _with_order(self: Order, vertices: State[Skill], edges: frozenset[Edge[Skill]]) -> Order:
        raise NotImplementedError


@dataclass(frozen=True, init=False)
class MasteryDAG(_PrerequisiteOrder[Candidate]):
    """A labeled graph proposal, retaining a cycle witness for inadmissible inputs."""

    _observed: Observations = field(repr=False, compare=False)

    def __init__(
        self, observed: Observations, vertices: Iterable[Candidate], edges: Iterable[Edge[Candidate]] = (),
    ) -> None:
        super().__init__(observed.candidates, vertices, edges)
        object.__setattr__(self, "_observed", observed)

    def _with_order(self, vertices: State[Candidate], edges: frozenset[Edge[Candidate]]) -> MasteryDAG:
        return MasteryDAG(self._observed, vertices, edges)


@dataclass(frozen=True)
class StepFailure(Generic[Skill]):
    skill: Skill
    preparation: State[Skill]
    cost: Fraction

    @property
    def foundation(self) -> bool:
        return not self.preparation


@dataclass(frozen=True)
class EffortRedundantCover(Generic[Skill]):
    edge: Edge[Skill]
    relaxed_cost: Fraction
    saving: Fraction
    rank_violation: bool

    @property
    def zero_saving(self) -> bool:
        return self.saving == 0


@dataclass(frozen=True)
class TaskFailure:
    request: Request
    bound: Fraction
    offending_inputs: tuple[InputSolution, ...]


@dataclass(frozen=True)
class ValidationReport(Generic[Skill]):
    """A cycle witness or the diagnostics for an acyclic proposal."""

    cycle: Cycle[Skill] | None
    step_costs: Mapping[Skill, Fraction]
    step_failures: tuple[StepFailure[Skill], ...]
    total_learn_effort: Fraction | None
    covers: frozenset[Edge[Skill]]
    transitively_redundant_edges: frozenset[Edge[Skill]]
    effort_redundant_covers: tuple[EffortRedundantCover[Skill], ...]
    task_solutions: Mapping[Request, Solution]
    task_failures: tuple[TaskFailure, ...]
    reference_loads: Mapping[Skill, Fraction]
    excess_loads: Mapping[Skill, Fraction]
    learning_charges: Mapping[Skill, Fraction]

    unsupported_covers: tuple[EffortRedundantCover[Skill], ...] = ()
    missing_culminations: tuple[Edge[Skill], ...] = ()
    non_preceding_stages: tuple[Edge[Skill], ...] = ()

    @property
    def total_reference_load(self) -> Fraction | None:
        return None if self.cycle is not None else sum(self.reference_loads.values(), Fraction())

    @property
    def total_excess_load(self) -> Fraction | None:
        return None if self.cycle is not None else sum(self.excess_loads.values(), Fraction())

    @property
    def total_learning_charge(self) -> Fraction | None:
        return None if self.cycle is not None else sum(self.learning_charges.values(), Fraction())

    @property
    def Phi(self) -> Fraction | None:
        return self.total_learning_charge

    @property
    def budget_feasible(self) -> bool:
        return self.cycle is None and not self.step_failures and not self.task_failures

    @property
    def admissible(self) -> bool:
        return self.budget_feasible and not (
            self.transitively_redundant_edges or self.unsupported_covers
            or self.missing_culminations or self.non_preceding_stages
        )


def validate_dag(
    observed: Observations, dag: MasteryDAG, budgets: Budgets, params: EffortParams = DEFAULT_PARAMS,
) -> ValidationReport[Candidate]:
    """Validate the budget-feasible, supported Hasse design."""
    return _validate_order(
        observed.candidates, dag, budgets, budgets.bounds_for(observed),
        lambda skill, prep: learn(observed, skill, prep, params),
        lambda request, mastered: solve(observed, request, mastered, params),
        lambda skill: observed.space.ranks[skill.operation],
        reference=lambda skill: reference_load(observed, skill, params), params=params,
    )


def _validate_order(
    ground: tuple[Skill, ...], dag: _PrerequisiteOrder[Skill], budgets: Budgets,
    bounds: Mapping[Request, Fraction],
    learning: Callable[[Skill, State[Skill]], Fraction],
    solving: Callable[[Request, State[Skill]], Solution],
    rank: Callable[[Skill], int | tuple[int, int]],
    report_type: type[ValidationReport[Skill]] = ValidationReport,
    *, reference: Callable[[Skill], Fraction], params: EffortParams,
    culmination: Iterable[Edge[Skill]] = (),
) -> ValidationReport[Skill]:
    _require_subset(dag.vertices, frozenset(ground), "Graph")
    if dag.cycle is not None:
        return report_type(
            dag.cycle, MappingProxyType({}), (), None, frozenset(), frozenset(), (),
            MappingProxyType({}), (), MappingProxyType({}), MappingProxyType({}), MappingProxyType({}),
        )

    preparations = {skill: dag.predecessors(skill) for skill in ground if skill in dag.vertices}
    step_costs = {skill: learning(skill, prep) for skill, prep in preparations.items()}
    references = {skill: reference(skill) for skill in preparations}
    excesses = {skill: excess_load(load, references[skill]) for skill, load in step_costs.items()}
    charges = {skill: learning_charge(load, references[skill], params) for skill, load in step_costs.items()}
    step_failures = tuple(
        StepFailure(skill, preparations[skill], cost)
        for skill, cost in step_costs.items() if cost > budgets.learn_budget
    )
    redundant, unsupported = [], []
    ids = {skill: i for i, skill in enumerate(ground)}
    covers = _covers(preparations)
    for source, target in sorted(covers, key=lambda edge: (ids[edge[0]], ids[edge[1]])):
        relaxed = learning(target, preparations[target] - {source})
        diagnostic = EffortRedundantCover(
            (source, target), relaxed, relaxed - step_costs[target], rank(source) >= rank(target),
        )
        if relaxed <= budgets.learn_budget:
            redundant.append(diagnostic)
        if diagnostic.saving <= 0:
            unsupported.append(diagnostic)

    missing, parallel = [], []
    for stage, full in culmination:
        if stage not in dag.vertices:
            continue
        if full not in dag.vertices:
            missing.append((stage, full))
        elif stage not in preparations[full]:
            parallel.append((stage, full))

    solutions = {request: solving(request, dag.vertices) for request in bounds}
    task_failures = tuple(
        TaskFailure(request, bounds[request], tuple(entry for entry in solution.inputs if entry.cost > bounds[request]))
        for request, solution in solutions.items() if solution.worst > bounds[request]
    )
    return report_type(
        None, MappingProxyType(step_costs), step_failures, sum(step_costs.values(), Fraction()),
        covers, dag.edges - covers, tuple(redundant),
        MappingProxyType(solutions), task_failures,
        MappingProxyType(references), MappingProxyType(excesses), MappingProxyType(charges), tuple(unsupported),
        tuple(missing), tuple(parallel),
    )


@dataclass(frozen=True)
class SkillRole:
    target_necessary: bool
    learning_necessary_in_order: bool
    non_blocking_augmentation: bool
    coordinate_deltas: Mapping[Request, tuple[Cost, Cost]]


def classify_roles(
    observed: Observations, dag: MasteryDAG, budgets: Budgets, params: EffortParams = DEFAULT_PARAMS,
) -> Mapping[Candidate, SkillRole]:
    """Classify single omissions and price each non-blocking augmentation."""
    return _classify_roles(
        observed.candidates, dag, budgets.learn_budget, budgets.bounds_for(observed),
        lambda skill, prep: learn(observed, skill, prep, params),
        lambda request, mastered: solve(observed, request, mastered, params),
    )


def _classify_roles(
    ground: tuple[Skill, ...], dag: _PrerequisiteOrder[Skill], learn_budget: Fraction,
    bounds: Mapping[Request, Fraction],
    learning: Callable[[Skill, State[Skill]], Fraction],
    solving: Callable[[Request, State[Skill]], Solution],
) -> Mapping[Skill, SkillRole]:
    dag._require_order()
    _require_subset(dag.vertices, frozenset(ground), "Graph")
    original = {request: solving(request, dag.vertices) for request in bounds}
    roles = {}
    for skill in ground:
        if skill not in dag.vertices:
            continue
        remaining = dag.vertices - {skill}
        solutions = {request: solving(request, remaining) for request in bounds}
        necessary = any(solution.worst > bounds[request] for request, solution in solutions.items())
        dependents = {target for source, target in dag.transitive_closure if source == skill}
        learning_necessary = any(
            learning(target, dag.predecessors(target) & remaining) > learn_budget
            for target in dependents
        )
        augmentation = not necessary and not dependents
        deltas = {
            request: (original[request].worst - solution.worst, original[request].mean - solution.mean)
            for request, solution in solutions.items()
        } if augmentation else {}
        roles[skill] = SkillRole(necessary, learning_necessary, augmentation, MappingProxyType(deltas))
    return MappingProxyType(roles)


@dataclass(frozen=True)
class _LearningStates(Generic[Skill]):
    subset: State[Skill]
    states: frozenset[State[Skill]]
    _fringes: Mapping[State[Skill], State[Skill]] = field(repr=False)

    def outer_fringe(self, mastered: Iterable[Skill]) -> State[Skill]:
        selected = frozenset(mastered)
        if selected not in self.states:
            raise ValueError("Mastery state must be attainable in this learning space")
        return self._fringes[selected]

    def minimal_clauses(self, skill: Skill) -> frozenset[State[Skill]]:
        """Return the inclusion-minimal attainable preparations for a skill."""
        if skill not in self.subset:
            raise ValueError("Skill must belong to the learning space subset")
        clauses: set[State[Skill]] = set()
        for state in sorted(self.states, key=len):
            if skill in self._fringes[state] and not any(clause <= state for clause in clauses):
                clauses.add(state)
        return frozenset(clauses)

    def _least_states(self) -> dict[Skill, State[Skill]] | None:
        # In a union-closed learning space, intersection closure is equivalent
        # to a least attainable state for each reachable skill (Theorem 3).
        least: dict[Skill, State[Skill]] = {}
        for state in self.states:
            for skill in state:
                least[skill] = least.get(skill, state) & state
        return least if all(state in self.states for state in least.values()) else None

    @property
    def is_intersection_closed(self) -> bool:
        return self._least_states() is not None

    def _canonical_covers(self) -> frozenset[Edge[Skill]] | None:
        if self.subset not in self.states:
            return None
        least = self._least_states()
        if least is None:
            return None
        predecessors = {skill: state - {skill} for skill, state in least.items()}
        return _covers(predecessors)


@dataclass(frozen=True)
class LearningSpace(_LearningStates[Candidate]):
    _observed: Observations = field(repr=False, compare=False)

    @property
    def canonical_dag(self) -> MasteryDAG | None:
        """Recover the canonical compulsory DAG when Theorem 3 applies to the subset."""
        covers = self._canonical_covers()
        return None if covers is None else MasteryDAG(self._observed, self.subset, covers)


def learning_space(
    observed: Observations, subset: Iterable[Candidate], learn_budget: Rational,
    params: EffortParams = DEFAULT_PARAMS,
) -> LearningSpace:
    """Explore attainable endpoints under single-skill additions (exponential in the subset size)."""
    states = _explore_learning_space(
        observed.candidates, subset, learn_budget,
        lambda skill, state: learn(observed, skill, state, params),
    )
    return LearningSpace(states.subset, states.states, states._fringes, observed)


def _explore_learning_space(
    ground: tuple[Skill, ...], subset: Iterable[Skill], learn_budget: Rational,
    learning: Callable[[Skill, State[Skill]], Fraction],
) -> _LearningStates[Skill]:
    budget = _positive(learn_budget, "Learn budget")
    selected = frozenset(subset)
    _require_subset(selected, frozenset(ground), "Learning space")
    states: set[State[Skill]] = {frozenset()}
    pending = deque(states)
    fringes = {}
    while pending:
        state = pending.popleft()
        fringe = frozenset(skill for skill in selected - state if learning(skill, state) <= budget)
        fringes[state] = fringe
        for skill in fringe:
            following = state | {skill}
            if following not in states:
                states.add(following)
                pending.append(following)
    return _LearningStates(selected, frozenset(states), MappingProxyType(fringes))
