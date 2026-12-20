"""Exact scoped preparation and optimal mastery orders on joint observations."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cached_property, lru_cache
from math import inf
from types import MappingProxyType
from typing import Callable, Iterable, Mapping, cast

from .combine import _is_pareto_efficient
from .cross_rep import Alignment, SubsetDPResult, _subset_dp
from .dag import Budgets, Rational, SkillRole, _classify_roles, _explore_learning_space, _positive, _validate_order
from .effort import Cost, DEFAULT_PARAMS, EffortParams, Price, Solution, learning_charge
from .optimize import (
    CanonicalKey, Mask, ObjectiveWeights, _Conflict, StructuralExhaustion, _Projection, _StepClosed, _TaskClosed,
    _fixed_key, _forced_masks, _full_mask, _indices, _mask, _objective, _order_choices,
    _propagate_culmination, _subsets, _task_order, _topological_help, _weighted_mean, _within,
    description_bits,
)
from .progressive import (
    ScopeDictionary, ScopedDAG, ScopedEffort, ScopedLearningSpace, ScopedSkill, ScopedState,
    ScopedValidationReport, _NO_CREDIT, _culmination, _culmination_ids, _learning_background, _selected, _task_supports,
)
from .spec import Request
from .trace import Context, Observations, Trace


@dataclass(frozen=True, init=False)
class ScopedPreparationRecord:
    target: ScopedSkill
    background: ScopedState
    alignments: tuple[Alignment, ...]
    credit: Fraction

    def __init__(
        self, target: ScopedSkill, background: Iterable[ScopedSkill],
        alignments: Iterable[Alignment], credit: Rational,
    ) -> None:
        background = frozenset(background)
        alignments = tuple(alignments)
        if not isinstance(target, ScopedSkill) or any(not isinstance(s, ScopedSkill) for s in background):
            raise ValueError("Preparation requires scoped skill labels")
        if not background or target in background:
            raise ValueError("Preparation background must be nonempty and omit the target")
        if type(credit) not in (int, Fraction) or credit < 0:
            raise ValueError("Preparation credit must be a nonnegative rational")
        if not alignments or any(not isinstance(a, Alignment) for a in alignments):
            raise ValueError("Preparation requires nonempty paired alignments")
        for alignment in alignments:
            alignment.verify()
        object.__setattr__(self, "target", target)
        object.__setattr__(self, "background", background)
        object.__setattr__(self, "alignments", alignments)
        object.__setattr__(self, "credit", Fraction(credit))


@dataclass(frozen=True, init=False)
class ScopedPreparationModel:
    dictionary: ScopeDictionary
    records: tuple[ScopedPreparationRecord, ...]
    by_target: Mapping[ScopedSkill, tuple[ScopedPreparationRecord, ...]] = field(repr=False)

    def __init__(
        self, dictionary: ScopeDictionary, records: Iterable[ScopedPreparationRecord] = (),
    ) -> None:
        records = tuple(records)
        grouped: dict[ScopedSkill, list[ScopedPreparationRecord]] = {s: [] for s in dictionary.skills}
        for record in records:
            if (
                not isinstance(record, ScopedPreparationRecord)
                or record.target not in grouped or not record.background <= grouped.keys()
            ):
                raise ValueError("Preparation record must belong to the joint scope dictionary")
            grouped[record.target].append(record)
        object.__setattr__(self, "dictionary", dictionary)
        object.__setattr__(self, "records", records)
        object.__setattr__(self, "by_target", MappingProxyType({s: tuple(rows) for s, rows in grouped.items()}))

    def credit(self, target: ScopedSkill, mastered: Iterable[ScopedSkill] = ()) -> Fraction:
        selected = frozenset(mastered)
        return max((r.credit for r in self.by_target[target] if r.background <= selected), default=Fraction())


@dataclass(frozen=True, init=False, eq=False)
class UnifiedEffort:
    """M5 effort on exact certifications, with projected learning and task tables."""

    dictionary: ScopeDictionary
    preparation: ScopedPreparationModel
    params: EffortParams
    _scoped: ScopedEffort = field(repr=False)
    _backgrounds: tuple[Mask, ...] = field(repr=False)
    supports: tuple[Mask, ...]
    _learn_cache: dict[tuple[int, Mask], Fraction] = field(repr=False)
    _task_cache: dict[tuple[int, Mask], tuple[Cost, Cost]]
    _request_supports: Mapping[Request, Mask] = field(repr=False)

    def __init__(
        self, dictionary: ScopeDictionary, preparation: ScopedPreparationModel | None = None,
        params: EffortParams = DEFAULT_PARAMS,
    ) -> None:
        if preparation is None:
            preparation = ScopedPreparationModel(dictionary)
        if preparation.dictionary is not dictionary:
            raise ValueError("Preparation model belongs to a different scope dictionary")
        object.__setattr__(self, "dictionary", dictionary)
        object.__setattr__(self, "preparation", preparation)
        object.__setattr__(self, "params", params)
        object.__setattr__(self, "_scoped", ScopedEffort(dictionary, params))
        object.__setattr__(self, "_backgrounds", tuple(
            self.mask(_learning_background(dictionary, skill) | {
                x for record in preparation.by_target[skill] for x in record.background
            })
            for skill in dictionary.skills
        ))
        object.__setattr__(self, "supports", _task_supports(dictionary))
        object.__setattr__(self, "_request_supports", MappingProxyType(dict(zip(self.requests, self.supports))))
        object.__setattr__(self, "_learn_cache", {})
        object.__setattr__(self, "_task_cache", {})

    @property
    def observed(self) -> Observations:
        return self.dictionary.observed

    @property
    def candidates(self) -> tuple[ScopedSkill, ...]:
        return self.dictionary.skills

    @property
    def requests(self) -> tuple[Request, ...]:
        return self.observed.space.specification.requests

    def mask(self, mastered: Iterable[ScopedSkill]) -> Mask:
        return _mask(self.dictionary.index[s] for s in self._scoped._selected(mastered))

    def selected(self, mask: Mask) -> ScopedState:
        if type(mask) is not int or mask < 0 or mask >= 1 << len(self.candidates):
            raise ValueError("Mask must index the joint scope dictionary")
        return _selected(self.dictionary, mask)

    def _check_target(self, skill: ScopedSkill, mastered: Iterable[ScopedSkill]) -> ScopedState:
        selected = self._scoped._selected(mastered)
        if skill not in self.dictionary.index or skill in selected:
            raise ValueError("Certification requires a dictionary skill absent from mastery")
        return selected

    def _prepared_pricer(self, skill: ScopedSkill, selected: ScopedState) -> Callable[[Trace], Fraction]:
        proper = frozenset(
            x for x in selected if x.schema == skill.schema and x.contexts < skill.contexts
        )
        credit = self._scoped._credit(selected)
        focal = self._scoped._credit(proper).get(skill.schema, _NO_CREDIT)
        automatic = self._scoped._credit(selected | {skill})
        discount = self.preparation.credit(skill, selected)

        def price(trace: Trace) -> Fraction:
            stats = self._scoped._trace(trace)
            return max(stats.work(automatic)[0], stats.work(credit, focal)[0] - discount)

        return price

    def work(self, trace: Trace, mastered: Iterable[ScopedSkill] = ()) -> tuple[Fraction, Fraction]:
        """Price a fixed replay without offers or focal screening."""
        return self._scoped.work(trace, mastered)

    def price_trace(self, trace: Trace, mastered: Iterable[ScopedSkill] = ()) -> Price:
        return self._scoped.price_trace(trace, mastered)

    def prepared_work(
        self, skill: ScopedSkill, trace: Trace, mastered: Iterable[ScopedSkill] = (),
    ) -> Fraction:
        selected = self._check_target(skill, mastered)
        if len(trace.attempts) != 1:
            raise ValueError("Prepared pricing requires a successful isolated replay within the target scope")
        root, = trace.attempts
        if root.candidate != skill.schema or root.context not in skill.contexts or not root.succeeded:
            raise ValueError("Prepared pricing requires a successful isolated replay within the target scope")
        return self._prepared_pricer(skill, selected)(trace)

    def certification_costs(
        self, skill: ScopedSkill, mastered: Iterable[ScopedSkill] = (),
    ) -> Mapping[Context, Fraction]:
        price = self._prepared_pricer(skill, self._check_target(skill, mastered))
        return MappingProxyType({
            z: min(map(price, traces))
            for z, traces in self.observed.replays[skill.schema].items() if z in skill.contexts
        })

    def learn(self, skill: ScopedSkill, mastered: Iterable[ScopedSkill] = ()) -> Fraction:
        selected = self._check_target(skill, mastered)
        return self._background_cost(self.dictionary.index[skill], self.mask(selected))

    @cached_property
    def _solve_projection(self):
        @lru_cache(maxsize=2048)
        def solution(request: Request, mask: Mask) -> Solution:
            return self._scoped.solve(request, self.selected(mask))

        return solution

    def solve(self, request: Request, mastered: Iterable[ScopedSkill] = ()) -> Solution:
        if request not in self._request_supports:
            return self._scoped.solve(request, mastered)
        return self._solve_projection(request, self.mask(mastered) & self._request_supports[request])

    def _background_cost(self, skill: int, mastery: Mask) -> Fraction:
        key = skill, mastery & self._backgrounds[skill]
        if key not in self._learn_cache:
            self._learn_cache[key] = max(
                self.certification_costs(self.candidates[skill], self.selected(key[1])).values()
            )
        return self._learn_cache[key]

    @property
    def order_support(self) -> tuple[Mask, ...]:
        return self._backgrounds

    @cached_property
    def helpers(self) -> tuple[Mask, ...]:
        """Compile every potential background and test all strict single-bit toggles."""
        for s, background in enumerate(self._backgrounds):
            for mask in _subsets(0, background):
                self._background_cost(s, mask)
        return tuple(
            _mask(x for x in _indices(background) if any(
                self._background_cost(s, mask | (1 << x)) < self._background_cost(s, mask)
                for mask in _subsets(0, background ^ (1 << x))
            ))
            for s, background in enumerate(self._backgrounds)
        )

    def learning(self, skill: int, mastery: Mask) -> Fraction:
        return self._background_cost(skill, mastery)

    def reference_load(self, skill: ScopedSkill) -> Fraction:
        return self._scoped.reference_load(skill)

    def charge(self, skill: int, load: Fraction) -> Fraction:
        return learning_charge(load, self.reference_load(self.candidates[skill]), self.params)

    def task(self, q: int, mastery: Mask) -> tuple[Cost, Cost]:
        key = q, mastery & self.supports[q]
        if key not in self._task_cache:
            self._task_cache[key] = self._solve_projection(self.requests[q], key[1]).coordinates
        return self._task_cache[key]

    @cached_property
    def incoming_supports(self) -> Mapping[ScopedSkill, ScopedState]:
        return MappingProxyType(dict(zip(self.candidates, map(self.selected, self.helpers))))

    def help_graph(self) -> frozenset[tuple[ScopedSkill, ScopedSkill]]:
        return frozenset((x, s) for s, incoming in self.incoming_supports.items() for x in incoming)

    def is_acyclic(self, subset: Iterable[ScopedSkill] | None = None) -> bool:
        return _topological_help(self.helpers, self.mask(self.candidates if subset is None else subset)) is not None


@dataclass(frozen=True)
class UnifiedValidationReport(ScopedValidationReport):
    roles: Mapping[ScopedSkill, SkillRole] = field(default_factory=lambda: MappingProxyType({}))


def validate_unified_dag(effort: UnifiedEffort, dag: ScopedDAG, budgets: Budgets) -> UnifiedValidationReport:
    if dag.dictionary is not effort.dictionary:
        raise ValueError("Graph belongs to a different scope dictionary")
    bounds = budgets.bounds_for(effort.observed)

    report = cast(UnifiedValidationReport, _validate_order(
        effort.candidates, dag, budgets, bounds, effort.learn, effort.solve,
        lambda skill: skill.rho, UnifiedValidationReport,
        reference=effort.reference_load, params=effort.params, culmination=_culmination(effort.dictionary),
    ))
    if report.cycle is None:
        roles = _classify_roles(effort.candidates, dag, budgets.learn_budget, bounds, effort.learn, effort.solve)
        return replace(report, roles=roles)
    return report


def unified_learning_space(
    effort: UnifiedEffort, subset: Iterable[ScopedSkill], learn_budget: Rational,
) -> ScopedLearningSpace:
    states = _explore_learning_space(effort.candidates, subset, learn_budget, effort.learn)
    return ScopedLearningSpace(states.subset, states.states, states._fringes, effort.dictionary)


def unified_subset_dp(
    effort: UnifiedEffort, subset: Iterable[ScopedSkill], learn_budget: Rational,
) -> SubsetDPResult[ScopedSkill]:
    return _subset_dp(effort, effort.mask(subset), _positive(learn_budget, "Learn budget"))


@dataclass(frozen=True)
class UnifiedDeadlock:
    reachable_masks: frozenset[Mask]


@dataclass(frozen=True)
class _Branch:
    skill: int
    absent: _RepertoireNode
    present: _RepertoireNode


_Closed = _Conflict | _TaskClosed | _StepClosed | StructuralExhaustion | UnifiedDeadlock


@dataclass(frozen=True)
class _RepertoireNode:
    required: Mask
    allowed: Mask
    propagations: tuple[_Projection, ...]
    reason: _Closed | _Branch


@dataclass(frozen=True)
class UnifiedInfeasibilityCertificate:
    """The full repertoire search tree with fixed-point projections and closed leaves."""

    root: _RepertoireNode


@dataclass(frozen=True)
class UnifiedOptimalResult:
    feasible: bool
    dag: ScopedDAG | None = None
    report: UnifiedValidationReport | None = None
    objective: Fraction | None = None
    n: int | None = None
    e: int | None = None
    r: int | None = None
    L: Fraction | None = None
    D: Fraction | None = None
    bits: int | None = None
    key: CanonicalKey | None = None
    certificate: UnifiedInfeasibilityCertificate | None = None

    @property
    def Phi(self) -> Fraction | None:
        return None if self.key is None else self.key[3]


class _RepertoireSearch:
    def __init__(self, effort: UnifiedEffort, budgets: Budgets) -> None:
        self.effort = effort
        self.budget = budgets.learn_budget
        self.root = 0, (1 << len(effort.candidates)) - 1
        self.culmination = _culmination_ids(effort.dictionary)
        full = _full_mask(len(effort.candidates), self.culmination)
        self.supports = tuple(support & full for support in effort.supports)
        self.tasks = tuple(_task_order(self.supports))
        bounds = budgets.bounds_for(effort.observed)
        self.rows = {
            q: tuple(
                (mask, mean) for mask in _subsets(0, self.supports[q])
                for worst, mean in (effort.task(q, mask),) if worst <= bounds[effort.requests[q]]
            )
            for q in self.tasks
        }

    def propagate(
        self, required: Mask, allowed: Mask,
    ) -> tuple[Mask, Mask, tuple[_Projection, ...], _Conflict | _TaskClosed | None, dict[int, Cost]]:
        required, allowed = _propagate_culmination(required, allowed, self.culmination)
        projections = []
        minima = {}
        while not required & ~allowed:
            before = required, allowed
            for q in self.tasks:
                support = self.supports[q]
                low, high = required & support, allowed & support
                projections.append(_Projection(q, low, high))
                rows = tuple((mask, mean) for mask, mean in self.rows[q] if _within(low, high, mask))
                if not rows:
                    return required, allowed, tuple(projections), _TaskClosed(q), {}
                minima[q] = min(mean for _, mean in rows)
                required, allowed = _forced_masks((mask for mask, _ in rows), required, allowed, support)
                required, allowed = _propagate_culmination(required, allowed, self.culmination)
                if required & ~allowed:
                    break
            if before == (required, allowed):
                return required, allowed, tuple(projections), None, minima
        return required, allowed, tuple(projections), _Conflict(), {}

    def step_bounds(self, required: Mask, allowed: Mask) -> dict[int, Fraction]:
        return {s: self.effort.learning(s, allowed) for s in _indices(required)}


def _validated_result(
    effort: UnifiedEffort, budgets: Budgets, weights: ObjectiveWeights, key: CanonicalKey,
) -> UnifiedOptimalResult:
    _, _, _, _, _, _, vertices, edges = key
    skills = effort.candidates
    dag = ScopedDAG(effort.dictionary, (skills[i] for i in vertices),
                    ((skills[x], skills[s]) for x, s in edges))
    report = validate_unified_dag(effort, dag, budgets)
    Phi = report.Phi
    if not report.admissible or Phi is None:
        raise RuntimeError("Constructed order failed unified validation")
    n, e, r = len(dag.vertices), len(report.covers), len(dag.transitive_closure)
    alphas = weights.weights_for(effort.observed)
    D = sum((_weighted_mean(solution.mean, alphas[q]) for q, solution in report.task_solutions.items()),
            Fraction())
    J = _objective(weights, n, r, Phi, D)
    index = effort.dictionary.index
    checked = (J, n, r, Phi, D, e, tuple(_indices(effort.mask(dag.vertices))),
               tuple(sorted((index[x], index[s]) for x, s in report.covers)))
    if key != checked:
        raise RuntimeError("Constructed optimum disagrees with its freshly validated key")
    return UnifiedOptimalResult(True, dag, report, J, n, e, r, report.total_learn_effort, D,
                                description_bits(len(skills), n, e), key)


def construct_optimal_unified_dag(
    effort: UnifiedEffort, budgets: Budgets, weights: ObjectiveWeights,
) -> UnifiedOptimalResult:
    """Search scoped repertoires and supported Hasse orders."""
    search = _RepertoireSearch(effort, budgets)
    alphas = weights.weights_for(effort.observed)

    pending = [search.root]
    decisions: dict[tuple[Mask, Mask], tuple[Mask, Mask, tuple[_Projection, ...], _Closed | int]] = {}
    best: CanonicalKey | None = None
    while pending:
        state = pending.pop()
        required, allowed, projections, closed, minima = search.propagate(*state)
        reason: _Closed | int
        if closed is not None:
            reason = closed
        else:
            limits = search.step_bounds(required, allowed)
            failure = next((_StepClosed(s, price) for s, price in limits.items() if price > search.budget), None)
            if failure is not None:
                reason = failure
            else:
                D = sum((_weighted_mean(mean, alphas[effort.requests[q]]) for q, mean in minima.items()),
                        Fraction())
                charge_bound = sum((effort.charge(s, price) for s, price in limits.items()), Fraction())
                lower = _objective(weights, required.bit_count(), 0, charge_bound, D)
                if best is not None and lower > best[0]:
                    continue
                if required == allowed:
                    # A stable leaf has exactly one passing row per task, the projection of V.
                    dp = _subset_dp(effort, required, search.budget)
                    if dp.cost == inf:
                        reason = UnifiedDeadlock(frozenset(dp.reachable_masks))
                    else:
                        if best is not None and _objective(weights, required.bit_count(), 0, dp.cost, D) > best[0]:
                            continue
                        key = _fixed_key(required, effort, search.budget, weights, D, search.culmination)
                        if key is None:
                            reason = StructuralExhaustion()
                        else:
                            if best is None or key < best:
                                best = key
                                decisions.clear()
                            continue
                else:
                    reason = next(_indices(allowed & ~required))
                    bit = 1 << reason
                    pending.extend(((required | bit, allowed), (required, allowed ^ bit)))
        if best is None:
            decisions[state] = required, allowed, projections, reason

    if best is not None:
        return _validated_result(effort, budgets, weights, best)

    nodes: dict[tuple[Mask, Mask], _RepertoireNode] = {}
    for state, (required, allowed, projections, reason) in reversed(decisions.items()):
        if isinstance(reason, int):
            bit = 1 << reason
            reason = _Branch(reason, nodes.pop((required, allowed ^ bit)), nodes.pop((required | bit, allowed)))
        nodes[state] = _RepertoireNode(required, allowed, projections, reason)
    return UnifiedOptimalResult(False, certificate=UnifiedInfeasibilityCertificate(nodes[search.root]))


def _closed_under_additions(effort: UnifiedEffort, block: Mask, budget: Fraction, masks: frozenset[Mask]) -> bool:
    if (
        not isinstance(masks, frozenset) or 0 not in masks or block in masks
        or any(type(mask) is not int or mask < 0 or mask & block != mask for mask in masks)
    ):
        return False
    return all(
        mask | (1 << s) in masks or effort.learning(s, mask) > budget
        for mask in masks for s in _indices(block & ~mask)
    )


def verify_unified_infeasibility_certificate(
    effort: UnifiedEffort, budgets: Budgets, certificate: UnifiedInfeasibilityCertificate,
) -> bool:
    """Replay every projection and branch or check a closed deadlock family."""
    if not isinstance(certificate, UnifiedInfeasibilityCertificate):
        return False
    search = _RepertoireSearch(effort, budgets)
    pending = [(*search.root, certificate.root)]
    while pending:
        required, allowed, node = pending.pop()
        required, allowed, projections, closed, _ = search.propagate(required, allowed)
        if not isinstance(node, _RepertoireNode) or (
            node.required, node.allowed, node.propagations
        ) != (required, allowed, projections):
            return False
        reason = node.reason
        if closed is not None:
            if reason != closed:
                return False
        elif isinstance(reason, _StepClosed):
            s = reason.skill
            if type(s) is not int or not 0 <= s < len(effort.candidates) or not required & (1 << s):
                return False
            price = effort.learning(s, allowed)
            if price != reason.cost or price <= search.budget:
                return False
        elif isinstance(reason, UnifiedDeadlock):
            if required != allowed or not _closed_under_additions(effort, allowed, search.budget,
                                                                  reason.reachable_masks):
                return False
        elif isinstance(reason, StructuralExhaustion):
            if required != allowed or next(_order_choices(
                allowed, effort.order_support, effort.learning, search.budget, search.culmination,
                charge=effort.charge,
            ), None) is not None:
                return False
        elif isinstance(reason, _Branch):
            undecided = allowed & ~required
            if not undecided or type(reason.skill) is not int or reason.skill != next(_indices(undecided)):
                return False
            bit = 1 << reason.skill
            pending.extend(((required | bit, allowed, reason.present), (required, allowed ^ bit, reason.absent)))
        else:
            return False
    return True


def is_unified_pareto_efficient(
    effort: UnifiedEffort, budgets: Budgets, dag: ScopedDAG,
    task_weights: Mapping[Request, Rational] | None = None, *, primary: bool = False,
) -> bool:
    """Check design Pareto membership, or use the four priced coordinates with primary=True."""
    report = validate_unified_dag(effort, dag, budgets)
    if not report.admissible:
        return False
    assert report.Phi is not None
    alphas = ObjectiveWeights(1, 1, 1, 1, task_weights).weights_for(effort.observed)
    means = tuple(Fraction(report.task_solutions[q].mean) for q in effort.requests)
    return _is_pareto_efficient(
        effort, budgets, effort.observed, alphas,
        (len(dag.vertices), len(dag.transitive_closure), report.Phi, means, len(dag.edges)),
        _culmination_ids(effort.dictionary), primary=primary,
    )
