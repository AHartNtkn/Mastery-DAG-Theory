"""Finite view soundness, prompted preparation, and exact mastery orders."""

from __future__ import annotations

from collections.abc import Set
from dataclasses import dataclass
from fractions import Fraction
from math import inf
from types import MappingProxyType
from typing import Callable, Generic, Iterable, Iterator, Mapping, NamedTuple, Protocol, TypeVar

from .candidates import Candidate
from .dag import (
    Budgets, LearningSpace, MasteryDAG, Rational, ValidationReport,
    _explore_learning_space, _positive, _require_subset, _validate_order,
)
from .effort import Accounting, Cost, DEFAULT_PARAMS, EffortParams, Solution, solve
from .optimize import (
    CanonicalKey, Mask, ObjectiveWeights, OrderKey, _Conflict, _Projection, _SearchCosts,
    _StepClosed, _TaskClosed, _closure, _components, _forced_masks, _indices, _link,
    _mask, _merge_orders, _reconstruct, _subsets, _task_order, _task_supports,
    _tree_orientations, _weighted_mean, _within, description_bits,
)
from .spec import Request
from .trace import Observations, Trace

Source = TypeVar("Source")
Visible = TypeVar("Visible")
Answer = TypeVar("Answer")
Label = TypeVar("Label", covariant=True)


@dataclass(frozen=True)
class FibreConflict(Generic[Source, Visible, Answer]):
    visible: Visible
    sources: tuple[Source, ...]
    answer_sets: tuple[tuple[Answer, ...], ...]


@dataclass(frozen=True)
class FibreSoundness(Generic[Source, Visible, Answer]):
    witness: tuple[tuple[Visible, Answer], ...] | None
    conflict: FibreConflict[Source, Visible, Answer] | None = None

    @property
    def sound(self) -> bool:
        return self.conflict is None


def check_fibre_soundness(
    profile: Iterable[Source], projection: Callable[[Source], Visible],
    answers: Callable[[Source], Iterable[Answer]] | Mapping[Source, Iterable[Answer]] | None = None,
    *, candidates: Iterable[Answer] | None = None,
    accepts: Callable[[Source, Answer], bool] | None = None,
) -> FibreSoundness[Source, Visible, Answer]:
    """Intersect each fibre's acceptable answers, using equality on represented data.

    The witness is an ordered table of visible-value/answer pairs. Rows and
    answers may use unhashable represented syntax.
    """
    if answers is None:
        if candidates is None or accepts is None:
            raise ValueError("Supply answer sets or a finite candidate domain and predicate")
        domain = tuple(candidates)

        def answer_set(source: Source) -> Iterable[Answer]:
            return (answer for answer in domain if accepts(source, answer))
    elif candidates is not None or accepts is not None:
        raise ValueError("Supply only one description of the acceptable answers")
    else:
        answer_set = answers.__getitem__ if isinstance(answers, Mapping) else answers

    fibres: list[tuple[Visible, list[Source]]] = []
    for source in profile:
        visible = projection(source)
        for key, sources in fibres:
            if key == visible:
                sources.append(source)
                break
        else:
            fibres.append((visible, [source]))

    witness = []
    for visible, sources in fibres:
        sets = tuple(tuple(answer_set(source)) for source in sources)
        for answer in sets[0]:
            if all(answer in other for other in sets[1:]):
                witness.append((visible, answer))
                break
        else:
            return FibreSoundness(None, FibreConflict(visible, tuple(sources), sets))
    return FibreSoundness(tuple(witness))


@dataclass(frozen=True)
class Alignment:
    source: object
    destination: object
    source_invariant: Callable[[object], object]
    destination_invariant: Callable[[object], object]

    def verify(self) -> None:
        if self.source_invariant(self.source) != self.destination_invariant(self.destination):
            raise ValueError("Preparation alignment observations disagree on the invariant")


@dataclass(frozen=True)
class PreparationRecord:
    target: Candidate
    background: frozenset[Candidate]
    alignments: tuple[Alignment, ...]
    credit: Fraction

    def __init__(
        self, target: Candidate, background: Iterable[Candidate],
        alignments: Iterable[Alignment], credit: Rational,
    ) -> None:
        background = frozenset(background)
        alignments = tuple(alignments)
        if not isinstance(target, Candidate) or any(not isinstance(v, Candidate) for v in background):
            raise ValueError("Preparation labels must be candidates")
        if not background or target in background:
            raise ValueError("Preparation background must be nonempty and omit the target")
        if type(credit) not in (int, Fraction) or credit < 0:
            raise ValueError("Preparation credit must be a nonnegative rational")
        for alignment in alignments:
            if not isinstance(alignment, Alignment):
                raise ValueError("Expected a paired preparation alignment")
            alignment.verify()
        object.__setattr__(self, "target", target)
        object.__setattr__(self, "background", background)
        object.__setattr__(self, "alignments", alignments)
        object.__setattr__(self, "credit", Fraction(credit))


@dataclass(frozen=True, init=False)
class PreparationModel:
    observed: Observations
    records: tuple[PreparationRecord, ...]
    _by_target: Mapping[Candidate, tuple[PreparationRecord, ...]]

    def __init__(self, observed: Observations, records: Iterable[PreparationRecord] = ()) -> None:
        records = tuple(records)
        grouped: dict[Candidate, list[PreparationRecord]] = {v: [] for v in observed.candidates}
        for record in records:
            if record.target not in grouped or record.background - grouped.keys():
                raise ValueError("Preparation record contains candidates outside the observed repertoire")
            grouped[record.target].append(record)
        object.__setattr__(self, "observed", observed)
        object.__setattr__(self, "records", records)
        object.__setattr__(self, "_by_target", MappingProxyType({
            skill: tuple(offers) for skill, offers in grouped.items()
        }))

    def credit(self, target: Candidate, mastered: Iterable[Candidate] = ()) -> Fraction:
        selected = frozenset(mastered)
        return max((r.credit for r in self._by_target[target] if r.background <= selected), default=Fraction())


def _prepared_work(
    stats: Accounting, target: Candidate, mastered: frozenset[Candidate], credit: Fraction,
) -> Fraction:
    return max(stats.work(mastered | {target}), stats.work(mastered) - credit)


class PreparedEffort:
    """M4b learning tables and unchanged M1 solving for one compiled model."""

    def __init__(self, model: PreparationModel, params: EffortParams = DEFAULT_PARAMS) -> None:
        self.model = model
        self.params = params
        self.observed = model.observed
        self.candidates = self.observed.candidates
        self.requests = self.observed.space.specification.requests
        self.supports = _task_supports(self.observed)
        self._index = {v: i for i, v in enumerate(self.candidates)}
        self._replays = tuple(
            tuple(tuple(Accounting.from_trace(trace, params) for trace in traces)
                  for traces in self.observed.replays[v].values())
            for v in self.candidates
        )
        self._backgrounds = tuple(
            _mask(self._index[x] for x in (
                {label for group in contexts for stats in group for label, _ in stats.local if label != v}
                | {label for offer in model._by_target[v] for label in offer.background}
            ))
            for v, contexts in zip(self.candidates, self._replays)
        )
        self._learn_cache: dict[tuple[int, Mask], Fraction] = {}
        self._task_cache: dict[tuple[int, Mask], tuple[Cost, Cost]] = {}
        self._helpers: tuple[Mask, ...] | None = None

    def mask(self, skills: Iterable[Candidate]) -> Mask:
        selected = frozenset(skills)
        _require_subset(selected, self._index.keys(), "Mastery set")
        return _mask(self._index[v] for v in selected)

    def selected(self, mask: Mask) -> frozenset[Candidate]:
        return frozenset(self.candidates[i] for i in _indices(mask))

    def prepared_work(self, target: Candidate, trace: Trace, mastered: Iterable[Candidate] = ()) -> Fraction:
        selected = frozenset(mastered)
        self.mask(selected | {target})
        if (
            target in selected or len(trace.attempts) != 1
            or trace.attempts[0].candidate != target or not trace.attempts[0].succeeded
        ):
            raise ValueError("Expected a successful isolated replay of an unmastered target")
        return _prepared_work(
            Accounting.from_trace(trace, self.params), target, selected, self.model.credit(target, selected),
        )

    def learn(self, target: Candidate, mastered: Iterable[Candidate] = ()) -> Fraction:
        selected = self.mask(mastered)
        skill = self._index[target]
        if selected & (1 << skill):
            raise ValueError("Prompted preparation must omit the target")
        return self.learning(skill, selected)

    def learning(self, skill: int, preparation: Mask) -> Fraction:
        """Price a prompted skill by index, projecting away irrelevant bits and the root."""
        active = preparation & self._backgrounds[skill]
        key = skill, active
        if key not in self._learn_cache:
            target = self.candidates[skill]
            selected = self.selected(active)
            credit = self.model.credit(target, selected)
            self._learn_cache[key] = max(
                min(_prepared_work(stats, target, selected, credit) for stats in group)
                for group in self._replays[skill]
            )
        return self._learn_cache[key]

    def solve(self, request: Request, mastered: Iterable[Candidate] = ()) -> Solution:
        return solve(self.observed, request, mastered, self.params)

    def task(self, q: int, vertices: Mask) -> tuple[Cost, Cost]:
        active = vertices & self.supports[q]
        key = q, active
        if key not in self._task_cache:
            self._task_cache[key] = self.solve(self.requests[q], self.selected(active)).coordinates
        return self._task_cache[key]

    @property
    def helpers(self) -> tuple[Mask, ...]:
        if self._helpers is None:
            self._helpers = tuple(
                _mask(x for x in _indices(background)
                      if any(self.learning(s, mask | (1 << x)) < self.learning(s, mask)
                             for mask in _subsets(0, background ^ (1 << x))))
                for s, background in enumerate(self._backgrounds)
            )
        return self._helpers

    @property
    def incoming_supports(self) -> Mapping[Candidate, frozenset[Candidate]]:
        return MappingProxyType(dict(zip(self.candidates, map(self.selected, self.helpers))))

    def help_graph(self) -> frozenset[tuple[Candidate, Candidate]]:
        return frozenset((source, target) for target, sources in self.incoming_supports.items() for source in sources)

    def is_acyclic(self, subset: Iterable[Candidate] | None = None) -> bool:
        mask = self.mask(self.candidates if subset is None else subset)
        return _help_chain(self, mask) is not None


def validate_prepared_dag(
    effort: PreparedEffort, dag: MasteryDAG, budgets: Budgets,
) -> ValidationReport[Candidate]:
    """Apply M2's ideal-frontier and terminal tests with prepared learning."""
    return _validate_order(
        effort.candidates, dag, budgets, budgets.bounds_for(effort.observed), effort.learn,
        effort.solve, lambda skill: skill.rank,
    )


def prepared_learning_space(
    effort: PreparedEffort, subset: Iterable[Candidate], learn_budget: Rational,
) -> LearningSpace:
    states = _explore_learning_space(effort.candidates, subset, learn_budget, effort.learn)
    return LearningSpace(states.subset, states.states, states._fringes, effort.observed)


class _HelpCosts(_SearchCosts, Protocol[Label]):
    @property
    def candidates(self) -> tuple[Label, ...]: ...


def _help_chain(effort: _HelpCosts[object], block: Mask) -> tuple[int, ...] | None:
    """Topologically order an induced help block, breaking ties by identity."""
    chain = []
    remaining = block
    while remaining:
        skill = next((s for s in _indices(remaining) if not effort.helpers[s] & remaining), None)
        if skill is None:
            return None
        chain.append(skill)
        remaining ^= 1 << skill
    return tuple(chain)


class _AcyclicReachableMasks(Set[Mask]):
    """Test reachability by Theorem 2, enumerating masks only on demand."""

    def __init__(self, effort: _HelpCosts[object], block: Mask, budget: Fraction) -> None:
        self.effort, self.block, self.budget = effort, block, budget

    def __contains__(self, mask: object) -> bool:
        return (
            type(mask) is int and mask >= 0 and mask & self.block == mask
            and all(self.effort.learning(s, mask) <= self.budget for s in _indices(mask))
        )

    def __iter__(self) -> Iterator[Mask]:
        return (mask for mask in _subsets(0, self.block) if mask in self)

    def __len__(self) -> int:
        return sum(1 for _ in self)

    def __bool__(self) -> bool:
        return True  # The empty mask is always reachable.

    @classmethod
    def _from_iterable(cls, values: Iterable[Mask]) -> frozenset[Mask]:
        return frozenset(values)


class SubsetDPResult(NamedTuple):
    cost: Cost
    witnessing_chain: tuple[object, ...] | None
    reachable_masks: Set[Mask]


def _subset_dp(effort: _HelpCosts[Label], block: Mask, budget: Fraction) -> SubsetDPResult[Label]:
    if (chain := _help_chain(effort, block)) is not None:
        prices = tuple(effort.learning(s, block) for s in chain)
        reachable = _AcyclicReachableMasks(effort, block, budget)
        if any(price > budget for price in prices):
            return SubsetDPResult(inf, None, reachable)
        return SubsetDPResult(sum(prices, Fraction()), tuple(effort.candidates[s] for s in chain), reachable)

    # Every proper submask precedes its supersets in numeric order.
    costs = {0: Fraction()}
    last: dict[Mask, int] = {}
    for mask in _subsets(0, block):
        for s in _indices(mask):
            previous = mask ^ (1 << s)
            if previous not in costs:
                continue
            price = effort.learning(s, previous)
            if price <= budget:
                total = costs[previous] + price
                if total < costs.get(mask, inf):
                    costs[mask], last[mask] = total, s
    if block not in costs:
        return SubsetDPResult(inf, None, frozenset(costs))
    reversed_chain = []
    mask = block
    while mask:
        s = last[mask]
        reversed_chain.append(effort.candidates[s])
        mask ^= 1 << s
    return SubsetDPResult(costs[block], tuple(reversed(reversed_chain)), frozenset(costs))


def subset_dp(
    effort: PreparedEffort, block: Iterable[Candidate], learn_budget: Rational,
) -> SubsetDPResult[Candidate]:
    """Find the minimum feasible chain and reachable masks in M1 enumeration order."""
    return _subset_dp(effort, effort.mask(block), _positive(learn_budget, "Learn budget"))


def _reconstruct_block(
    effort: _HelpCosts[object], block: Mask, budget: Fraction, minimum: Fraction, priced: bool,
) -> OrderKey:
    if _help_chain(effort, block) is not None:
        return _reconstruct(block, effort, budget, priced)

    vertices = tuple(_indices(block))
    forced = {
        s: _mask(x for x in _indices(block & effort.helpers[s])
                 if effort.learning(s, block ^ (1 << x)) > budget)
        for s in vertices
    }
    best = None
    for edges in _tree_orientations(vertices):
        predecessors = _closure(vertices, edges)
        if any(forced[s] & ~predecessors[s] for s in vertices):
            continue
        prices = tuple(effort.learning(s, predecessors[s]) for s in vertices)
        total = sum(prices, Fraction())
        if max(prices) <= budget and (not priced or total == minimum):
            key = sum(mask.bit_count() for mask in predecessors.values()), total, tuple(sorted(edges))
            if best is None or key < best:
                best = key
    if best is None:
        raise RuntimeError("A feasible block must admit its witnessing chain")
    return best


def _partition_component(
    effort: _HelpCosts[object], component: Mask, vertices: Mask, links: list[Mask],
    budget: Fraction, weights: ObjectiveWeights, chain_cost: Callable[[Mask], Cost],
) -> OrderKey:
    forced = [0] * len(links)
    for s in _indices(component):
        for x in _indices(component & effort.helpers[s]):
            if effort.learning(s, vertices ^ (1 << x)) > budget:
                _link(forced, x, s)
    atoms = tuple(_components(component, forced))
    relaxed = sum((effort.learning(s, vertices) for s in _indices(component)), Fraction())
    best: tuple[Fraction, int] | None = None
    minima: list[tuple[Mask, ...]] = []
    pending: list[tuple[int, int, tuple[Mask, ...]]] = [(0, 0, ())]
    while pending:
        index, placed, blocks = pending.pop()
        edges = placed - len(blocks)
        lower = weights.w_E * edges + weights.w_L * relaxed, edges
        if best is not None and lower > best:
            continue
        if index < len(atoms):
            atom = atoms[index]
            count = placed + atom.bit_count()
            pending.append((index + 1, count, (*blocks, atom)))
            for j, block in enumerate(blocks):
                pending.append((index + 1, count, (*blocks[:j], block | atom, *blocks[j + 1:])))
            continue
        total = Fraction()
        for block in blocks:
            if next(_components(block, links)) != block:
                break
            price = chain_cost(block)
            if not isinstance(price, Fraction):
                break
            total += price
        else:
            key = weights.w_E * edges + weights.w_L * total, edges
            if best is None or key < best:
                best, minima = key, []
            if key == best:
                minima.append(blocks)

    reconstructed = {}
    for partition in minima:
        for block in partition:
            if block not in reconstructed:
                price = chain_cost(block)
                assert isinstance(price, Fraction)
                reconstructed[block] = _reconstruct_block(
                    effort, block, budget, price, weights.w_L > 0,
                )
    return min(_merge_orders(reconstructed[block] for block in partition) for partition in minima)


def _objective(weights: ObjectiveWeights, n: int, e: int, L: Fraction, D: Fraction) -> Fraction:
    return weights.w_V * n + weights.w_E * e + weights.w_L * L + weights.w_D * D


def _fixed_key(
    effort: _HelpCosts[object], vertices: Mask, budget: Fraction, weights: ObjectiveWeights,
    D: Fraction, chain_cost: Callable[[Mask], Cost],
) -> CanonicalKey:
    links = [0] * len(effort.candidates)
    for s in _indices(vertices):
        for x in _indices(vertices & effort.helpers[s]):
            _link(links, x, s)
    r, L, edges = _merge_orders(
        _partition_component(effort, component, vertices, links, budget, weights, chain_cost)
        for component in _components(vertices, links)
    )
    n, e = vertices.bit_count(), len(edges)
    return _objective(weights, n, e, L, D), n, e, r, L, D, tuple(_indices(vertices)), edges


@dataclass(frozen=True)
class PreparedDeadlock:
    """A closed family of reachable masks omitting the required repertoire."""

    reachable_masks: frozenset[Mask]


@dataclass(frozen=True)
class _PreparedBranch:
    skill: int
    absent: _RepertoireNode
    present: _RepertoireNode


@dataclass(frozen=True)
class _RepertoireNode:
    required: Mask
    allowed: Mask
    reason: _Conflict | _StepClosed | _TaskClosed | PreparedDeadlock | _PreparedBranch


@dataclass(frozen=True)
class PreparedInfeasibilityCertificate:
    propagations: tuple[_Projection, ...]
    root: _RepertoireNode


@dataclass(frozen=True)
class PreparedOptimalResult:
    feasible: bool
    dag: MasteryDAG | None = None
    report: ValidationReport[Candidate] | None = None
    objective: Fraction | None = None
    n: int | None = None
    e: int | None = None
    r: int | None = None
    L: Fraction | None = None
    D: Fraction | None = None
    bits: int | None = None
    key: CanonicalKey | None = None
    certificate: PreparedInfeasibilityCertificate | None = None


def _validated_result(
    effort: PreparedEffort, budgets: Budgets, weights: ObjectiveWeights, key: CanonicalKey,
) -> PreparedOptimalResult:
    _, _, _, _, _, _, vertices, edges = key
    candidates = effort.candidates
    dag = MasteryDAG(effort.observed, (candidates[i] for i in vertices),
                     ((candidates[x], candidates[s]) for x, s in edges))
    report = validate_prepared_dag(effort, dag, budgets)
    if not report.admissible or dag.edges != report.covers:
        raise RuntimeError("Constructed order failed prepared validation")
    n, e, r = len(dag.vertices), len(dag.covers), len(dag.transitive_closure)
    L = report.total_learn_effort
    assert L is not None
    alphas = weights.weights_for(effort.observed)
    D = sum((_weighted_mean(report.task_solutions[q].mean, alphas[q]) for q in alphas), Fraction())
    J = _objective(weights, n, e, L, D)
    edge_ids = tuple(sorted((effort._index[x], effort._index[s]) for x, s in dag.covers))
    if key != (J, n, e, r, L, D, tuple(_indices(effort.mask(dag.vertices))), edge_ids):
        raise RuntimeError("Constructed optimum disagrees with its freshly validated key")
    return PreparedOptimalResult(True, dag, report, J, n, e, r, L, D,
                                 description_bits(len(candidates), n, e), key)


def construct_optimal_prepared_dag(
    effort: PreparedEffort, budgets: Budgets, weights: ObjectiveWeights,
) -> PreparedOptimalResult:
    """Find the canonical prepared optimum or certify every repertoire infeasible."""
    bounds = budgets.bounds_for(effort.observed)
    alphas = weights.weights_for(effort.observed)
    budget = budgets.learn_budget
    required, allowed = 0, (1 << len(effort.candidates)) - 1
    projections = []
    tables: dict[int, list[tuple[Mask, Fraction]]] = {}
    for q in _task_order(effort.supports):
        support, request = effort.supports[q], effort.requests[q]
        projection = _Projection(q, required & support, allowed & support)
        projections.append(projection)
        rows = []
        for mask in _subsets(projection.required, projection.allowed):
            worst, mean = effort.task(q, mask)
            if worst <= bounds[request]:
                rows.append((mask, _weighted_mean(mean, alphas[request])))
        if not rows:
            root = _RepertoireNode(required, allowed, _TaskClosed(q))
            return PreparedOptimalResult(False, certificate=PreparedInfeasibilityCertificate(tuple(projections), root))
        tables[q] = rows
        required, allowed = _forced_masks((mask for mask, _ in rows), required, allowed, support)

    chain_cache: dict[Mask, Cost] = {}

    def chain_cost(mask: Mask) -> Cost:
        if mask not in chain_cache:
            chain_cache[mask] = _subset_dp(effort, mask, budget).cost
        return chain_cache[mask]

    root = required, allowed
    pending = [root]
    decisions = {}
    best = None
    while pending:
        required, allowed = state = pending.pop()
        decision: _Conflict | _StepClosed | _TaskClosed | PreparedDeadlock | int
        if required & ~allowed:
            decision = _Conflict()
        else:
            limits = {s: effort.learning(s, allowed) for s in _indices(required)}
            failed = next((s for s, price in limits.items() if price > budget), None)
            if failed is not None:
                decision = _StepClosed(failed, limits[failed])
            else:
                D = Fraction()
                for q, rows in tables.items():
                    support = effort.supports[q]
                    mean = min((mean for mask, mean in rows
                                if _within(required & support, allowed & support, mask)), default=None)
                    if mean is None:
                        decision = _TaskClosed(q)
                        break
                    D += mean
                else:
                    lower = _objective(weights, required.bit_count(), 0, sum(limits.values(), Fraction()), D)
                    if best is not None and lower > best[0]:
                        continue
                    if required == allowed:
                        chain = _subset_dp(effort, required, budget)
                        chain_cache[required] = chain.cost
                        if chain.cost != inf:
                            key = _fixed_key(effort, required, budget, weights, D, chain_cost)
                            if best is None or key < best:
                                best = key
                                decisions.clear()
                            continue
                        decision = PreparedDeadlock(frozenset(chain.reachable_masks))
                    else:
                        decision = next(_indices(allowed & ~required))
                        bit = 1 << decision
                        pending.extend(((required | bit, allowed), (required, allowed ^ bit)))
        if best is None:
            decisions[state] = decision

    if best is not None:
        return _validated_result(effort, budgets, weights, best)

    closed: dict[tuple[Mask, Mask], _RepertoireNode] = {}
    for (required, allowed), reason in reversed(decisions.items()):
        if isinstance(reason, int):
            bit = 1 << reason
            reason = _PreparedBranch(reason, closed.pop((required, allowed ^ bit)),
                                     closed.pop((required | bit, allowed)))
        closed[required, allowed] = _RepertoireNode(required, allowed, reason)
    return PreparedOptimalResult(False, certificate=PreparedInfeasibilityCertificate(tuple(projections), closed[root]))


def verify_prepared_infeasibility_certificate(
    effort: PreparedEffort, budgets: Budgets, certificate: PreparedInfeasibilityCertificate,
) -> bool:
    """Replay task projections, branch coverage, and affordable-addition closure."""
    if not isinstance(certificate, PreparedInfeasibilityCertificate):
        return False
    bounds = budgets.bounds_for(effort.observed)
    budget = budgets.learn_budget
    supports = effort.supports
    order = _task_order(supports)
    if len(certificate.propagations) > len(order):
        return False
    required, allowed = 0, (1 << len(effort.candidates)) - 1
    tables = {}
    for index, projection in enumerate(certificate.propagations):
        q = order[index]
        support, request = supports[q], effort.requests[q]
        if projection != _Projection(q, required & support, allowed & support):
            return False
        rows = [
            mask for mask in _subsets(projection.required, projection.allowed)
            if effort.solve(request, effort.selected(mask)).worst <= bounds[request]
        ]
        if not rows:
            return (
                index + 1 == len(certificate.propagations)
                and certificate.root == _RepertoireNode(required, allowed, _TaskClosed(q))
            )
        tables[q] = rows
        required, allowed = _forced_masks(rows, required, allowed, support)
    if len(tables) != len(order):
        return False

    pending = [(required, allowed, certificate.root)]
    while pending:
        required, allowed, node = pending.pop()
        if not isinstance(node, _RepertoireNode) or (node.required, node.allowed) != (required, allowed):
            return False
        reason = node.reason
        if isinstance(reason, _Conflict):
            if not required & ~allowed:
                return False
        elif isinstance(reason, _StepClosed):
            s = reason.skill
            if type(s) is not int or not 0 <= s < len(effort.candidates) or not required & (1 << s):
                return False
            price = effort.learn(effort.candidates[s], effort.selected(allowed & ~(1 << s)))
            if price != reason.cost or price <= budget:
                return False
        elif isinstance(reason, _TaskClosed):
            if reason.task not in tables:
                return False
            support = supports[reason.task]
            if any(_within(required & support, allowed & support, mask) for mask in tables[reason.task]):
                return False
        elif isinstance(reason, PreparedDeadlock):
            masks = reason.reachable_masks
            if (
                required != allowed or not isinstance(masks, frozenset) or 0 not in masks or allowed in masks
                or any(type(mask) is not int or mask < 0 or mask & allowed != mask for mask in masks)
            ):
                return False
            for mask in masks:
                mastered = effort.selected(mask)
                for s in _indices(allowed & ~mask):
                    if mask | (1 << s) not in masks and effort.learn(effort.candidates[s], mastered) <= budget:
                        return False
        elif isinstance(reason, _PreparedBranch):
            undecided = allowed & ~required
            if not undecided or reason.skill != next(_indices(undecided)):
                return False
            bit = 1 << reason.skill
            pending.extend(((required | bit, allowed, reason.present), (required, allowed ^ bit, reason.absent)))
        else:
            return False
    return True
