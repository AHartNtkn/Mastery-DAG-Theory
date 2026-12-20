"""Finite M4c amalgamation, priced separation, and Pareto membership."""

from __future__ import annotations

from dataclasses import dataclass, fields, replace
from fractions import Fraction
from itertools import product
from types import MappingProxyType
from typing import Callable, Iterable, Iterator, Mapping, Sequence, TypeVar

from .candidates import Candidate, _nodes
from .cross_rep import (
    PreparationModel, PreparationRecord, PreparedEffort, PreparedOptimalResult, _objective,
    _validated_result, validate_prepared_dag,
)
from .dag import Budgets, MasteryDAG, Rational
from .effort import Cost, DEFAULT_PARAMS, EffortParams, _reference_offset, learning_charge
from .optimize import (
    CanonicalKey, IndexEdge, ObjectiveWeights, _SearchCosts, _full_mask, _indices, _order_choices,
)
from .spec import (
    Apply, Contract, Finish, Operation, Presentation, Primitive, Production, Request,
    Sort, Specification, SpecificationError, Theory,
)
from .trace import Cell, Frame, Observations, Trace, observe

Declaration = TypeVar("Declaration")


@dataclass(frozen=True)
class TheoryComponent:
    specification: Specification
    budgets: Budgets
    preparation: PreparationModel | None = None
    task_weights: Mapping[Request, Rational] | None = None

    def __post_init__(self) -> None:
        requests = self.specification.requests
        if len(requests) != len(set(requests)):
            raise SpecificationError("A component needs a distinct Request for every task occurrence")
        if self.preparation is not None and self.preparation.observed.space.specification != self.specification:
            raise SpecificationError("Component preparation belongs to a different specification")
        if isinstance(self.budgets.target_bounds, Mapping) and self.budgets.target_bounds.keys() != set(requests):
            raise SpecificationError("Component target bounds must index every task occurrence")
        if self.task_weights is not None:
            try:
                weights = ObjectiveWeights(1, 0, 0, 0, self.task_weights).task_weights
            except ValueError as exc:
                raise SpecificationError(str(exc)) from exc
            assert weights is not None
            if weights.keys() != set(requests):
                raise SpecificationError("Component task weights must index every task occurrence")
            object.__setattr__(self, "task_weights", weights)


@dataclass(frozen=True)
class BridgeData:
    """Supporting declarations after transport to shared canonical identities.

    Reuse the declaration object for each identification. Supply complete finite
    carriers to check interpretation and laws by enumeration. Other laws and view
    restrictions remain obligations of the supplied interpretation and plans.
    """

    theory: Theory = Theory()
    operations: tuple[Operation, ...] = ()
    preparation: Callable[[Observations], Iterable[PreparationRecord]] | None = None
    node_bound: int | None = None
    finite_carriers: Mapping[Sort, tuple[object, ...]] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "operations", tuple(self.operations))
        if self.finite_carriers is not None:
            object.__setattr__(self, "finite_carriers", MappingProxyType({
                sort: tuple(values) for sort, values in self.finite_carriers.items()
            }))


@dataclass(frozen=True)
class CombinedSpecification:
    components: tuple[TheoryComponent, ...]
    effort: PreparedEffort
    budgets: Budgets
    task_weights: Mapping[Request, Fraction]
    request_groups: tuple[tuple[Request, ...], ...]

    @property
    def specification(self) -> Specification:
        return self.effort.observed.space.specification

    @property
    def observed(self) -> Observations:
        return self.effort.observed

    def objective_weights(self, weights: ObjectiveWeights) -> ObjectiveWeights:
        return replace(weights, task_weights=self.task_weights)


def _declaration_union(groups: Iterable[Iterable[Declaration]]) -> tuple[Declaration, ...]:
    # Names need not be unique across disjoint copies.
    return tuple({id(item): item for group in groups for item in group}.values())


def _merge_theory(
    theories: Sequence[Theory], carriers: Mapping[Sort, tuple[object, ...]],
) -> Theory:
    sorts = _declaration_union(theory.sorts for theory in theories)
    operations = _declaration_union(theory.operations for theory in theories)
    laws = _declaration_union(theory.laws for theory in theories)
    declared = set(sorts)
    if any(not {*symbol.inputs, symbol.output} <= declared for symbol in operations):
        raise SpecificationError("A theory symbol uses an undeclared sort")
    if any(not set(law.variables) <= declared for law in laws):
        raise SpecificationError("A theory law uses an undeclared sort")
    if not carriers.keys() <= declared:
        raise SpecificationError("A finite carrier uses an undeclared sort")
    try:
        for sort, values in carriers.items():
            if any(not sort.contains(value) for value in values):
                raise SpecificationError(f"Out-of-sort element in carrier for {sort.name}")
        for symbol in operations:
            if all(sort in carriers for sort in symbol.inputs):
                for args in product(*(carriers[sort] for sort in symbol.inputs)):
                    if symbol.domain(args):
                        value = symbol.interpret(*args)
                        if not symbol.output.contains(value) or (
                            symbol.output in carriers and value not in carriers[symbol.output]
                        ):
                            raise SpecificationError(f"Out-of-sort result from {symbol.name}")
        for law in laws:
            if all(sort in carriers for sort in law.variables) and any(
                not law.holds(*args) for args in product(*(carriers[sort] for sort in law.variables))
            ):
                raise SpecificationError(f"Joint interpretation violates law {law.name}")
    except SpecificationError:
        raise
    except Exception as exc:
        raise SpecificationError(f"Undefined finite theory interpretation: {exc}") from exc
    return Theory(sorts, operations, laws)


def _merge_presentations(presentations: Iterable[Presentation]) -> Presentation:
    bodies: dict[Contract, list[Production]] = {}
    bounds: dict[Contract, list[int | None]] = {}
    primitives: dict[Contract, Primitive] = {}
    for presentation in presentations:
        cap = presentation.node_bound
        if cap is not None and (type(cap) is not int or cap < 1):
            raise SpecificationError("The production node bound must be a positive integer")
        seen: set[Contract] = set()
        for operation in presentation.operations:
            contract = operation.contract
            if contract in seen or not operation.productions:
                raise SpecificationError(f"Expected one nonempty grammar for {contract.name}")
            seen.add(contract)
            limits = operation.production_bounds
            if limits is None:
                limits = (None,) * len(operation.productions)
            if len(limits) != len(operation.productions) or any(
                limit is not None and (type(limit) is not int or limit < 1) for limit in limits
            ):
                raise SpecificationError(f"Invalid production bounds for {contract.name}")
            bodies.setdefault(contract, []).extend(operation.productions)
            bounds.setdefault(contract, []).extend(
                min((n for n in (cap, limit) if n is not None), default=None) for limit in limits
            )
            for body in operation.productions:
                for node in _nodes(body.body):
                    if isinstance(node, (Apply, Finish)):
                        primitive = node.primitive if isinstance(node, Apply) else node.formatter
                        canonical = primitives.setdefault(primitive.contract, primitive)
                        if canonical.kind != primitive.kind or canonical.interpret is not primitive.interpret:
                            raise SpecificationError(f"Conflicting primitives at {primitive.contract.name}")
    return Presentation(tuple(
        Operation(contract, tuple(productions), tuple(bounds[contract]))
        for contract, productions in bodies.items()
    ))


def combine_specifications(
    components: Iterable[TheoryComponent], bridge: BridgeData = BridgeData(), *,
    params: EffortParams = DEFAULT_PARAMS,
) -> CombinedSpecification:
    """Union canonical declarations and reobserve the full, bounded grammar."""
    parts = tuple(components)
    if not parts:
        raise SpecificationError("Amalgamation needs at least one component")
    budget = parts[0].budgets.learn_budget
    if any(part.budgets.learn_budget != budget for part in parts):
        raise SpecificationError("Amalgamation requires one common learning budget")
    specs = tuple(part.specification for part in parts)
    theory = _merge_theory(tuple(spec.theory for spec in specs) + (bridge.theory,), bridge.finite_carriers or {})
    presentation = _merge_presentations((
        *(spec.presentation for spec in specs), Presentation(bridge.operations, bridge.node_bound),
    ))
    bounds: dict[Request, Rational] = {}
    alphas: dict[Request, Fraction] = {}
    request_groups = []
    for part in parts:
        local_bounds = part.budgets.target_bounds
        group = []
        for request in part.specification.requests:
            occurrence = replace(request) if request in bounds else request
            group.append(occurrence)
            bounds[occurrence] = local_bounds[request] if isinstance(local_bounds, Mapping) else local_bounds
            alphas[occurrence] = Fraction(1 if part.task_weights is None else part.task_weights[request])
        request_groups.append(tuple(group))
    observed = observe(Specification(theory, presentation, tuple(bounds)))
    records = [r for part in parts if part.preparation is not None for r in part.preparation.records]
    try:
        if bridge.preparation is not None:
            records.extend(bridge.preparation(observed))
        canonical = {skill: skill for skill in observed.candidates}
        transported = []
        for record in records:
            if not isinstance(record, PreparationRecord) or not record.alignments:
                raise SpecificationError("Expected a preparation record with paired observations")
            if record.target not in canonical or not record.background <= canonical.keys():
                raise SpecificationError("Preparation record contains a skill outside final observations")
            transported.append(PreparationRecord(
                canonical[record.target], (canonical[skill] for skill in record.background),
                record.alignments, record.credit,
            ))
        model = PreparationModel(observed, transported)
    except SpecificationError:
        raise
    except (TypeError, ValueError) as exc:
        raise SpecificationError(str(exc)) from exc
    return CombinedSpecification(parts, PreparedEffort(model, params), Budgets(budget, bounds),
                                 MappingProxyType(alphas), tuple(request_groups))


@dataclass(frozen=True)
class PriceMismatch:
    component: int
    item: Candidate | Request
    mastered: frozenset[Candidate]
    local: Cost
    joint: Cost
    input_index: int | None = None


@dataclass(frozen=True)
class SeparabilityReport:
    disjoint_candidates: bool
    task_accounting: bool
    common_prices: bool
    context_changes: tuple[tuple[int, Candidate], ...]
    replay_changes: tuple[tuple[int, Candidate], ...]
    replay_price_changes: tuple[tuple[int, Candidate], ...]
    offer_changes: tuple[tuple[int, Candidate], ...]
    task_trace_changes: tuple[tuple[int, Request], ...]
    cross_help: tuple[tuple[int, Candidate, Candidate], ...]
    foreign_cues: tuple[tuple[int, Candidate, Candidate], ...]
    foreign_frames: tuple[tuple[int, Request, Candidate], ...]
    learning_mismatch: PriceMismatch | None
    task_mismatch: PriceMismatch | None
    charge_mismatch: PriceMismatch | None

    @property
    def observation_stable(self) -> bool:
        return self.task_accounting and not (
            self.context_changes or self.replay_changes or self.replay_price_changes or self.task_trace_changes
        )

    @property
    def structurally_independent(self) -> bool:
        return (
            self.disjoint_candidates and self.common_prices and self.observation_stable
            and not (self.offer_changes or self.cross_help or self.foreign_cues or self.foreign_frames)
        )

    @property
    def separable(self) -> bool:
        return (
            self.disjoint_candidates and self.task_accounting and self.common_prices
            and self.learning_mismatch is None and self.task_mismatch is None
            and self.charge_mismatch is None
        )


def _mastery_sets(candidates: tuple[Candidate, ...]) -> Iterator[frozenset[Candidate]]:
    for mask in range(1 << len(candidates)):
        yield frozenset(candidates[i] for i in _indices(mask))


def _trace_data(trace: Trace) -> tuple:
    """Compare the observed execution modulo names of frame-local slots."""
    slots = {}

    def cell_key(cell: Cell) -> tuple:
        owner, storage, index = cell
        if owner is None:
            return cell
        slot = slots.setdefault((owner, storage), len(slots))
        return owner, slot, index

    def frame_key(frame: Frame) -> tuple:
        events = tuple(
            (e.kind, cell_key(e.operands) if e.kind in {"acquire", "update", "release", "R", "W"} else e.operands,
             e.result, e.declaration, None if e.child is None else frame_key(e.child),
             e.site, e.coordination, e.iterations)
            for e in frame.events
        )
        return (frame.id, frame.candidate, frame.context, frame.outcome, frame.answer, frame.next_goal, events,
                frame.entry, frame.exit, frame.loop_iterations)

    attempts = tuple(map(frame_key, trace.attempts))
    instants = tuple(
        (state.kind, state.active, tuple((cell_key(c), v) for c, v in state.internal),
         tuple((cell_key(c), v) for c, v in state.paper), state.shared, state.private)
        for state in trace.instants
    )
    return trace.argument, trace.tool, attempts, instants, trace.answer


def _same_traces(left: Iterable[Trace], right: Iterable[Trace]) -> bool:
    # Represented syntax may be unhashable. Enumeration order is immaterial.
    before, after = tuple(map(_trace_data, left)), tuple(map(_trace_data, right))
    return all(trace in after for trace in before) and all(trace in before for trace in after)


def _same_request(before: Request, after: Request) -> bool:
    return all(getattr(before, field.name) == getattr(after, field.name) for field in fields(Request))


def check_separability(
    separate: Iterable[PreparedEffort], combined: PreparedEffort,
) -> SeparabilityReport:
    """Check observational and structural conditions and all required price equalities.

    The joint request sequence follows the tagged concatenation of the local sequences.
    Bounds and task weights are required separately when gluing optimal designs.
    """
    locals_ = tuple(separate)
    observed = combined.observed
    ground = frozenset(combined.candidates)
    local_sets = tuple(frozenset(part.candidates) for part in locals_)
    disjoint = frozenset().union(*local_sets) == ground and sum(map(len, local_sets)) == len(ground)
    requests = tuple(q for part in locals_ for q in part.requests)
    task_accounting = (
        len(requests) == len(combined.requests) == len(set(combined.requests))
        and all(_same_request(q, joined) for q, joined in zip(requests, combined.requests))
    )
    common_prices = all(part.params == combined.params for part in locals_)
    contexts, replays, replay_prices, offers, routes = [], [], [], [], []
    cross_help, foreign_cues, foreign_frames = {}, {}, {}
    learning_mismatch = task_mismatch = charge_mismatch = None
    next_request = 0
    joint_masks = tuple(_mastery_sets(combined.candidates)) if disjoint and common_prices else ()
    for j, (part, local) in enumerate(zip(locals_, local_sets)):
        masks = tuple(_mastery_sets(tuple(skill for skill in part.candidates if skill in ground)))
        for skill in part.candidates:
            old = part.observed.replays[skill]
            new = observed.replays.get(skill, {})
            if old.keys() != new.keys():
                contexts.append((j, skill))
            shared_entries = old.keys() & new.keys()
            if any(not _same_traces(old[z], new[z]) for z in shared_entries):
                replays.append((j, skill))
            if common_prices and any(
                min(part.prepared_work(skill, trace, selected) for trace in old[z])
                != min(combined.prepared_work(skill, trace, selected) for trace in new[z])
                for selected in masks if skill not in selected for z in shared_entries
            ):
                replay_prices.append((j, skill))
            if skill in ground and any(
                part.model.credit(skill, selected) != combined.model.credit(skill, selected)
                for selected in masks if skill not in selected
            ):
                offers.append((j, skill))
            for group in new.values():
                for trace in group:
                    for frame in trace.frames():
                        if frame.candidate not in local:
                            cross_help[j, frame.candidate, skill] = None
            for record in combined.model.records:
                if record.target == skill:
                    for other in combined.candidates:
                        if other in record.background - local:
                            cross_help[j, other, skill] = None
            if learning_mismatch is None:
                for selected in joint_masks:
                    if skill in selected:
                        continue
                    before, after = part.learn(skill, selected & local), combined.learn(skill, selected)
                    if before != after:
                        learning_mismatch = PriceMismatch(j, skill, selected, before, after)
                        break
            if joint_masks and learning_mismatch is None and charge_mismatch is None:
                local_ref, joint_ref = part.reference_load(skill), combined.reference_load(skill)
                if _reference_offset(local_ref, part.params) != _reference_offset(joint_ref, combined.params):
                    charge_mismatch = PriceMismatch(
                        j, skill, frozenset(),
                        learning_charge(part.learn(skill), local_ref, part.params),
                        learning_charge(combined.learn(skill), joint_ref, combined.params),
                    )
        if not task_accounting:
            continue
        for q in part.requests:
            joined = combined.requests[next_request]
            next_request += 1
            old_runs, new_runs = part.observed.target_runs[q], observed.target_runs[joined]
            if any(not _same_traces(old, (t for t in new if all(f.candidate in local for f in t.frames())))
                   for old, new in zip(old_runs, new_runs)):
                routes.append((j, q))
            for group in new_runs:
                for trace in group:
                    if trace.answer is None:
                        continue
                    for frame in trace.frames():
                        skill = frame.candidate
                        if skill not in local:
                            foreign_frames[j, q, skill] = None
                        else:
                            for other in combined.candidates:
                                if other not in local and other.cue == skill.cue:
                                    foreign_cues[j, skill, other] = None
            if task_mismatch is None:
                local_rows = {m: part.solve(q, m).inputs for m in masks} if joint_masks else {}
                for selected in joint_masks:
                    before = local_rows[selected & local]
                    after = combined.solve(joined, selected).inputs
                    for i, (x, y) in enumerate(zip(before, after)):
                        if x.cost != y.cost:
                            task_mismatch = PriceMismatch(j, q, selected, x.cost, y.cost, i)
                            break
                    if task_mismatch is not None:
                        break
    return SeparabilityReport(
        disjoint, task_accounting, common_prices, tuple(contexts), tuple(replays), tuple(replay_prices),
        tuple(offers), tuple(routes), tuple(cross_help), tuple(foreign_cues), tuple(foreign_frames),
        learning_mismatch, task_mismatch, charge_mismatch,
    )


def _design_key(
    effort: PreparedEffort, budgets: Budgets, weights: ObjectiveWeights, dag: MasteryDAG,
) -> CanonicalKey:
    report = validate_prepared_dag(effort, dag, budgets)
    if not report.admissible:
        raise SpecificationError("Expected an admissible prepared design")
    Phi = report.Phi
    assert Phi is not None
    alphas = weights.weights_for(effort.observed)
    D = sum((Fraction(report.task_solutions[q].mean) * alphas[q] for q in alphas), Fraction())
    vertices = tuple(_indices(effort.mask(dag.vertices)))
    ids = {skill: i for i, skill in enumerate(effort.candidates)}
    edges = tuple(sorted((ids[x], ids[s]) for x, s in dag.covers))
    n, e, r = len(vertices), len(edges), len(dag.transitive_closure)
    return _objective(weights, n, r, Phi, D), n, r, Phi, D, e, vertices, edges


def glue_disjoint_results(
    combined: CombinedSpecification, separate: Iterable[PreparedEffort],
    results: Iterable[PreparedOptimalResult], weights: ObjectiveWeights,
) -> PreparedOptimalResult:
    """Glue feasible local optima and validate the union's additive coordinates.

    Canonical tie selection also requires the restricted global enumerations to
    select the supplied local winners.
    """
    parts, optima = tuple(separate), tuple(results)
    if len(parts) != len(optima) or len(parts) != len(combined.components):
        raise SpecificationError("Supply one effort and result per component")
    if not check_separability(parts, combined.effort).separable:
        raise SpecificationError("Gluing requires exact priced separation")
    vertices, edges, keys = set(), set(), []
    for part, result, component in zip(parts, optima, combined.components):
        if part.observed.space.specification != component.specification or not result.feasible or result.dag is None:
            raise SpecificationError("Expected a feasible result for each component")
        local_weights = replace(weights, task_weights=component.task_weights)
        key = _design_key(part, component.budgets, local_weights, result.dag)
        if key != result.key:
            raise SpecificationError("Local result disagrees with its validated coordinates")
        keys.append(key)
        vertices.update(result.dag.vertices)
        edges.update(result.dag.covers)
    joint_weights = combined.objective_weights(weights)
    dag = MasteryDAG(combined.observed, vertices, edges)
    key = _design_key(combined.effort, combined.budgets, joint_weights, dag)
    if dag.covers != edges or key[:6] != tuple(map(sum, zip(*(row[:6] for row in keys)))):
        raise SpecificationError("Joint design disagrees with additive coordinates")
    return _validated_result(combined.effort, combined.budgets, joint_weights, key)


def is_pareto_efficient_design(
    effort: PreparedEffort, budgets: Budgets, dag: MasteryDAG,
    task_weights: Mapping[Request, Rational] | None = None, *, primary: bool = False,
) -> bool:
    """Check design Pareto membership, or use the four priced coordinates with primary=True."""
    report = validate_prepared_dag(effort, dag, budgets)
    if not report.admissible:
        return False
    assert report.Phi is not None
    alphas = ObjectiveWeights(1, 1, 1, 1, task_weights).weights_for(effort.observed)
    means = tuple(Fraction(report.task_solutions[q].mean) for q in effort.requests)
    return _is_pareto_efficient(
        effort, budgets, effort.observed, alphas,
        (len(dag.vertices), len(dag.transitive_closure), report.Phi, means, len(dag.edges)),
        primary=primary,
    )


def _is_pareto_efficient(
    effort: _SearchCosts, budgets: Budgets, observed: Observations, alphas: Mapping[Request, Fraction],
    coordinates: tuple[int, int, Fraction, tuple[Fraction, ...], int],
    culmination: tuple[IndexEdge, ...] = (), *, primary: bool,
) -> bool:
    n, r, Phi, means, e = coordinates
    bounds = tuple(budgets.bounds_for(observed)[q] for q in effort.requests)
    fulls = _full_mask(len(effort.candidates), culmination)

    def task_coordinates(values: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        if primary:
            return (sum((alphas[q] * d for q, d in zip(effort.requests, values)), Fraction()),)
        return values

    terminal = task_coordinates(means)
    for mask in range(1 << len(effort.candidates)):
        size = mask.bit_count()
        if size > n or any(mask & (1 << s) and not mask & (1 << f) for s, f in culmination):
            continue
        costs = tuple(effort.task(i, mask & fulls) for i in range(len(bounds)))
        if any(worst > bound for (worst, _), bound in zip(costs, bounds)):
            continue
        rival_terminal = task_coordinates(tuple(Fraction(d) for _, d in costs))
        if any(d > limit for d, limit in zip(rival_terminal, terminal)):
            continue
        for pairs, learning, covers in _order_choices(
            mask, effort.order_support, effort.learning, budgets.learn_budget, culmination,
            charge=effort.charge,
        ):
            if pairs > r or learning > Phi or (not primary and len(covers) > e):
                continue
            if (size, pairs, learning, rival_terminal) != (n, r, Phi, terminal) or (
                not primary and len(covers) < e
            ):
                return False
    return True
