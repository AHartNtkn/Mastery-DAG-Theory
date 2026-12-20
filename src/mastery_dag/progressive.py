"""Exact scope certification, practiced-element transfer, and M4a construction."""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from math import inf
from types import MappingProxyType
from typing import Iterable, Mapping, TypeAlias

from .candidates import Candidate, _nodes
from .dag import (
    Budgets, Edge, Rational, State, ValidationReport, _LearningStates, _PrerequisiteOrder,
    _explore_learning_space, _require_subset, _validate_order,
)
from .effort import (
    Accounting, Cost, DEFAULT_PARAMS, EffortParams, InputSolution, Minimum, Price, Solution,
)
from .optimize import (
    CanonicalKey, InfeasibilityCertificate, Mask, ObjectiveWeights, OptimalResult,
    _indices, _mask, _search, _verify_certificate, description_bits,
)
from .spec import Address, Primitive, Request, Tool, Value
from .trace import Context, Frame, Observations, Site, Trace

Scope: TypeAlias = frozenset[Context]


@dataclass(frozen=True)
class ScopedSkill:
    schema: Candidate
    contexts: Scope
    name: str = field(default="", compare=False)

    def __post_init__(self) -> None:
        contexts = frozenset(self.contexts)
        if not contexts:
            raise ValueError("A skill scope must be nonempty")
        object.__setattr__(self, "contexts", contexts)
        if not self.name:
            object.__setattr__(self, "name", f"{self.schema.name} ({len(contexts)} entries)")

    @property
    def rho(self) -> tuple[int, int]:
        return self.schema.rank, len(self.contexts)


@dataclass(frozen=True, init=False, eq=False)
class ScopeDictionary:
    """A fixed finite dictionary in schema and exploration order."""

    observed: Observations = field(repr=False)
    by_schema: Mapping[Candidate, tuple[ScopedSkill, ...]] = field(repr=False)
    full: Mapping[Candidate, ScopedSkill] = field(repr=False)
    skills: tuple[ScopedSkill, ...]
    index: Mapping[ScopedSkill, int] = field(repr=False)

    def __init__(
        self, observed: Observations,
        levels: Mapping[Candidate, Iterable[Scope | ScopedSkill]] | None = None,
    ) -> None:
        object.__setattr__(self, "observed", observed)
        if levels is not None and levels.keys() != set(observed.candidates):
            raise ValueError("Scope dictionary must index exactly the observed schemas")
        by_schema = {}
        for schema in observed.candidates:
            indices = {z: i for i, z in enumerate(observed.contexts(schema))}
            whole = frozenset(indices)
            entries = (whole,) if levels is None else levels[schema]
            scopes = {}
            for entry in entries:
                skill = entry if isinstance(entry, ScopedSkill) else ScopedSkill(schema, entry)
                if skill.schema != schema or not skill.contexts <= whole:
                    raise ValueError(f"Invalid scope extension for {schema.name}")
                scopes.setdefault(skill.contexts, ScopedSkill(schema, skill.contexts, skill.name))
            if whole not in scopes:
                raise ValueError(f"Scope dictionary requires the full level of {schema.name}")
            by_schema[schema] = tuple(
                scopes[scope] for scope in sorted(
                    scopes, key=lambda c: (len(c), tuple(sorted(indices[z] for z in c))),
                )
            )
        object.__setattr__(self, "by_schema", MappingProxyType(by_schema))
        object.__setattr__(self, "full", MappingProxyType({
            schema: scopes[-1] for schema, scopes in by_schema.items()
        }))
        skills = tuple(skill for scopes in by_schema.values() for skill in scopes)
        object.__setattr__(self, "skills", skills)
        object.__setattr__(self, "index", MappingProxyType({skill: i for i, skill in enumerate(skills)}))


@dataclass(frozen=True)
class ActionKey:
    schema: Candidate
    tool: Tool
    site: Site
    primitive: Primitive
    operands: object = field(hash=False)
    result: object = field(hash=False)


@dataclass(frozen=True)
class HoldingKey:
    schema: Candidate
    tool: Tool
    declaration: int
    acquisition: Site
    release: Site
    values: tuple[Value, ...] = field(hash=False)
    actions: tuple[ActionKey, ...]


TransferKey: TypeAlias = ActionKey | HoldingKey
ScopedState: TypeAlias = State[ScopedSkill]


def _frame_keys(frame: Frame) -> tuple[dict[int, ActionKey], dict[int, HoldingKey]]:
    schema, tool = frame.candidate, frame.context.tool
    actions = {}
    iteration_actions: dict[int, list[ActionKey]] = defaultdict(list)
    for index, event in enumerate(frame.events):
        if event.kind in {"F", "P", "T"} and event.site is not None and not event.coordination:
            assert isinstance(event.declaration, Primitive)
            key = ActionKey(schema, tool, event.site, event.declaration, event.operands, event.result)
            actions[index] = key
            for iteration in event.iterations[len(frame.enclosing_iterations):]:
                iteration_actions[iteration].append(key)

    holdings = {}
    eligible = (
        u for u in frame.holdings
        if u.release is not None and len(u.iterations) > len(frame.enclosing_iterations)
        and not (u.crosses_loop or u.crosses_call or u.crosses_paper)
        and iteration_actions.get(u.iterations[-1])
    )
    declarations = None
    for u in eligible:
        if declarations is None:
            storage = dict.fromkeys(
                node.storage for node in _nodes(schema.production.body) if isinstance(node, Address)
            )
            declarations = {slot: index for index, slot in enumerate(storage)}
        assert u.release is not None
        holdings[u.id] = HoldingKey(
            schema, tool, declarations[u.storage], u.acquisition, u.release,
            u.values, tuple(iteration_actions[u.iterations[-1]]),
        )
    return actions, holdings


def root_transfer_keys(trace: Trace) -> frozenset[TransferKey]:
    """Return K(pi) for a single-root isolated replay."""
    root, = trace.attempts
    actions, holdings = _frame_keys(root)
    return frozenset((*actions.values(), *holdings.values()))


@dataclass(frozen=True)
class _Credit:
    coverage: Scope
    keys: frozenset[TransferKey]
    full: bool

    def covers(self, frame: Frame) -> bool:
        return self.full if frame.outcome == "miss" else frame.succeeded and frame.context in self.coverage


_NO_CREDIT = _Credit(frozenset(), frozenset(), False)


class _TraceCost:
    """A compiled trace with per-frame direct work and individual live holdings."""

    def __init__(self, trace: Trace, params: EffortParams) -> None:
        self.trace = trace
        self.params = params
        prices = {"F": params.f, "P": params.p, "T": params.r, "I": params.i}
        self.frames = tuple(trace.frames())
        self.direct = []
        self.holdings = []
        for frame in self.frames:
            actions, holdings = _frame_keys(frame)
            self.direct.append(tuple(
                (prices[event.kind], actions.get(i))
                for i, event in enumerate(frame.events) if event.kind in prices
            ))
            self.holdings.append(tuple((u.id, holdings.get(u.id)) for u in frame.holdings))
        self.overhead = Accounting.from_trace(trace, params).overhead
        self.loads = tuple(dict.fromkeys(
            (instant.shared, frozenset(instant.private_holdings)) for instant in trace.instants
        ))
        if any(len(instant.private_holdings) != sum(n for _, n in instant.private) for instant in trace.instants):
            raise ValueError("Scoped pricing requires private holding annotations from trace execution")

    def work(
        self, credit: Mapping[Candidate, _Credit], focal: _Credit | None = None,
    ) -> tuple[Fraction, int]:
        total = self.overhead
        unmasked = set()
        for i, (frame, direct, holdings) in enumerate(zip(self.frames, self.direct, self.holdings)):
            eligible = focal if i == 0 and focal is not None else credit.get(frame.candidate, _NO_CREDIT)
            if eligible.covers(frame):
                continue
            keys = eligible.keys if frame.succeeded else frozenset()
            total += sum(price for price, key in direct if key not in keys)
            unmasked.update(holding for holding, key in holdings if key not in keys)
        peak = max(shared + len(live & unmasked) for shared, live in self.loads)
        return total + self.params.w * peak, peak

    def allows_open(self, credit: Mapping[Candidate, _Credit]) -> bool:
        return all(credit.get(frame.candidate, _NO_CREDIT).covers(frame) for frame in self.trace.attempts)

    def price(self, credit: Mapping[Candidate, _Credit], cues: Mapping[object, int]) -> Price:
        work, _ = self.work(credit)
        fan = sum(cues.get(frame.candidate.cue, 0) - (frame.candidate in credit) for frame in self.frames)
        return Price(work, self.params.lam * fan)


class ScopedEffort:
    """Compile transfer sets and price prompted certification and open execution."""

    def __init__(self, dictionary: ScopeDictionary, params: EffortParams = DEFAULT_PARAMS) -> None:
        self.dictionary = dictionary
        self.params = params
        by_entry = {
            h: {
                z: frozenset.intersection(*(root_transfer_keys(trace) for trace in traces))
                for z, traces in contexts.items()
            }
            for h, contexts in dictionary.observed.replays.items()
        }
        self.transfer_keys: Mapping[ScopedSkill, frozenset[TransferKey]] = MappingProxyType({
            skill: frozenset().union(*(by_entry[skill.schema][z] for z in skill.contexts))
            for skill in dictionary.skills
        })
        self._traces: dict[int, _TraceCost] = {}

    def _trace(self, trace: Trace) -> _TraceCost:
        key = id(trace)
        if key not in self._traces:
            self._traces[key] = _TraceCost(trace, self.params)
        return self._traces[key]

    def _selected(self, mastered: Iterable[ScopedSkill]) -> ScopedState:
        selected = frozenset(mastered)
        _require_subset(selected, self.transfer_keys.keys(), "Mastery")
        return selected

    def _credit(self, selected: ScopedState) -> dict[Candidate, _Credit]:
        grouped = defaultdict(list)
        for skill in selected:
            grouped[skill.schema].append(skill)
        return {
            schema: _Credit(
                frozenset().union(*(skill.contexts for skill in levels)),
                frozenset().union(*(self.transfer_keys[skill] for skill in levels)),
                self.dictionary.full[schema] in levels,
            )
            for schema, levels in grouped.items()
        }

    def work(self, trace: Trace, mastered: Iterable[ScopedSkill] = ()) -> tuple[Fraction, int]:
        """Price A and the residual peak for a fixed trace, without certification screening."""
        return self._trace(trace).work(self._credit(self._selected(mastered)))

    def price_trace(self, trace: Trace, mastered: Iterable[ScopedSkill] = ()) -> Price:
        credit = self._credit(self._selected(mastered))
        return self._trace(trace).price(credit, Counter(schema.cue for schema in credit))

    def certification_costs(
        self, skill: ScopedSkill, mastered: Iterable[ScopedSkill] = (),
    ) -> Mapping[Context, Fraction]:
        selected = self._selected(mastered)
        if skill not in self.transfer_keys or skill in selected:
            raise ValueError("Certification requires a dictionary skill absent from mastery")
        eligible = frozenset(
            level for level in selected if level.schema == skill.schema and level.contexts < skill.contexts
        )
        focal = self._credit(eligible).get(skill.schema, _NO_CREDIT)
        credit = self._credit(selected)
        return MappingProxyType({
            z: min(self._trace(trace).work(credit, focal)[0] for trace in traces)
            for z, traces in self.dictionary.observed.replays[skill.schema].items() if z in skill.contexts
        })

    def learn(self, skill: ScopedSkill, mastered: Iterable[ScopedSkill] = ()) -> Fraction:
        return max(self.certification_costs(skill, mastered).values())

    def solve(self, request: Request, mastered: Iterable[ScopedSkill] = ()) -> Solution:
        credit = self._credit(self._selected(mastered))
        cues = Counter(h.cue for h in credit)
        inputs = []
        for argument, traces in zip(request.profile, self.dictionary.observed.target_runs[request]):
            minimum, minima = inf, []
            for trace in traces:
                if trace.answer is None:
                    continue
                stats = self._trace(trace)
                if not stats.allows_open(credit):
                    continue
                price = stats.price(credit, cues)
                if price.total < minimum:
                    minimum, minima = price.total, []
                if price.total == minimum:
                    minima.append(Minimum(trace, price))
            inputs.append(InputSolution(argument, minimum, tuple(minima)))
        masses = request.masses
        assert masses is not None
        worst = max(entry.cost for entry in inputs)
        mean = inf if worst == inf else sum(
            (mass * entry.cost for mass, entry in zip(masses, inputs)), Fraction()
        )
        return Solution(worst, mean, tuple(inputs))


@dataclass(frozen=True, init=False)
class ScopedDAG(_PrerequisiteOrder[ScopedSkill]):
    dictionary: ScopeDictionary = field(repr=False, compare=False)

    def __init__(
        self, dictionary: ScopeDictionary, vertices: Iterable[ScopedSkill],
        edges: Iterable[Edge[ScopedSkill]] = (),
    ) -> None:
        super().__init__(dictionary.skills, vertices, edges)
        object.__setattr__(self, "dictionary", dictionary)

    def _with_order(self, vertices: ScopedState, edges: frozenset[Edge[ScopedSkill]]) -> ScopedDAG:
        return ScopedDAG(self.dictionary, vertices, edges)


@dataclass(frozen=True)
class ScopedValidationReport(ValidationReport[ScopedSkill]):
    @property
    def admissible(self) -> bool:
        return super().admissible and not self.transitively_redundant_edges


def validate_scoped_dag(
    effort: ScopedEffort, dag: ScopedDAG, budgets: Budgets,
) -> ScopedValidationReport:
    dictionary = effort.dictionary
    return _validate_order(
        dictionary.skills, dag, budgets, budgets.bounds_for(dictionary.observed),
        effort.learn, effort.solve, lambda skill: skill.rho, ScopedValidationReport,
    )


@dataclass(frozen=True)
class ScopedLearningSpace(_LearningStates[ScopedSkill]):
    dictionary: ScopeDictionary = field(repr=False, compare=False)

    @property
    def canonical_dag(self) -> ScopedDAG | None:
        covers = self._canonical_covers()
        return None if covers is None else ScopedDAG(self.dictionary, self.subset, covers)


def scoped_learning_space(
    effort: ScopedEffort, subset: Iterable[ScopedSkill], learn_budget: Rational,
) -> ScopedLearningSpace:
    dictionary = effort.dictionary
    states = _explore_learning_space(dictionary.skills, subset, learn_budget, effort.learn)
    return ScopedLearningSpace(states.subset, states.states, states._fringes, dictionary)


def _task_supports(dictionary: ScopeDictionary) -> tuple[Mask, ...]:
    observed = dictionary.observed
    by_cue = defaultdict(int)
    for i, skill in enumerate(dictionary.skills):
        by_cue[skill.schema.cue] |= 1 << i
    return tuple(
        _mask(i for traces in observed.target_runs[q] for trace in traces if trace.answer is not None
              for frame in trace.frames() for i in _indices(by_cue[frame.candidate.cue]))
        for q in observed.space.specification.requests
    )


def _selected(dictionary: ScopeDictionary, mask: Mask) -> ScopedState:
    return frozenset(dictionary.skills[i] for i in _indices(mask))


def _learning_background(dictionary: ScopeDictionary, skill: ScopedSkill) -> ScopedState:
    replays = dictionary.observed.replays[skill.schema]
    descendants = {
        frame.candidate for z in skill.contexts for trace in replays[z]
        for frame in trace.attempts[0].walk() if frame is not trace.attempts[0]
    }
    return frozenset(x for x in dictionary.by_schema[skill.schema] if x.contexts < skill.contexts) | {
        x for h in descendants for x in dictionary.by_schema[h]
    }


class _ScopedCosts:
    def __init__(self, effort: ScopedEffort) -> None:
        self.effort = effort
        dictionary = effort.dictionary
        self.candidates = dictionary.skills
        self.requests = dictionary.observed.space.specification.requests
        self.supports = _task_supports(dictionary)
        self.helpers = tuple(self._helpers(skill) for skill in self.candidates)
        self.learn_cache: dict[tuple[int, Mask], Fraction] = {}
        self.task_cache: dict[tuple[int, Mask], tuple[Cost, Cost]] = {}

    def _helpers(self, skill: ScopedSkill) -> Mask:
        dictionary = self.effort.dictionary
        helpers = _learning_background(dictionary, skill)
        assert all(x.rho < skill.rho for x in helpers)
        return _mask(dictionary.index[x] for x in helpers)

    def learning(self, skill: int, preparation: Mask) -> Fraction:
        active = preparation & self.helpers[skill]
        key = skill, active
        if key not in self.learn_cache:
            self.learn_cache[key] = self.effort.learn(
                self.candidates[skill], _selected(self.effort.dictionary, active),
            )
        return self.learn_cache[key]

    def task(self, q: int, vertices: Mask) -> tuple[Cost, Cost]:
        active = vertices & self.supports[q]
        key = q, active
        if key not in self.task_cache:
            self.task_cache[key] = self.effort.solve(
                self.requests[q], _selected(self.effort.dictionary, active),
            ).coordinates
        return self.task_cache[key]


ScopedOptimalResult: TypeAlias = OptimalResult[ScopedDAG, ScopedValidationReport]


def construct_optimal_scoped_dag(
    effort: ScopedEffort, budgets: Budgets, weights: ObjectiveWeights,
) -> ScopedOptimalResult:
    """Apply the exact component and tree search with lexicographically lower helpers."""
    dictionary = effort.dictionary
    observed = dictionary.observed
    alphas = weights.weights_for(observed)

    def validate(key: CanonicalKey) -> ScopedOptimalResult:
        objective, n, e, r, L, D, ids, edges = key
        skills = dictionary.skills
        dag = ScopedDAG(dictionary, (skills[i] for i in ids), ((skills[x], skills[s]) for x, s in edges))
        report = validate_scoped_dag(effort, dag, budgets)
        if (
            not report.admissible or len(dag.transitive_closure) != r or report.total_learn_effort != L
            or sum((alphas[q] * solution.mean for q, solution in report.task_solutions.items()), Fraction()) != D
        ):
            raise RuntimeError("Constructed optimum disagrees with scoped admissibility")
        return OptimalResult(
            True, dag, report, objective, n, e, r, L, D,
            description_bits(len(skills), n, e), key,
        )

    return _search(
        _ScopedCosts(effort), budgets.learn_budget, weights, budgets.bounds_for(observed), alphas, validate,
    )


def verify_scoped_infeasibility_certificate(
    effort: ScopedEffort, budgets: Budgets, certificate: InfeasibilityCertificate,
) -> bool:
    """Replay the task projections and closed branches with the scoped effort queries."""
    dictionary = effort.dictionary
    observed = dictionary.observed
    bounds = budgets.bounds_for(observed)
    requests = observed.space.specification.requests

    def step(skill: int, mask: Mask) -> Fraction:
        return effort.learn(dictionary.skills[skill], _selected(dictionary, mask & ~(1 << skill)))

    def passing(task: int, mask: Mask) -> bool:
        request = requests[task]
        return effort.solve(request, _selected(dictionary, mask)).worst <= bounds[request]

    return _verify_certificate(
        certificate, len(dictionary.skills), _task_supports(dictionary), budgets.learn_budget, step, passing,
    )
