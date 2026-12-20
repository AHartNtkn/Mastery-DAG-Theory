"""Exact scope certification, practiced-element transfer, and M4a construction."""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field, fields
from fractions import Fraction
from functools import cached_property
from math import inf
from types import MappingProxyType
from typing import Callable, Iterable, Iterator, Literal as Kind, Mapping, TypeAlias

from .candidates import Candidate, CandidateSpace, _nodes
from .dag import (
    Budgets, Edge, Rational, State, ValidationReport, _LearningStates, _PrerequisiteOrder,
    _explore_learning_space, _require_subset, _validate_order,
)
from .effort import (
    Accounting, Cost, DEFAULT_PARAMS, EffortParams, InputSolution, Minimum, Price, Solution,
    automatic_entry_loads, learning_charge,
)
from .optimize import (
    CanonicalKey, InfeasibilityCertificate, Mask, ObjectiveWeights, OptimalResult,
    _indices, _mask, _objective, _search, _verify_certificate, description_bits,
)
from .spec import (
    Address, Apply, Call, Contract, Expr, For, Literal, Primitive, Request, SpecificationError, Statement,
    Tool, Value, While,
)
from .trace import Context, Decision, Frame, Observations, Site, Trace, replay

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
    dormant: Mapping[Candidate, tuple[ScopePredicate, ...]] = field(repr=False)
    generators: Mapping[ScopedSkill, tuple[ScopePredicate, ...]] = field(repr=False)

    def __init__(
        self, observed: Observations,
        levels: Mapping[Candidate, Iterable[Scope | ScopedSkill]] | None = None,
        *, ambient: ScopeDictionary | None = None,
    ) -> None:
        if levels is not None and levels.keys() != set(observed.candidates):
            raise ValueError("Scope dictionary must index exactly the observed schemas")
        by_schema = {}
        for schema in observed.candidates:
            contexts = observed.contexts(schema)
            indices = {z: i for i, z in enumerate(contexts)}
            whole = frozenset(indices)
            entries = (whole,) if levels is None else levels[schema]
            scopes = {}
            for entry in entries:
                skill = entry if isinstance(entry, ScopedSkill) else ScopedSkill(schema, entry)
                if skill.schema != schema or not skill.contexts <= whole:
                    raise ValueError(f"Invalid scope extension for {schema.name}")
                scope = frozenset(contexts[indices[z]] for z in skill.contexts)
                scopes.setdefault(scope, ScopedSkill(schema, scope, skill.name))
            if whole not in scopes:
                raise ValueError(f"Scope dictionary requires the full level of {schema.name}")
            by_schema[schema] = tuple(
                scopes[scope] for scope in sorted(
                    scopes, key=lambda c: (len(c), tuple(sorted(indices[z] for z in c))),
                )
            )
        self._initialize(observed, by_schema, ambient=ambient)

    def _initialize(
        self, observed: Observations, by_schema: dict[Candidate, tuple[ScopedSkill, ...]],
        *, ambient: ScopeDictionary | None = None,
        dormant: Mapping[Candidate, tuple[ScopePredicate, ...]] | None = None,
        generators: Mapping[ScopedSkill, tuple[ScopePredicate, ...]] | None = None,
    ) -> None:
        if ambient is not None:
            if set(by_schema) != set(ambient.by_schema):
                raise ValueError("Ambient dictionary must have the same schemas")
            ordered = {}
            for schema, population_levels in ambient.by_schema.items():
                local = {skill.contexts: skill for skill in by_schema[schema]}
                whole = by_schema[schema][-1].contexts
                if not whole <= ambient.full[schema].contexts:
                    raise ValueError("Local entries must belong to the ambient dictionary")
                restriction = tuple(skill.contexts & whole for skill in population_levels)
                if len(restriction) != len(local) or set(restriction) != local.keys():
                    raise ValueError("Ambient scope restriction must be bijective")
                ordered[schema] = tuple(local[scope] for scope in restriction)
            by_schema = ordered
        object.__setattr__(self, "dormant", MappingProxyType(dict(dormant or {})))
        object.__setattr__(self, "observed", observed)
        object.__setattr__(self, "by_schema", MappingProxyType(by_schema))
        object.__setattr__(self, "full", MappingProxyType({
            schema: scopes[-1] for schema, scopes in by_schema.items()
        }))
        skills = tuple(skill for scopes in by_schema.values() for skill in scopes)
        object.__setattr__(self, "generators", MappingProxyType({s: generators[s] for s in skills}
                                                               if generators is not None else {}))
        object.__setattr__(self, "skills", skills)
        object.__setattr__(self, "index", MappingProxyType({skill: i for i, skill in enumerate(skills)}))

    @cached_property
    def _scope_ids(self) -> Mapping[ScopedSkill, frozenset[int]]:
        return {s: frozenset(map(id, s.contexts)) for s in self.skills}

    @cached_property
    def _entry_dependencies(self) -> Mapping[Candidate, Mapping[int, frozenset[Candidate]]]:
        return {
            h: {id(z): frozenset(frame.candidate for t in traces for a in t.attempts[0].attempts
                                for frame in a.walk()) for z, traces in rows.items()}
            for h, rows in self.observed.replays.items()
        }


_Statistic: TypeAlias = Kind["trips", "test", "returns", "nonzero", "peak", "work", "variety"]
_CountKey: TypeAlias = tuple[_Statistic, Site | None, bool | int | None]


@dataclass(frozen=True)
class ScopeColumn:
    """One scalar observable in the automatic dictionary rule."""

    kind: _Statistic
    site: Site | None = None
    operation: str = ""
    outcome: bool | None = None
    field_index: int | None = None  # Zero-based position in the declared return product.

    @property
    def _count_key(self) -> _CountKey:
        return self.kind, self.site, self.outcome if self.kind == "test" else self.field_index

    @property
    def description(self) -> str:
        if self.kind == "peak":
            return "fresh peak internal load"
        if self.kind == "work":
            return "fan-free fresh work"
        if self.kind == "variety":
            return "distinct root procedural keys"
        site = "/".join(map(str, self.site or ()))
        if self.kind == "trips":
            return f"{self.operation} at {site} entered iterations"
        if self.kind == "test":
            return f"{self.operation} at {site} {str(self.outcome).lower()} outcomes"
        if self.kind == "returns":
            return f"{self.operation} at {site} successful returns"
        assert self.field_index is not None
        return f"{self.operation} at {site} returns with nonzero integer field {self.field_index + 1}"


def _ast_sites(tree: object, site: Site) -> Iterator[tuple[Site, object]]:
    """Walk in AST preorder using the executor's site path components."""
    if isinstance(tree, (Expr, Statement, Address)):
        yield site, tree
        if not isinstance(tree, Literal):
            for member in fields(tree):
                yield from _ast_sites(getattr(tree, member.name), (*site, member.name))
    elif isinstance(tree, tuple):
        for index, node in enumerate(tree):
            yield from _ast_sites(node, (*site, index))


def scope_columns(schema: Candidate) -> tuple[ScopeColumn, ...]:
    """Return the canonical column order, including sites absent from every replay."""
    loops, tests, calls = [], [], []
    for site, node in _ast_sites(schema.production.body, ("body",)):
        if isinstance(node, (For, While)):
            loops.append(ScopeColumn("trips", site, type(node).__name__))
        elif isinstance(node, Apply) and node.primitive.kind == "T":
            tests.extend(ScopeColumn("test", site, node.primitive.contract.name, outcome)
                         for outcome in (False, True))
        elif isinstance(node, Call):
            name = node.operation.name
            calls.append(ScopeColumn("returns", site, name))
            calls.extend(ScopeColumn("nonzero", site, name, field_index=i)
                         for i, _ in enumerate(node.operation.output.fields or ()))
    return (*loops, *tests, *calls, ScopeColumn("peak"), ScopeColumn("work"), ScopeColumn("variety"))


def _root_counts(trace: Trace) -> Counter[_CountKey]:
    root, = trace.attempts
    counts: Counter[_CountKey] = Counter()
    for iteration in root.loop_iterations:
        counts["trips", iteration.site, None] += 1
    for event in root.events:
        if event.kind == "T" and type(event.result) is bool:
            counts["test", event.site, event.result] += 1
        elif event.kind == "request" and event.child is not None and event.child.succeeded:
            answer = event.child.answer
            assert answer is not None
            counts["returns", event.site, None] += 1
            for i, tag in enumerate(_field_tags(answer)):
                if tag == "nonzero":
                    counts["nonzero", event.site, i] += 1
    return counts


def _root_variety(trace: Trace) -> int:
    root, = trace.attempts
    actions = _action_keys(root)
    return len({id(key) for key in actions.values() if key.kind != "F"})


def _scope_rows(
    observed: Observations, schema: Candidate, columns: tuple[ScopeColumn, ...], params: EffortParams,
) -> Iterator[tuple[int | Fraction, ...]]:
    count_keys = tuple(column._count_key for column in columns[:-3])
    for traces in observed.replays[schema].values():
        maxima: Counter[_CountKey] = Counter()
        peak, work, variety = 0, None, 0
        for trace in traces:
            if not trace.attempts[0].succeeded:
                continue
            for key, count in _root_counts(trace).items():
                maxima[key] = max(maxima[key], count)
            accounting = Accounting.from_trace(trace, params)
            peak = max(peak, accounting.peak())
            price = accounting.work()
            work = price if work is None else min(work, price)
            variety = max(variety, _root_variety(trace))
        if work is None:
            raise SpecificationError(f"Missing successful isolated replay for {schema.name}")
        yield (*(maxima[key] for key in count_keys), peak, work, variety)


@dataclass(frozen=True)
class ScopePredicate:
    """A stored threshold, or successful applicability for a full level."""

    schema: Candidate
    column: ScopeColumn | None
    cut: Fraction | None
    _space: CandidateSpace = field(repr=False, hash=False)
    _params: EffortParams = field(repr=False)
    declared_name: str | None = None
    _declared: Callable[[Candidate, Context], bool] | None = field(default=None, repr=False)

    @property
    def identity(self) -> tuple[ScopeColumn | str | None, Fraction | None]:
        return self.declared_name or self.column, self.cut

    @property
    def description(self) -> str:
        if self.declared_name is not None:
            return self.declared_name
        if self.column is None:
            return "at least one successful isolated replay (full applicability)"
        quantifier = "at least one" if self.column.kind == "work" else "every"
        return f"{quantifier} successful isolated replay: {self.column.description} <= {self.cut}"

    def matches(self, context: Context) -> bool:
        """Exhaust bounded isolated replays in the frozen observed space."""
        successes = (
            trace for trace in replay(self._space, self.schema, context) if trace.attempts[0].succeeded
        )
        column = self.column
        if column is None:
            # A later branch can still raise a specification error.
            return sum(1 for _ in successes) > 0 and (self._declared is None or self._declared(self.schema, context))
        assert self.cut is not None
        if column.kind in {"peak", "work"}:
            accounts = (Accounting.from_trace(trace, self._params) for trace in successes)
            values = (a.work() if column.kind == "work" else a.peak() for a in accounts)
        elif column.kind == "variety":
            values = map(_root_variety, successes)
        else:
            key = column._count_key
            values = (_root_counts(trace)[key] for trace in successes)
        aggregate = min if column.kind == "work" else max
        value = aggregate(values, default=None)
        return value is not None and value <= self.cut


def _grid_cuts(maximum: Fraction) -> Iterator[Fraction]:
    cut = 0
    while cut < maximum:
        yield Fraction(cut)
        cut = 2 * cut if cut else 1


def synthesize_scopes(
    observed: Observations, params: EffortParams = DEFAULT_PARAMS, *,
    ambient: ScopeDictionary | None = None,
    declared: Mapping[str, Callable[[Candidate, Context], bool]] | None = None,
) -> tuple[ScopeDictionary, Mapping[ScopedSkill, tuple[ScopePredicate, ...]]]:
    """Synthesize value-grid levels and retain every stored generating predicate."""
    levels, provenance, dormant = {}, {}, {}
    for schema in observed.candidates:
        contexts = observed.contexts(schema)
        columns = scope_columns(schema)
        whole = bytes([1]) * len(contexts)
        groups = {whole: [ScopePredicate(schema, None, None, observed.space, params)]}
        for column, values in zip(columns, zip(*_scope_rows(observed, schema, columns, params))):
            for cut in _grid_cuts(max(values)):
                extension = bytes(value <= cut for value in values)
                groups.setdefault(extension, []).append(ScopePredicate(schema, column, cut, observed.space, params))
        for name, predicate in (declared or {}).items():
            if not name:
                raise ValueError("Declared scope predicates need names")
            values = tuple(predicate(schema, context) for context in contexts)
            if any(type(value) is not bool for value in values):
                raise ValueError("Declared scope predicates must be Boolean")
            groups.setdefault(bytes(values), []).append(
                ScopePredicate(schema, None, None, observed.space, params, name, predicate)
            )
        dormant[schema] = tuple(groups.pop(bytes(len(contexts)), ()))
        skills = []
        for bits in sorted(groups, key=lambda bits: (bits.count(1), tuple(i for i, bit in enumerate(bits) if bit))):
            generators = tuple(groups[bits])
            extension = frozenset(z for z, bit in zip(contexts, bits) if bit)
            skill = ScopedSkill(schema, extension, f"{schema.name}: {generators[0].description}")
            provenance[skill] = generators
            skills.append(skill)
        levels[schema] = tuple(skills)
    dictionary = object.__new__(ScopeDictionary)
    dictionary._initialize(observed, levels, ambient=ambient, dormant=dormant, generators=provenance)
    return dictionary, dictionary.generators


def _request_rebinding(
    source: Mapping[str, Request], target: Mapping[str, Request],
) -> dict[Request, Request]:
    if source.keys() != target.keys() or any(len(set(rows.values())) != len(rows) for rows in (source, target)):
        raise ValueError("Rebinding requires matching, unique request tags")
    return {source[tag]: target[tag] for tag in source}


def rebind_budgets(budgets: Budgets, source: Mapping[str, Request], target: Mapping[str, Request]) -> Budgets:
    requests = _request_rebinding(source, target)
    bounds = budgets.target_bounds
    if isinstance(bounds, Mapping):
        if bounds.keys() != requests.keys():
            raise ValueError("Target bounds must cover the source requests")
        bounds = {requests[q]: bound for q, bound in bounds.items()}
    return Budgets(budgets.learn_budget, bounds)


def rebind_weights(
    weights: ObjectiveWeights, source: Mapping[str, Request], target: Mapping[str, Request],
) -> ObjectiveWeights:
    requests = _request_rebinding(source, target)
    alphas = weights.task_weights
    if alphas is not None:
        if alphas.keys() != requests.keys():
            raise ValueError("Task weights must cover the source requests")
        alphas = {requests[q]: alpha for q, alpha in alphas.items()}
    return ObjectiveWeights(weights.w_V, weights.w_R, weights.w_L, weights.w_D, alphas)


_FieldTag: TypeAlias = Kind["zero", "nonzero", "other"]
_DecisionSummary: TypeAlias = frozenset[tuple[Site, str, bool]]


@dataclass(frozen=True)
class _RequestObservation:
    site: Site
    contract: Contract
    schema: Candidate
    outcome: str
    decisions: _DecisionSummary
    fields: tuple[tuple[_FieldTag, bool], ...]


@dataclass(frozen=True)
class ActionKey:
    schema: Candidate
    tool: Tool
    site: Site
    kind: str
    declaration: Primitive | For | While = field(hash=False)
    observations: tuple[Decision | _RequestObservation, ...]
    payload: tuple[Value, ...] = field(hash=False)


@dataclass(frozen=True)
class HoldingKey:
    schema: Candidate
    tool: Tool
    declaration: int
    acquisition: Site
    updates: tuple[Site, ...]
    release: Site
    actions: tuple[ActionKey, ...]


TransferKey: TypeAlias = ActionKey | HoldingKey
ScopedState: TypeAlias = State[ScopedSkill]


def _field_tags(answer: Value) -> Iterator[_FieldTag]:
    for i, _ in enumerate(answer.format.fields or ()):
        value = answer.syntax[i]
        yield "other" if type(value) is not int else "nonzero" if value else "zero"


def _test_observation(frame: Frame, index: int) -> Decision:
    event = frame.events[index]
    assert event.kind == "T" and type(event.result) is bool
    assert event.site is not None and isinstance(event.declaration, Primitive)
    return Decision(event.site, "T", event.declaration, event.result)


def _child_decisions(frame: Frame) -> _DecisionSummary:
    decisions = set()
    for record in frame.records:
        for observation in record.observations:
            if isinstance(observation, int):
                if frame.events[observation].kind != "T":
                    continue
                observation = _test_observation(frame, observation)
            decisions.add((observation.site, observation.kind, observation.outcome))
    return frozenset(decisions)


def _local_observations(frame: Frame) -> Iterator[tuple[Decision | _RequestObservation, ...]]:
    # A nested or later loop invocation has its own setup index and its own history.
    last_iteration = {
        record.loop: i for i, record in enumerate(frame.records) if record.role == "iteration"
    }
    seen_nonzero: set[tuple[int, Site, int]] = set()
    for i, record in enumerate(frame.records):
        observations = []
        for observation in record.observations:
            if isinstance(observation, Decision):
                observations.append(observation)
                continue
            event = frame.events[observation]
            if event.kind == "T":
                observations.append(_test_observation(frame, observation))
                continue
            child = event.child
            assert child is not None and event.site is not None and isinstance(event.declaration, Contract)
            tags = []
            if child.answer is not None:
                for field_index, tag in enumerate(_field_tags(child.answer)):
                    internal = False
                    if record.role == "iteration":
                        assert record.loop is not None
                        location = record.loop, event.site, field_index
                        if tag == "nonzero":
                            seen_nonzero.add(location)
                        elif tag == "zero":
                            internal = location in seen_nonzero and i < last_iteration[record.loop]
                    tags.append((tag, internal))
            observations.append(_RequestObservation(
                event.site, event.declaration, child.candidate, child.outcome, _child_decisions(child), tuple(tags),
            ))
        yield tuple(observations)


def _action_keys(frame: Frame) -> dict[int, ActionKey]:
    records = tuple(_local_observations(frame))
    keys = {}
    interned: dict[ActionKey, ActionKey] = {}
    for index, event in enumerate(frame.events):
        if event.kind not in {"F", "P", "T", "I"}:
            continue
        declaration = frame.records[event.record].declaration if event.kind == "I" else event.declaration
        assert event.site is not None and isinstance(declaration, (Primitive, For, While))
        payload = ()
        if event.kind == "F":
            assert isinstance(declaration, Primitive)
            contract = declaration.contract
            payload = (contract.input.represent(event.operands), contract.output.represent(event.result))
        key = ActionKey(
            frame.candidate, frame.context.tool, event.site, event.kind, declaration, records[event.record], payload,
        )
        keys[index] = interned.setdefault(key, key)
    return keys


def _frame_keys(frame: Frame) -> tuple[dict[int, ActionKey], dict[int, HoldingKey]]:
    if not frame.succeeded:
        return {}, {}
    actions = _action_keys(frame)
    eligible = [
        u for u in frame.holdings
        if u.release is not None and frame.records[u.record].role == "iteration"
        and not (u.crosses_loop or u.crosses_call or u.crosses_paper)
    ]
    if not eligible:
        return actions, {}

    iteration_actions: dict[int, list[ActionKey]] = defaultdict(list)
    for index, key in actions.items():
        iteration_actions[frame.events[index].record].append(key)
    storage = dict.fromkeys(
        node.storage for node in _nodes(frame.candidate.production.body)
        if isinstance(node, Address) and not node.storage.workspace
    )
    declarations = {slot: index for index, slot in enumerate(storage)}
    holdings = {
        u.id: HoldingKey(
            frame.candidate, frame.context.tool, declarations[u.storage], u.acquisition, u.updates,
            u.release, tuple(iteration_actions[u.record]),
        )
        for u in eligible if u.release is not None and iteration_actions.get(u.record)
    }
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
    ) -> tuple[Fraction, Fraction]:
        residual = self.params.procedural_residual
        total = self.overhead
        fresh, practiced = set(), set()
        for i, (frame, direct, holdings) in enumerate(zip(self.frames, self.direct, self.holdings)):
            eligible = focal if i == 0 and focal is not None else credit.get(frame.candidate, _NO_CREDIT)
            if eligible.covers(frame):
                continue
            keys = eligible.keys if frame.succeeded else frozenset()
            total += sum(price * residual if key in keys else price for price, key in direct)
            for holding, key in holdings:
                (practiced if key in keys else fresh).add(holding)
        # Compare loads in common integer units and convert the maximum exactly once.
        unit = residual.denominator
        peak = Fraction(max(
            unit * (shared + len(live & fresh)) + residual.numerator * len(live & practiced)
            for shared, live in self.loads
        ), unit)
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
                z: frozenset.intersection(*(
                    root_transfer_keys(trace) for trace in traces if trace.attempts[0].succeeded
                ))
                for z, traces in contexts.items()
            }
            for h, contexts in dictionary.observed.replays.items()
        }
        self.entry_keys = MappingProxyType({h: MappingProxyType(rows) for h, rows in by_entry.items()})
        by_id = {h: {id(z): keys for z, keys in rows.items()} for h, rows in by_entry.items()}
        self.transfer_keys: Mapping[ScopedSkill, frozenset[TransferKey]] = MappingProxyType({
            skill: frozenset().union(*(by_id[skill.schema][i] for i in dictionary._scope_ids[skill]))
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

    def work(self, trace: Trace, mastered: Iterable[ScopedSkill] = ()) -> tuple[Fraction, Fraction]:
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

    @cached_property
    def _references(self) -> Mapping[ScopedSkill, Fraction]:
        entries = automatic_entry_loads(self.dictionary.observed, self.params)
        by_id = {h: {id(z): price for z, price in rows.items()} for h, rows in entries.items()}
        return MappingProxyType({
            skill: max(by_id[skill.schema][i] for i in self.dictionary._scope_ids[skill])
            for skill in self.dictionary.skills
        })

    def reference_load(self, skill: ScopedSkill) -> Fraction:
        return self._references[skill]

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
    """Design diagnostics for scoped labels."""


def _culmination(dictionary: ScopeDictionary) -> tuple[Edge[ScopedSkill], ...]:
    return tuple((s, dictionary.full[s.schema]) for s in dictionary.skills if s != dictionary.full[s.schema])


def _culmination_ids(dictionary: ScopeDictionary) -> tuple[tuple[int, int], ...]:
    return tuple((dictionary.index[stage], dictionary.index[full]) for stage, full in _culmination(dictionary))


def validate_scoped_dag(
    effort: ScopedEffort, dag: ScopedDAG, budgets: Budgets,
) -> ScopedValidationReport:
    dictionary = effort.dictionary
    if dag.dictionary is not dictionary:
        raise ValueError("Graph belongs to a different scope dictionary")
    return _validate_order(
        dictionary.skills, dag, budgets, budgets.bounds_for(dictionary.observed),
        effort.learn, effort.solve, lambda skill: skill.rho, ScopedValidationReport,
        reference=effort.reference_load, params=effort.params, culmination=_culmination(dictionary),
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
    scope = dictionary._scope_ids[skill]
    dependencies = dictionary._entry_dependencies[skill.schema]
    descendants = frozenset().union(*(dependencies[i] for i in scope))
    return frozenset(x for x in dictionary.by_schema[skill.schema] if dictionary._scope_ids[x] < scope) | {
        x for h in descendants for x in dictionary.by_schema[h]
    }


class _ScopedCosts:
    def __init__(self, effort: ScopedEffort) -> None:
        self.effort = effort
        dictionary = effort.dictionary
        self.candidates = dictionary.skills
        self.requests = dictionary.observed.space.specification.requests
        self.supports = _task_supports(dictionary)
        self.order_support = tuple(self._helpers(skill) for skill in self.candidates)
        self.learn_cache: dict[tuple[int, Mask], Fraction] = {}
        self.task_cache: dict[tuple[int, Mask], tuple[Cost, Cost]] = {}

    def _helpers(self, skill: ScopedSkill) -> Mask:
        dictionary = self.effort.dictionary
        helpers = _learning_background(dictionary, skill)
        assert all(x.rho < skill.rho for x in helpers)
        return _mask(dictionary.index[x] for x in helpers)

    def learning(self, skill: int, preparation: Mask) -> Fraction:
        active = preparation & self.order_support[skill]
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

    def charge(self, skill: int, load: Fraction) -> Fraction:
        return learning_charge(load, self.effort.reference_load(self.candidates[skill]), self.effort.params)


ScopedOptimalResult: TypeAlias = OptimalResult[ScopedDAG, ScopedValidationReport]


def construct_optimal_scoped_dag(
    effort: ScopedEffort, budgets: Budgets, weights: ObjectiveWeights,
) -> ScopedOptimalResult:
    """Search supported scoped orders with full culmination."""
    dictionary = effort.dictionary
    observed = dictionary.observed
    alphas = weights.weights_for(observed)

    def validate(key: CanonicalKey) -> ScopedOptimalResult:
        objective, n, r, Phi, D, e, ids, edges = key
        skills = dictionary.skills
        dag = ScopedDAG(dictionary, (skills[i] for i in ids), ((skills[x], skills[s]) for x, s in edges))
        report = validate_scoped_dag(effort, dag, budgets)
        if (
            not report.admissible or dag.edges != report.covers
            or (len(dag.vertices), len(report.covers), len(dag.transitive_closure)) != (n, e, r)
            or report.Phi != Phi or objective != _objective(weights, n, r, Phi, D)
            or sum((alphas[q] * solution.mean for q, solution in report.task_solutions.items()), Fraction()) != D
        ):
            raise RuntimeError("Constructed optimum disagrees with scoped admissibility")
        return OptimalResult(
            True, dag, report, objective, n, e, r, report.total_learn_effort, D,
            description_bits(len(skills), n, e), key,
        )

    return _search(
        _ScopedCosts(effort), budgets.learn_budget, weights, budgets.bounds_for(observed), alphas, validate,
        _culmination_ids(dictionary),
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

    costs = _ScopedCosts(effort)
    return _verify_certificate(
        certificate, len(dictionary.skills), costs.supports, budgets.learn_budget, step, passing,
        costs.order_support, _culmination_ids(dictionary), charge=costs.charge,
    )
