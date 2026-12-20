"""Finite structural populations, witness sufficiency, and replayable refinement."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cached_property
from hashlib import sha256
from math import inf
from types import MappingProxyType
from typing import Callable, Iterable, Mapping

from .candidates import Candidate, enumerate_candidates
from .dag import Budgets, _validate_order
from .effort import Accounting, DEFAULT_PARAMS, Cost, EffortParams, automatic_entry_loads
from .optimize import CanonicalKey, ObjectiveWeights, _indices, _mask, _subsets
from .progressive import (
    ScopeDictionary, ScopedDAG, ScopedSkill, ScopedValidationReport, TransferKey,
    _culmination, rebind_budgets, rebind_weights, scope_columns, synthesize_scopes,
)
from .spec import Request, Specification, SpecificationError, Value
from .trace import Context, Observations, Trace, derive, observe
from .unified import (
    ScopedPreparationModel, ScopedPreparationRecord, UnifiedEffort, UnifiedInfeasibilityCertificate,
    construct_optimal_unified_dag, verify_unified_infeasibility_certificate,
)

InputRef = tuple[str, int]
Predicate = tuple[object, Fraction | None]


@dataclass(frozen=True, init=False, eq=False)
class StructuralDomain:
    """A declared finite population in request and generator order.

    Pools contain represented values. Equal represented values contribute mass once.
    Compile common-answer fibre obligations into the request checks before declaring
    the population. Version fields identify the fixed external declarations.
    """

    specification: Specification
    requests: Mapping[str, Request]
    pools: Mapping[str, tuple[Value, ...]]
    strata: Mapping[InputRef, object]
    masses: Mapping[InputRef, Fraction]
    inputs: tuple[InputRef, ...]
    version: str
    generator: str
    bounds: object
    scope_predicates: Mapping[str, Callable[[Candidate, Context], bool]]
    required_witnesses: tuple[InputRef, ...]

    def __init__(
        self, specification: Specification, pools: Mapping[str, Iterable[Value]], *,
        version: str, generator: str, bounds: object,
        tags: Iterable[str] | None = None,
        classifiers: Mapping[str, Callable[[Value], object]] | None = None,
        stratum_masses: Mapping[str, Mapping[object, Fraction]] | None = None,
        within_stratum: Mapping[str, Callable[[Value], Fraction]] | None = None,
        scope_predicates: Mapping[str, Callable[[Candidate, Context], bool]] | None = None,
        required_witnesses: Iterable[InputRef] = (),
    ) -> None:
        requests = specification.requests
        labels = tuple(q.name for q in requests) if tags is None else tuple(tags)
        if (len(labels) != len(requests) or len(set(labels)) != len(labels)
                or set(labels) != pools.keys() or len(set(requests)) != len(requests)
                or any(not isinstance(tag, str) or not tag for tag in labels)):
            raise SpecificationError("Supply one distinct pool tag per request")
        if not version or not generator or bounds is None:
            raise SpecificationError("Declare the theory version, generator, and finite input bounds")
        classifiers = classifiers or {}
        stratum_masses = stratum_masses or {}
        within_stratum = within_stratum or {}
        if (classifiers.keys() | stratum_masses.keys() | within_stratum.keys()) - pools.keys():
            raise SpecificationError("Structural laws must use declared request tags")

        population, strata, masses = {}, {}, {}
        for tag, request in zip(labels, requests):
            distinct = []
            for value in pools[tag]:
                if not isinstance(value, Value) or not request.operation.accepts(value):
                    raise SpecificationError(f"Invalid population input for {tag}: {value!r}")
                value.decode()
                if value not in distinct:
                    distinct.append(value)
            if not distinct:
                raise SpecificationError(f"Empty population for {tag}")
            population[tag] = tuple(distinct)
            groups = defaultdict(list)
            for i, value in enumerate(distinct):
                stratum = classifiers[tag](value) if tag in classifiers else None
                groups[stratum].append(i)
                strata[tag, i] = stratum
            nu = stratum_masses.get(tag, dict.fromkeys(groups, Fraction(1, len(groups))))
            if nu.keys() != groups.keys():
                raise SpecificationError(f"Stratum masses must cover exactly the attained strata for {tag}")
            _probability(nu.values())
            for stratum, positions in groups.items():
                law = within_stratum.get(tag)
                conditional = (
                    tuple(law(distinct[i]) for i in positions) if law is not None
                    else (Fraction(1, len(positions)),) * len(positions)
                )
                _probability(conditional)
                for i, mass in zip(positions, conditional):
                    masses[tag, i] = Fraction(nu[stratum]) * Fraction(mass)
        for name, value in (
            ("specification", specification), ("version", version), ("generator", generator), ("bounds", bounds),
            ("requests", MappingProxyType(dict(zip(labels, requests)))), ("pools", MappingProxyType(population)),
            ("strata", MappingProxyType(strata)), ("masses", MappingProxyType(masses)), ("inputs", tuple(strata)),
            ("scope_predicates", MappingProxyType(dict(scope_predicates or {}))),
        ):
            object.__setattr__(self, name, value)
        object.__setattr__(self, "required_witnesses", self.ordered(required_witnesses))

    def value(self, point: InputRef) -> Value:
        tag, i = point
        return self.pools[tag][i]

    def locate(self, tag: str, value: Value) -> InputRef:
        return tag, self.pools[tag].index(value)

    def ordered(self, witnesses: Iterable[InputRef]) -> tuple[InputRef, ...]:
        chosen = set(witnesses)
        if chosen - self.strata.keys():
            raise ValueError("Witness is outside the declared population")
        return tuple(point for point in self.inputs if point in chosen)

    def transport(self, cells: Mapping[InputRef, InputRef]) -> dict[InputRef, Fraction]:
        if cells.keys() != self.strata.keys():
            raise ValueError("Mass transport requires a representative for every input")
        weights = defaultdict(Fraction)
        for point in self.inputs:
            rep = cells[point]
            if ((point[0], self.strata[point]) != (rep[0], self.strata[rep]) or cells[rep] != rep):
                raise ValueError("Each cell must have a retained representative in its own stratum")
            weights[rep] += self.masses[point]
        return {point: weights[point] for point in self.inputs if point in weights}

    def provisional_masses(self, witnesses: tuple[InputRef, ...]) -> dict[InputRef, Fraction]:
        groups = defaultdict(list)
        masses = {point: self.masses[point] for point in witnesses}
        for point in witnesses:
            groups[point[0], self.strata[point]].append(point)
        for point in self.inputs:
            representatives = groups[point[0], self.strata[point]]
            if point not in masses and representatives:
                masses[representatives[0]] += self.masses[point]
        totals = defaultdict(Fraction)
        for (tag, _), mass in masses.items():
            totals[tag] += mass
        return {point: mass / totals[point[0]] for point, mass in masses.items()}

    def request_profiles(
        self, witnesses: Iterable[InputRef], weights: Mapping[InputRef, Fraction] | None = None,
    ) -> dict[str, Request]:
        chosen = self.ordered(witnesses)
        if weights is None:
            weights = self.provisional_masses(chosen)
        if weights.keys() != set(chosen):
            raise ValueError("Witness masses must cover exactly the retained inputs")
        rows = defaultdict(list)
        for point in chosen:
            rows[point[0]].append(point)
        requests = {}
        for tag, request in self.requests.items():
            if not rows[tag]:
                raise SpecificationError(f"Seed must represent request {tag}")
            masses = tuple(weights[point] for point in rows[tag])
            requests[tag] = replace(request, profile=tuple(map(self.value, rows[tag])), masses=masses)
        return requests

    @cached_property
    def inputs_order(self):
        return {point: i for i, point in enumerate(self.inputs)}

    @property
    def digest(self) -> str:
        syntaxes = [[value.syntax for value in pool] for pool in self.pools.values()]
        return sha256(repr(syntaxes).encode("utf-8")).hexdigest()


def _probability(values: Iterable[Fraction]) -> None:
    values = tuple(values)
    if any(type(v) not in (int, Fraction) or v <= 0 for v in values) or sum(values) != 1:
        raise SpecificationError("A structural law must have positive rational probabilities summing to one")


@dataclass(frozen=True)
class InputSource:
    point: InputRef
    route: int | None = None
    frame: int | None = None


@dataclass(frozen=True)
class ScopeComparison:
    ambient_id: int
    local_id: int
    cardinality: int
    first_difference: int | None
    predicates: tuple[Predicate, ...]


@dataclass(frozen=True)
class RefinementWitness:
    point: InputRef
    reasons: tuple[str, ...]
    sources: tuple[InputSource, ...]


@dataclass(frozen=True)
class CandidateAudit:
    """Transport diagnostics and exact before/after prices for a labeled order."""

    labels: tuple[tuple[int, tuple[int, ...]], ...]
    splits: tuple[int, ...]
    undefined: tuple[int, ...]
    steps: tuple[tuple[int, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction, InputSource], ...]
    marginals: tuple[tuple[int, int, Fraction, Fraction], ...]
    tasks: tuple[tuple[str, Cost, Cost, Cost, Cost], ...]
    step_failures: tuple[int, ...]
    input_failures: tuple[tuple[InputRef, Cost, Fraction], ...]
    unsupported: tuple[tuple[int, int], ...]
    missing_culmination: tuple[tuple[int, int], ...]
    closure_valid: bool


@dataclass(frozen=True)
class CoverageEvidence:
    """Evidence for the ordered structural checks and the selected pricing proof."""

    schemas: tuple[str, ...]
    scopes: tuple[ScopeComparison, ...]
    differences: Mapping[tuple[str, int, int], InputSource]
    key_witnesses: Mapping[tuple[int, TransferKey], InputSource]
    cells: Mapping[InputRef, InputRef] | None
    weights: Mapping[InputRef, Fraction]
    pricing: str
    rows: tuple[object, ...] = ()


@dataclass(frozen=True)
class DomainRound:
    witnesses: tuple[InputRef, ...]
    new_contexts: tuple[tuple[int, InputSource], ...]
    new_keys: Mapping[tuple[int, TransferKey], InputSource]
    audit: CandidateAudit | None
    solver_status: str
    key: CanonicalKey | None
    batch: tuple[RefinementWitness, ...]


@dataclass(frozen=True)
class DomainCoverageCertificate:
    manifest: tuple[object, ...]
    pool_digest: str
    seed: tuple[InputRef, ...]
    optimize_trials: bool
    rounds: tuple[DomainRound, ...]
    witnesses: tuple[InputRef, ...]
    witness_digest: str
    evidence: CoverageEvidence
    solver_status: str
    final_audit: CandidateAudit | None
    key: CanonicalKey | None = None
    infeasibility: UnifiedInfeasibilityCertificate | TerminalLowerBound | None = None


@dataclass(frozen=True)
class TerminalLowerBound:
    point: InputRef
    routes: tuple[tuple[str, Fraction], ...]
    bound: Fraction

    @property
    def minimum(self) -> Cost:
        return min((cost for _, cost in self.routes), default=inf)


def automatic_terminal_bound(
    domain: StructuralDomain, budgets: Budgets, point: InputRef, params: EffortParams = DEFAULT_PARAMS,
) -> TerminalLowerBound:
    """Prove a fan-free lower bound by granting automaticity over the whole grammar."""
    if point not in domain.strata:
        raise ValueError("Terminal witness is outside the declared population")
    request = domain.requests[point[0]]
    bound = budgets.target_bounds
    if isinstance(bound, Mapping):
        if bound.keys() != set(domain.requests.values()):
            raise ValueError("Terminal bounds must match the declared requests")
        bound = bound[request]
    grammar = enumerate_candidates(domain.specification)
    full = frozenset(grammar.candidates)
    routes = tuple(
        (trace.attempts[-1].candidate.name, Accounting.from_trace(trace, params).work(full))
        for trace in derive(grammar, request, domain.value(point)) if trace.answer is not None
    )
    return TerminalLowerBound(point, routes, bound)


@dataclass(frozen=True)
class DomainCoverageResult:
    effort: UnifiedEffort
    population_effort: UnifiedEffort
    budgets: Budgets
    weights: ObjectiveWeights
    certificate: DomainCoverageCertificate
    dag: ScopedDAG | None


class _Observation:
    def __init__(
        self, domain: StructuralDomain, points: tuple[InputRef, ...], params: EffortParams,
        masses: Mapping[InputRef, Fraction] | None = None, cache: _Observation | None = None,
    ) -> None:
        self.points = points
        self.positions = {point: i for i, point in enumerate(points)}
        self.requests = domain.request_profiles(points, masses)
        specification = replace(domain.specification, requests=tuple(self.requests.values()))
        self.observed = self._reuse(specification, cache) if cache is not None else None
        if self.observed is None:
            self.observed = observe(specification)
        self.declared = tuple(domain.scope_predicates)
        self.dictionary, self.provenance = synthesize_scopes(self.observed, params, declared=domain.scope_predicates)
        self.params = params
        self.runs = dict(zip(points, (
            group for q in self.requests.values() for group in self.observed.target_runs[q]
        )))
        self.origins = defaultdict(dict)
        for point, routes in self.runs.items():
            for i, trace in enumerate(routes):
                for j, frame in enumerate(trace.frames()):
                    if frame.succeeded:
                        self.origins[frame.candidate, frame.context].setdefault(point, InputSource(point, i, j))
        for contexts in self.observed.replays.values():
            for traces in contexts.values():
                for trace in traces:
                    for frame in trace.frames():
                        if frame.succeeded and (frame.candidate, frame.context) not in self.origins:
                            raise SpecificationError("Isolated replay reaches a successful unobserved context")

    def _reuse(self, specification: Specification, pool: _Observation) -> Observations | None:
        """Reuse checked routes only when they witness the entire discovered grammar."""
        entries = defaultdict(dict)
        by_request = defaultdict(list)
        for point in self.points:
            routes = pool.runs[point]
            by_request[self.requests[point[0]]].append(routes)
            for trace in routes:
                for frame in trace.frames():
                    if frame.succeeded:
                        entries[frame.candidate].setdefault(frame.context, None)
        if entries.keys() != set(pool.observed.candidates):
            return None
        # Every restricted route is also an unrestricted route. The successes
        # above prove discovery equality, so restriction and replay commute.
        return Observations(
            replace(pool.observed.space, specification=specification),
            MappingProxyType({q: tuple(rows) for q, rows in by_request.items()}),
            MappingProxyType({
                h: MappingProxyType({z: pool.observed.replays[h][z] for z in entries[h]})
                for h in pool.observed.candidates
            }),
        )

    def reweight(self, domain: StructuralDomain, masses: Mapping[InputRef, Fraction]) -> None:
        requests = domain.request_profiles(self.points, masses)
        target_runs = MappingProxyType({
            requests[tag]: self.observed.target_runs[old] for tag, old in self.requests.items()
        })
        specification = replace(domain.specification, requests=tuple(requests.values()))
        self.observed = replace(self.observed, target_runs=target_runs,
                                space=replace(self.observed.space, specification=specification))
        self.requests = requests

    def effort(
        self, ambient: _Observation | None = None, records: tuple[ScopedPreparationRecord, ...] = (),
        scopes: tuple[ScopeComparison, ...] | None = None,
    ) -> UnifiedEffort:
        dictionary = self.dictionary
        if ambient is not None:
            dictionary = object.__new__(ScopeDictionary)
            if scopes is None:
                raise ValueError("Ambient pricing requires checked scope correspondence")
            levels = defaultdict(list)
            for comparison in scopes:
                skill = self.dictionary.skills[comparison.local_id]
                levels[skill.schema].append(skill)
            dictionary._initialize(self.observed, {h: tuple(rows) for h, rows in levels.items()},
                                   dormant=self.dictionary.dormant, generators=self.dictionary.generators)
        return UnifiedEffort(dictionary, ScopedPreparationModel(dictionary, records), self.params)

    @cached_property
    def raw_predicates(self):
        return {h: self._predicates(h) for h in self.observed.candidates}

    def _predicates(self, schema: Candidate):
        """Stored generators, including dormant cuts, in generating order."""
        by_predicate = {
            p.identity: skill.contexts for skill in self.dictionary.by_schema[schema]
            for p in self.provenance[skill]
        }
        by_predicate.update({
            p.identity: frozenset() for p in self.dictionary.dormant[schema]
        })
        order = {column: i for i, column in enumerate((None, *scope_columns(schema), *self.declared))}
        return dict(sorted(by_predicate.items(), key=lambda item: (order[item[0][0]], item[0][1])))


def _restrict_records(
    records: tuple[ScopedPreparationRecord, ...], local: _Observation,
) -> tuple[ScopedPreparationRecord, ...] | None:
    labels = {
        s: {(level.contexts): level for level in local.dictionary.by_schema.get(s.schema, ())}.get(
            s.contexts & frozenset(local.observed.replays.get(s.schema, ()))
        )
        for record in records for s in (record.target, *record.background)
    }
    if None in labels.values() or len(set(labels.values())) != len(labels):
        return None
    return tuple(ScopedPreparationRecord(
        labels[r.target], (labels[s] for s in r.background), r.alignments, r.credit,
    ) for r in records)


def _circuit(effort: UnifiedEffort, trace: Trace):
    stats = effort._scoped._trace(trace)
    dictionary = effort.dictionary
    return (
        trace.answer is not None, tuple(len(frames) for frames in trace.attempt_lists()),
        stats.overhead, tuple(stats.direct), tuple(stats.holdings), stats.loads,
        tuple(
            (frame.candidate, frame.outcome, tuple(
                frame.context in skill.contexts for skill in dictionary.by_schema[frame.candidate]
            ) if frame.succeeded else ())
            for frame in stats.frames
        ),
    )


def _classes(
    domain: StructuralDomain, pool: _Observation, effort: UnifiedEffort,
) -> tuple[tuple[InputRef, ...], ...]:
    groups = defaultdict(list)
    for point, routes in pool.runs.items():
        # Literal singleton cells preserve every nested or sequential context.
        if any(len(trace.attempts) != 1 or trace.attempts[0].attempts for trace in routes):
            groups[point].append(point)
            continue
        target = tuple(_circuit(effort, trace) for trace in routes)
        isolated = tuple(dict.fromkeys(
            (frame.candidate, tuple(
                _circuit(effort, replay) for replay in pool.observed.replays[frame.candidate][frame.context]
            ))
            for trace in routes for frame in trace.attempts if frame.succeeded
        ))
        groups[point[0], domain.strata[point], target, isolated].append(point)
    return tuple(tuple(group) for group in groups.values())


def _cell_map(classes, chosen):
    return {
        point: point if point in chosen else representative
        for group in classes
        if (representative := next((point for point in group if point in chosen), None)) is not None
        for point in group
    }


def _entry_origins(model, schema, entries):
    return {
        point: source for entry in entries
        for point, source in model.origins[schema, entry].items()
    }


def _first(origins):
    return next(iter(origins.values()))


@dataclass(frozen=True)
class _Obligation:
    reason: str
    sources: Mapping[InputRef, InputSource]


def _structure(pool, local):
    """Check nonempty ordered predicate differences, quotient, and ambient IDs."""
    evidence, obligations, comparisons = {}, [], []
    for h in pool.observed.candidates:
        if h not in local.observed.replays:
            obligations.append(_Obligation(f"schema {h.name}", _entry_origins(pool, h, pool.observed.contexts(h))))
    if obligations:
        return (), evidence, obligations

    for h_id, h in enumerate(pool.observed.candidates):
        entries = pool.observed.contexts(h)
        local_entries = local.observed.contexts(h)
        positions = {z: i for i, z in enumerate(entries)}
        ambient_ids = {id(z): i for i, z in enumerate(entries)}
        local_ids = {
            id(z): ambient_ids[id(z)] if id(z) in ambient_ids else positions[z]
            for z in local_entries
        }
        present = {local_ids[id(z)]: z for z in local_entries}
        local_mask = _mask(present)
        ambient_levels = pool.dictionary.by_schema[h]
        bits = tuple(_mask(ambient_ids[i] for i in pool.dictionary._scope_ids[s]) for s in ambient_levels)
        for i, left in enumerate((*bits, 0)):
            for j, right in enumerate((*bits, 0)):
                difference = left & ~right
                if not difference:
                    continue
                hit = difference & local_mask
                if hit:
                    entry = present[next(_indices(hit))]
                    evidence[h_id, i, j] = _first(local.origins[h, entry])
                else:
                    origins = _entry_origins(pool, h, (entries[k] for k in _indices(difference)))
                    obligations.append(_Obligation(f"predicate difference {h.name} {i}/{j}", origins))
        if obligations:
            continue
        local_raw = local.raw_predicates[h]
        for predicate, extension in pool.raw_predicates[h].items():
            local_extension = local_raw.get(predicate)
            local_bits = (local_mask if local_extension is None
                          else _mask(local_ids[id(z)] for z in local_extension))
            if local_bits != _mask(ambient_ids[id(z)] for z in extension) & local_mask:
                raise SpecificationError(f"Raw predicate changed on an old input for {h.name}")
        lookup = {
            _mask(local_ids[i] for i in local.dictionary._scope_ids[s]): s
            for s in local.dictionary.by_schema[h]
        }
        previous, previous_size = 0, 0
        for skill, extension in zip(ambient_levels, bits):
            restricted = lookup[extension & local_mask]
            size = len(skill.contexts)
            first = None
            if previous_size == size:
                first = next(_indices(previous ^ extension))
                if not previous & (1 << first):
                    raise SpecificationError("Invalid ambient ordering")
            comparisons.append(ScopeComparison(
                pool.dictionary.index[skill], local.dictionary.index[restricted], size, first,
                tuple(p.identity for p in pool.provenance[skill]),
            ))
            previous, previous_size = extension, size
    return (() if obligations else tuple(comparisons)), evidence, obligations



def _key_evidence(pool, local, ambient, trial, scopes):
    witnesses, missing, obligations = {}, {}, []
    entries = {}
    for h in pool.observed.candidates:
        provisional = local.observed.replays[h]
        entries[h] = {
            id(z): (pool.origins[h, z], local.origins[h, z] if z in provisional else None, keys)
            for z, keys in ambient._scoped.entry_keys[h].items()
        }
    positions = pool.positions
    for comparison in scopes:
        i, j = comparison.ambient_id, comparison.local_id
        target, retained = ambient.candidates[i], trial.candidates[j]
        all_keys = ambient._scoped.transfer_keys[target]
        retained_keys = trial._scoped.transfer_keys[retained]
        if not retained_keys <= all_keys:
            raise SpecificationError("Practice keys changed on old entries")
        found = {}
        schema_entries = entries[target.schema]
        for z in pool.observed.replays[target.schema]:
            if id(z) not in ambient.dictionary._scope_ids[target]:
                continue
            sources, local_sources, keys = schema_entries[id(z)]
            if local_sources is not None:
                for key in keys:
                    witnesses.setdefault((i, key), _first(local_sources))
            else:
                for key in keys - retained_keys:
                    found.setdefault(key, {}).update(sources)
        if retained_keys | found.keys() != all_keys:
            raise SpecificationError("A retained practice union disagrees with its entry intersections")
        for key, sources in found.items():
            source = min(sources.values(), key=lambda s: positions[s.point])
            missing[i, key] = source
            obligations.append(_Obligation(f"practice key in scope {i}", sources))
    return witnesses, missing, obligations



def _new_full_keys(pool, ambient, trial):
    """Locate new schema-wide keys before proper scope correspondence is known."""
    missing = {}
    for h, target in ambient.dictionary.full.items():
        previous = trial.dictionary.full.get(h)
        keys = ambient._scoped.transfer_keys[target] - trial._scoped.transfer_keys.get(previous, frozenset())
        if not keys:
            continue
        scope_id = ambient.dictionary.index[target]
        for z, intersection in ambient._scoped.entry_keys[h].items():
            for key in intersection & keys:
                missing.setdefault((scope_id, key), _first(pool.origins[h, z]))
    return missing


class _StratumMismatch(ValueError):
    pass


def _rows(domain, pool, local, ambient, trial, supplied_weights=None):
    """Exhaust the union of sound supports after structural and practice agreement."""
    automatic = automatic_entry_loads(pool.observed, ambient.params)
    chosen = set(local.points)
    obligations, rows = [], []
    for i, target in enumerate(ambient.candidates):
        h = target.schema
        retained = trial.candidates[i]
        row = {z: v for z, v in automatic[h].items() if z in target.contexts}
        reference = max(row.values())
        maxima = tuple(z for z, v in row.items() if v == reference)
        rows.append((i, "reference", reference, _first(pool.origins[h, maxima[0]])))
        if reference != trial.reference_load(retained):
            obligations.append(_Obligation(f"automatic extremum {i}", _entry_origins(pool, h, maxima)))
        for mask in _subsets(0, ambient.order_support[i] | trial.order_support[i]):
            costs = ambient.certification_costs(target, ambient.selected(mask))
            maximum = max(costs.values())
            extremizer = next(z for z, price in costs.items() if price == maximum)
            rows.append((i, mask, maximum, _first(pool.origins[h, extremizer])))
            if maximum != trial.learning(i, mask):
                origins = _entry_origins(pool, h, (z for z, cost in costs.items() if cost == maximum))
                obligations.append(_Obligation(f"learning extremum {i}/{mask}", origins))

    groups = defaultdict(list)
    for j, (tag, request) in enumerate(pool.requests.items()):
        points = tuple(point for point in pool.points if point[0] == tag)
        vectors = {point: [] for point in points}
        for mask in _subsets(0, ambient.supports[j] | trial.supports[j]):
            solution = ambient.solve(request, ambient.selected(mask))
            costs = dict(zip(points, (entry.cost for entry in solution.inputs)))
            retained_costs = [cost for point, cost in costs.items() if point in chosen]
            if solution.worst > max(retained_costs):
                obligations.append(_Obligation(f"terminal extremum {tag}/{mask}", {
                    point: InputSource(point) for point, cost in costs.items() if cost == solution.worst
                }))
            for point, cost in costs.items():
                vectors[point].append(cost)
            means = []
            for stratum in dict.fromkeys(domain.strata[point] for point in points):
                members = [point for point in points if domain.strata[point] == stratum]
                mass = sum(domain.masses[point] for point in members)
                mean = sum(domain.masses[point] * costs[point] for point in members)
                means.append((stratum, mass, mean))
                if supplied_weights is not None:
                    kept = [point for point in members if point in chosen]
                    if (sum(supplied_weights[point] for point in kept) != mass or
                            sum(supplied_weights[point] * costs[point] for point in kept) != mean):
                        raise _StratumMismatch(f"Incorrect stratum mass or weighted row for {tag}/{stratum!r}")
            extremizer = next(point for point, cost in costs.items() if cost == solution.worst)
            rows.append((tag, mask, solution.worst, extremizer, tuple(means)))
        for point, vector in vectors.items():
            groups[tag, domain.strata[point], tuple(vector)].append(point)
    return tuple(rows), tuple(tuple(g) for g in groups.values()), obligations


def _missing_cells(classes, chosen, reason):
    return [
        _Obligation(reason, {point: InputSource(point) for point in group})
        for group in classes if chosen.isdisjoint(group)
    ]


def _batch(domain, obligations):
    # The first realizers cover every obligation. Reverse deletion minimizes that union.
    selected = set(min(row.sources, key=domain.inputs_order.__getitem__) for row in obligations)
    hits = {point: [] for point in selected}
    counts = []
    for i, obligation in enumerate(obligations):
        realizers = selected & obligation.sources.keys()
        counts.append(len(realizers))
        for point in realizers:
            hits[point].append(i)
    for point in reversed(domain.ordered(selected)):
        if all(counts[i] > 1 for i in hits[point]):
            selected.remove(point)
            for i in hits[point]:
                counts[i] -= 1
    return tuple(
        RefinementWitness(point, tuple(dict.fromkeys(obligations[i].reason for i in hits[point])),
                          tuple(dict.fromkeys(obligations[i].sources[point] for i in hits[point])))
        for point in domain.ordered(selected)
    )


def _audit(candidate, local, trial, pool, ambient, budgets):
    if candidate is None:
        return None
    before = candidate.dictionary
    label_map, labels, splits, undefined = {}, [], [], []
    for s in sorted(candidate.vertices, key=before.index.__getitem__):
        i = before.index[s]
        if s not in local.provenance or s.schema not in pool.observed.replays:
            undefined.append(i)
            continue
        raw = pool.raw_predicates[s.schema]
        whole = pool.dictionary.full[s.schema].contexts
        generators = local.provenance[s]
        extensions = tuple(dict.fromkeys(raw.get(p.identity, whole) for p in generators))
        # Expand the local full block through the ambient maximum as well.
        present = frozenset(local.observed.replays[s.schema])
        extensions = tuple(dict.fromkeys((*extensions, *(ext for ext in raw.values() if ext & present == s.contexts))))
        indices = {s.contexts: pool.dictionary.index[s] for s in pool.dictionary.by_schema[s.schema]}
        labels.append((i, tuple(indices[ext] for ext in extensions if ext)))
        if len(extensions) > 1:
            splits.append(i)
        if not extensions[0]:
            undefined.append(i)
        else:
            label_map[s] = ambient.candidates[indices[extensions[0]]]
    if undefined or len(set(label_map.values())) != len(label_map):
        return CandidateAudit(tuple(labels), tuple(splits), tuple(undefined), (), (), (), (), (), (), (), False)
    edges = sorted(candidate.edges, key=lambda e: tuple(before.index[s] for s in e))
    graph = ScopedDAG(ambient.dictionary, label_map.values(), ((label_map[x], label_map[y]) for x, y in edges))
    bounds = budgets.bounds_for(ambient.observed)
    report = _validate_order(
        ambient.candidates, graph, budgets, bounds, ambient.learn, ambient.solve, lambda s: s.rho,
        ScopedValidationReport, reference=ambient.reference_load, params=ambient.params,
        culmination=_culmination(ambient.dictionary),
    )
    if report.cycle is not None:
        return CandidateAudit(tuple(labels), tuple(splits), (), (), (), (), (), (), (), (), False)
    steps = []
    for old, new in label_map.items():
        j = ambient.dictionary.index[new]
        prep = candidate.predecessors(old)
        current = report.step_costs[new]
        original = trial.learn(old, prep)
        costs = ambient.certification_costs(new, graph.predecessors(new))
        context = next(z for z, cost in costs.items() if cost == current)
        steps.append((j, trial.reference_load(old), ambient.reference_load(new), original, current,
                      trial.charge(trial.dictionary.index[old], original), ambient.charge(j, current),
                      _first(pool.origins[new.schema, context])))
    marginals = tuple(
        (ambient.dictionary.index[label_map[u]], ambient.dictionary.index[label_map[s]],
         trial.learn(s, candidate.predecessors(s) - {u}) - trial.learn(s, candidate.predecessors(s)),
         ambient.learn(label_map[s], graph.predecessors(label_map[s]) - {label_map[u]})
         - report.step_costs[label_map[s]])
        for u, s in edges
    )
    tasks, failures = [], []
    for tag, request in pool.requests.items():
        source = trial.solve(local.requests[tag], candidate.vertices)
        target = report.task_solutions[request]
        tasks.append((tag, source.worst, target.worst, source.mean, target.mean))
        failures.extend((point, entry.cost, bounds[request]) for point, entry in zip(
            (point for point in pool.points if point[0] == tag), target.inputs,
        ) if entry.cost > bounds[request])
    return CandidateAudit(
        tuple(labels), tuple(splits), (), tuple(steps), marginals, tuple(tasks),
        tuple(j for j, _, _, _, cost, *_ in steps if cost > budgets.learn_budget),
        tuple(failures), tuple((u, s) for u, s, _, marginal in marginals if marginal <= 0),
        tuple((ambient.dictionary.index[x], ambient.dictionary.index[y])
              for x, y in _culmination(ambient.dictionary)
              if x in graph.vertices and (x, y) not in graph.transitive_closure),
        graph.edges == report.covers,
    )


def _manifest(domain, params, budgets, weights, offers):
    return (
        domain.version, domain.generator, domain.bounds, tuple(
            (tag, q.name, q.operation.name, q.tool, q.limit, q.output.name) for tag, q in domain.requests.items()
        ), tuple((point, domain.value(point), domain.strata[point], domain.masses[point]) for point in domain.inputs),
        params, budgets, weights, offers, tuple(domain.scope_predicates.items()), domain.required_witnesses,
    )


def refine_domain(
    domain: StructuralDomain, budgets: Budgets, weights: ObjectiveWeights, *,
    seed: Iterable[InputRef] | None = None, params: EffortParams = DEFAULT_PARAMS,
    pricing: str = "circuits", candidate: ScopedDAG | None = None,
    offers: Callable[[ScopeDictionary], Iterable[ScopedPreparationRecord]] | None = None,
    optimize: bool = True, terminal_witness: InputRef | None = None,
) -> DomainCoverageResult:
    """Refine the finite declared pool and revalidate on the certified representation.

    With `pricing="rows"` exhaust the union of sound supports. Circuit proof
    uses conservative singleton cells for nested or sequential attempts.
    A supplied candidate is audited on the seed; subsequent trial solves are optional.
    """
    if pricing not in {"circuits", "rows"}:
        raise ValueError("Pricing proof must use circuits or rows")
    if seed is None:
        first = {}
        for point in domain.inputs:
            first.setdefault((point[0], domain.strata[point]), point)
        seed = (*first.values(), *domain.required_witnesses)
    initial = chosen = domain.ordered(seed)
    if not set(domain.required_witnesses) <= set(initial):
        raise SpecificationError("Seed is missing a declared alignment or view witness")
    pool = _Observation(domain, domain.inputs, params, domain.masses)
    records = tuple(offers(pool.dictionary)) if offers is not None else ()
    ambient = pool.effort(records=records)
    pool_budgets = rebind_budgets(budgets, domain.requests, pool.requests)
    classes = _classes(domain, pool, ambient) if pricing == "circuits" else ()
    rounds = []
    seed_masses = None
    if candidate is not None:
        original = candidate.dictionary.observed.space.specification.requests
        seed_profiles = domain.request_profiles(initial)
        if len(original) != len(seed_profiles) or any(
            old.profile != new.profile or old.operation is not new.operation or old.tool != new.tool
            or old.limit != new.limit or old.form is not new.form or old.relation is not new.relation
            or old.output is not new.output
            for old, new in zip(original, seed_profiles.values())
        ):
            raise SpecificationError("Candidate must belong to the declared seed requests")
        seed_masses = dict(zip(initial, (mass for q in original for mass in q.masses)))
    while True:
        local = _Observation(domain, chosen, params, seed_masses if not rounds else None, cache=pool)
        scopes, differences, obligations = _structure(pool, local)
        trial_records = _restrict_records(records, local)
        trial = local.effort(records=trial_records or ())
        trial_budgets = rebind_budgets(budgets, domain.requests, local.requests)
        trial_weights = rebind_weights(weights, domain.requests, local.requests)
        trial_candidate = candidate if not rounds else None
        trial_status, trial_key = ("SPECIFIED" if trial_candidate is not None else "NOT_RUN"), None
        if trial_records is None:
            trial_status = "UNDEFINED_OFFERS"
            trial_candidate = None
        elif trial_candidate is None and optimize and chosen != domain.inputs:
            trial_result = construct_optimal_unified_dag(trial, trial_budgets, trial_weights)
            trial_candidate, trial_key = trial_result.dag, trial_result.key
            trial_status = "OPTIMAL" if trial_result.feasible else "INFEASIBLE"
        audit = _audit(trial_candidate, local, trial, pool, ambient, pool_budgets)
        contexts = tuple(
            (i, _first(pool.origins[h, z]))
            for i, h in enumerate(pool.observed.candidates) for z in pool.observed.replays[h]
            if z not in local.observed.replays.get(h, ())
        )
        witnesses, missing, rows = {}, {}, ()
        if obligations:
            missing = _new_full_keys(pool, ambient, trial)
        else:
            if trial_records is None:
                raise SpecificationError("Fixed preparation records are ill-typed on corresponding labels")
            witnesses, missing, obligations = _key_evidence(pool, local, ambient, trial, scopes)
        if pricing == "circuits":
            # Certifying every missing circuit in one batch also resolves discovery,
            # incidence, and key witnesses. Those checks still run at the fixed point.
            obligations = _missing_cells(classes, set(chosen), "pricing circuit class") or obligations
        elif not obligations:
            ordered_trial = local.effort(pool, trial_records, scopes)
            rows, classes, obligations = _rows(domain, pool, local, ambient, ordered_trial)
            obligations.extend(_missing_cells(classes, set(chosen), "stratum open-vector cell"))
        batch = _batch(domain, obligations)
        rounds.append(DomainRound(chosen, contexts, MappingProxyType(missing), audit, trial_status, trial_key, batch))
        if not batch:
            break
        updated = domain.ordered((*chosen, *(w.point for w in batch)))
        if chosen == updated:
            raise SpecificationError("A coverage obligation has no outside witness")
        chosen = updated

    cells = _cell_map(classes, set(chosen))
    masses = domain.transport(cells)
    final = local
    final.reweight(domain, masses)
    final_records = _restrict_records(records, final)
    if final_records is None:
        raise SpecificationError("Invalid final preparation correspondence")
    effort = final.effort(pool, final_records, scopes)
    final_budgets = rebind_budgets(budgets, domain.requests, final.requests)
    final_weights = rebind_weights(weights, domain.requests, final.requests)
    final_audit = None
    initial_audit = rounds[0].audit
    if candidate is not None and initial_audit is not None:
        mapped = {i: effort.candidates[ids[0]] for i, ids in initial_audit.labels if ids}
        if not initial_audit.undefined and len(set(mapped.values())) == len(candidate.vertices):
            original = candidate.dictionary.index
            transported = ScopedDAG(effort.dictionary, mapped.values(), (
                (mapped[original[u]], mapped[original[s]]) for u, s in candidate.edges
            ))
            final_audit = _audit(transported, final, effort, pool, ambient, pool_budgets)
    if terminal_witness is not None:
        proof = automatic_terminal_bound(domain, budgets, terminal_witness, params)
        if proof.minimum <= proof.bound:
            raise ValueError("Supplied terminal witness does not refute feasibility")
        status, key, dag = "INFEASIBLE", None, None
    elif optimize:
        result = construct_optimal_unified_dag(effort, final_budgets, final_weights)
        if not result.feasible and not verify_unified_infeasibility_certificate(effort, final_budgets, result.certificate):
            raise RuntimeError("Final infeasibility proof failed replay")
        status, key, proof, dag = ("OPTIMAL" if result.feasible else "INFEASIBLE",
                                   result.key, result.certificate, result.dag)
    else:
        status, key, proof, dag = "NOT_RUN", None, None, None
    evidence = CoverageEvidence(
        tuple(h.name for h in pool.observed.candidates), scopes, MappingProxyType(differences),
        MappingProxyType(witnesses), MappingProxyType(cells), MappingProxyType(masses), pricing, rows,
    )
    certificate = DomainCoverageCertificate(
        _manifest(domain, params, budgets, weights, records), domain.digest, initial, optimize, tuple(rounds),
        chosen, sha256(repr([[domain.value(p).syntax for p in chosen if p[0] == tag]
                             for tag in domain.requests]).encode()).hexdigest(), evidence, status, final_audit, key, proof,
    )
    return DomainCoverageResult(effort, ambient, final_budgets, final_weights, certificate, dag)


def check_witness_sufficiency(
    domain: StructuralDomain, witnesses: Iterable[InputRef], *,
    masses: Mapping[InputRef, Fraction] | None = None, params: EffortParams = DEFAULT_PARAMS,
    pricing: str = "rows",
    offers: Callable[[ScopeDictionary], Iterable[ScopedPreparationRecord]] | None = None,
) -> CoverageEvidence | None:
    """Check a fixed witness set without selecting any additional inputs.

    Exact row checking also accepts user-supplied positive weights that satisfy
    the stratum identities without a cell map.
    """
    if pricing not in {"rows", "circuits"}:
        raise ValueError("Pricing proof must use circuits or rows")
    chosen = domain.ordered(witnesses)
    if not set(domain.required_witnesses) <= set(chosen):
        return None
    pool = _Observation(domain, domain.inputs, params, domain.masses)
    local = _Observation(domain, chosen, params, masses, cache=pool)
    scopes, differences, missing = _structure(pool, local)
    if missing:
        return None
    records = tuple(offers(pool.dictionary)) if offers is not None else ()
    local_records = _restrict_records(records, local)
    if local_records is None:
        return None
    ambient, trial = pool.effort(records=records), local.effort(records=local_records)
    key_witnesses, _, missing = _key_evidence(pool, local, ambient, trial, scopes)
    if missing:
        return None
    rows = ()
    if pricing == "circuits":
        classes = _classes(domain, pool, ambient)
    else:
        try:
            rows, classes, missing = _rows(domain, pool, local, ambient, local.effort(pool, local_records, scopes), masses)
        except _StratumMismatch:
            return None
        if missing:
            return None
    cells = _cell_map(classes, set(chosen))
    if len(cells) != len(domain.inputs):
        if masses is None or pricing == "circuits":
            return None
        cells = None
    if masses is None:
        masses = domain.transport(cells)
    elif pricing == "circuits":
        if any(sum(masses[p] for p in group if p in masses) != sum(domain.masses[p] for p in group)
               for group in classes):
            return None
        if masses != domain.transport(cells):
            cells = None
    elif cells is not None and masses != domain.transport(cells):
        cells = None
    return CoverageEvidence(
        tuple(h.name for h in pool.observed.candidates), scopes, MappingProxyType(differences),
        MappingProxyType(key_witnesses), None if cells is None else MappingProxyType(cells),
        MappingProxyType(dict(masses)), pricing, rows,
    )


def verify_domain_certificate(
    domain: StructuralDomain, budgets: Budgets, weights: ObjectiveWeights,
    certificate: DomainCoverageCertificate, *, params: EffortParams = DEFAULT_PARAMS,
    candidate: ScopedDAG | None = None,
    offers: Callable[[ScopeDictionary], Iterable[ScopedPreparationRecord]] | None = None,
) -> bool:
    """Regenerate observations and obligations from the declared inputs."""
    try:
        terminal = certificate.infeasibility if isinstance(certificate.infeasibility, TerminalLowerBound) else None
        replayed = refine_domain(
            domain, budgets, weights, seed=certificate.seed, params=params, pricing=certificate.evidence.pricing,
            candidate=candidate, offers=offers, optimize=certificate.optimize_trials,
            terminal_witness=None if terminal is None else terminal.point,
        )
        return replayed.certificate == certificate
    except (KeyError, ValueError, TypeError, IndexError, AttributeError):
        return False
