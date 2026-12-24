"""Joint schedule selection and exact orders over a checked Apex catalogue."""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cache, cached_property, lru_cache
from heapq import heappop, heappush
from itertools import chain, combinations, product
from math import ceil, lcm
from time import perf_counter
from types import MappingProxyType
from typing import TYPE_CHECKING, Callable, Hashable, Mapping

from .practice import _distinct_keys, _key_segments, _load_size

if TYPE_CHECKING:
    from .linkage import Atom, LinkedImage
    from .practice import FrozenPractice

Price = int | Fraction
Edge = tuple[int, int]
CAPACITIES = (16384, 256, 65535, 65535)
DEGREE = 8
CAP = 1024
PROPER_LIMIT = 18
L2_FAMILIARITY = Fraction(1, 10)


def _fraction(value: Price) -> Fraction:
    if type(value) not in (int, Fraction):
        raise ValueError("Apex prices must be integers or Fraction values")
    return Fraction(value)


@dataclass(frozen=True, slots=True)
class Parameters:
    H: Price = 145
    eta: Price = Fraction(1, 10)
    rho: Price = 0
    c: Price = 100
    gamma: Price = 1
    kappa: Price = 2
    assessment_weight: Price = 1500
    order_weight: Price = 1
    ell: int = 32768
    storage_limit: int | None = None
    load_law: str = "L0"

    def __post_init__(self):
        if self.load_law == "dyadic_log":
            object.__setattr__(self, "load_law", "L2")
        if self.load_law not in ("L0", "L2"):
            raise ValueError("Apex load law must be L0, L2 or dyadic_log")
        for field in ("H", "eta", "rho", "c", "gamma", "kappa",
                      "assessment_weight", "order_weight"):
            object.__setattr__(self, field, _fraction(getattr(self, field)))
        if (self.H < 0 or not 0 < self.eta <= 1 or not 0 <= self.rho <= 1
                or self.c <= 0 or self.gamma < 0
                or min(self.kappa, self.assessment_weight, self.order_weight) <= 0):
            raise ValueError("invalid Apex weights, hinge or lesson ceiling")
        for value in (self.ell,) if self.storage_limit is None else (self.ell, self.storage_limit):
            if type(value) is not int or value < 0:
                raise ValueError("linkage ceilings must be nonnegative integers")

    def price(self, load: Fraction, reference: int) -> Fraction:
        return self.rho * reference + load + self.gamma * max(0, load - self.c)

    @property
    def familiarity(self) -> Fraction:
        """The familiar share of the acquisition law."""
        return L2_FAMILIARITY if self.load_law == "L2" else self.eta


@dataclass(frozen=True, slots=True)
class Stratum:
    mass: Price
    conditionals: tuple[tuple[Hashable, Price], ...]


@dataclass(frozen=True, slots=True)
class Question:
    exposure: Price
    strata: tuple[Stratum, ...]


@dataclass(frozen=True, slots=True)
class Population:
    """Rational deployment laws on canonical raw keys from practice.raw_key."""

    questions: tuple[Question, ...]

    def weights(self) -> dict[Hashable, Fraction]:
        weights = defaultdict(Fraction)
        for question in self.questions:
            exposure = _fraction(question.exposure)
            if exposure <= 0 or sum(_fraction(s.mass) for s in question.strata) != 1:
                raise ValueError("each request has positive exposure and normalized stratum masses")
            seen = set()
            for stratum in question.strata:
                mass = _fraction(stratum.mass)
                if mass <= 0 or sum(_fraction(p) for _, p in stratum.conditionals) != 1:
                    raise ValueError("each stratum has positive mass and a normalized conditional law")
                for raw, conditional in stratum.conditionals:
                    conditional = _fraction(conditional)
                    if raw in seen or conditional <= 0:
                        raise ValueError("strata partition each question into positive-mass prompts")
                    seen.add(raw)
                    weights[raw] += exposure * mass * conditional
        return dict(weights)


@dataclass(frozen=True, slots=True)
class Schedule:
    """Verified complete alternative for a block, including its dispatch atoms.

    Records use stable sites across the permitted linked unions. Footprints, if
    supplied, are certified per-entry transitive footprints, including dispatch.
    """

    key: Hashable
    records: tuple[int, ...]
    atoms: frozenset[Atom]
    footprints: tuple[frozenset[Atom], ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "records", tuple(self.records))
        object.__setattr__(self, "atoms", frozenset(self.atoms))
        object.__setattr__(self, "footprints", tuple(map(frozenset, self.footprints)))


@dataclass(frozen=True, slots=True)
class Block:
    key: Hashable
    schedules: tuple[Schedule, ...]
    prompts: frozenset[Hashable] | None = None

    def __post_init__(self):
        object.__setattr__(self, "schedules", tuple(self.schedules))
        if self.prompts is not None:
            object.__setattr__(self, "prompts", frozenset(self.prompts))


@dataclass(frozen=True, slots=True)
class Catalogue:
    """Explicit checked alternatives with fixed linkage and stable record IDs.

    Cross-block layouts use immutable module names as binding slots. Alternatives
    with incompatible bindings cannot share a slot. A link checker can additionally
    reconstruct the linked image for the selected schedules.
    """

    practice: FrozenPractice
    blocks: tuple[Block, ...]
    parameters: Parameters = Parameters()
    population: Population | None = None
    link: Callable[[tuple[Schedule, ...]], LinkedImage] | None = None
    incompatible: tuple[tuple[Atom, Atom], ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "blocks", tuple(self.blocks))
        object.__setattr__(self, "incompatible", tuple(self.incompatible))
        _catalogue_data(self)


@dataclass(frozen=True, slots=True)
class Design:
    schedules: tuple[Hashable, ...]
    stages: frozenset[int]
    covers: frozenset[Edge]
    order: frozenset[Edge]
    bits: int
    references: Mapping[int, int]
    loads: Mapping[int, Fraction]
    objective: Fraction
    assessments: Mapping[int, frozenset[int]]
    deployment: Fraction
    practice: FrozenPractice
    active_records: frozenset[int]
    parameters: Parameters

    def novelty(self, stage: int, mastered) -> Fraction:
        """Decode an exact lesson load on a held subset of the selected stages."""
        held = frozenset(mastered)
        if stage not in self.stages or not held <= self.stages:
            raise ValueError("lesson scope and held stages must belong to the design")
        load = _raw_loads(self.practice, self.assessments, self.parameters)
        return load(stage, held)

    def lesson_price(self, stage: int, mastered) -> Fraction:
        return self.parameters.price(self.novelty(stage, mastered), self.references[stage])


@dataclass(frozen=True, slots=True)
class SolveResult:
    """Joint search and a proved bound conditional on the returned schedules."""

    status: str
    design: Design | None
    compile_seconds: float
    solve_seconds: float
    variables: int
    constraints: int
    lower_bound: Fraction | None = None
    conditional_lower_bound: Fraction | None = None

    @property
    def objective(self) -> Fraction | None:
        return None if self.design is None else self.design.objective


@dataclass(frozen=True, slots=True)
class OracleResult:
    objective: Fraction | None
    minimizers: frozenset[tuple[tuple[Hashable, ...], frozenset[int], frozenset[Edge]]]


def _bits(atoms):
    return sum(atom.bits for atom in atoms)


def _counts(atoms):
    return tuple(sum(atom.counts[i] for atom in atoms) for i in range(4))


def _catalogue_data(catalogue):
    from .linkage import CodeRef, module_atoms
    from .practice import raw_key

    if not catalogue.blocks:
        raise ValueError("a catalogue must contain a dispatch block")
    if len(catalogue.blocks) > 1 and catalogue.link is None:
        raise ValueError("multiple blocks require a checker for their common linked policy")
    keys = {i: raw_key(record.raw) for i, record in catalogue.practice.records.items()}
    prompts = set()
    records = set()
    atoms = set()
    seen_blocks = set()
    for block in catalogue.blocks:
        if block.key in seen_blocks:
            raise ValueError("dispatch block keys must be unique")
        seen_blocks.add(block.key)
        alternatives = set()
        support = block.prompts
        for schedule in block.schedules:
            if schedule.key in alternatives:
                raise ValueError("schedule keys must be distinct within a block")
            alternatives.add(schedule.key)
            if not set(schedule.records) <= keys.keys():
                raise ValueError("schedule uses an unknown trace record")
            rows = {keys[r] for r in schedule.records}
            if not rows or len(rows) != len(schedule.records) or (support is not None and rows != support):
                raise ValueError("each schedule must cover its whole block exactly once")
            support = rows
            records.update(schedule.records)
            atoms.update(schedule.atoms)
            code = [atom.payload for atom in schedule.atoms if atom.kind == "code"]
            if not code or module_atoms(code) != schedule.atoms:
                raise ValueError("schedule atoms must reconcile with immutable modules")
            for footprint in schedule.footprints:
                if not footprint <= schedule.atoms or sum(a.kind == "header" for a in footprint) != 1:
                    raise ValueError("each footprint uses charged schedule atoms")
        if support is not None:
            if prompts & support:
                raise ValueError("identical raw inputs must share a dispatch block and answer test")
            prompts.update(support)
    if records != keys.keys():
        raise ValueError("all retained trace records must belong to a schedule")
    if catalogue.population is None:
        weights = dict.fromkeys(prompts, Fraction(1))
    else:
        weights = catalogue.population.weights()
        unknown = any(not block.schedules and block.prompts is None for block in catalogue.blocks)
        if not prompts <= weights.keys() or not unknown and weights.keys() != prompts:
            raise ValueError("deployment population and dispatch blocks cover different prompts")
    deployment = {i: weights[key] * catalogue.practice.records[i].ticks for i, key in keys.items()}
    conflicts = set()
    modules = defaultdict(list)
    for atom in atoms:
        if atom.kind == "code":
            modules[atom.payload.name].append(atom)
    for group in modules.values():
        conflicts.update(frozenset(pair) for pair in combinations(group, 2))
    for left, right in catalogue.incompatible:
        if left == right or left not in atoms or right not in atoms:
            raise ValueError("incompatible bindings require two distinct known atoms")
        conflicts.add(frozenset((left, right)))
    dependencies = {}
    for group in modules.values():
        for atom in group:
            references = {arg for instruction in atom.payload.code for arg in instruction.args
                          if isinstance(arg, CodeRef)}
            dependencies[atom] = tuple(
                frozenset(target for target in modules.get(ref.module, ())
                          if 0 <= ref.pc < len(target.payload.code))
                for ref in references
            )
    return deployment, tuple(atoms), conflicts, dependencies


def _fits_schedule(schedule, parameters):
    return all(_bits(footprint) <= parameters.ell
               for footprint in schedule.footprints or (schedule.atoms,))


def _fits_union(atoms, conflicts, dependencies, parameters):
    return (all(amount <= cap for amount, cap in zip(_counts(atoms), CAPACITIES))
            and not any(group <= atoms for group in conflicts)
            and all(atoms & targets for atom in atoms for targets in dependencies.get(atom, ()))
            and (parameters.storage_limit is None or _bits(atoms) <= parameters.storage_limit))


def _members(practice, active):
    """Compute first nonempty representatives after choosing the schedules."""
    members = {}
    seen = defaultdict(set)
    required = set()
    full = {}
    for label, stage in practice.stages.items():
        if stage.full:
            extension = active.intersection(stage.members)
            full[stage.head] = label
            if extension:
                members[label] = extension
                seen[stage.head].add(extension)
                required.add(label)
    for label, stage in practice.stages.items():
        if not stage.full:
            extension = active.intersection(stage.members)
            if extension and extension not in seen[stage.head]:
                members[label] = extension
                seen[stage.head].add(extension)
    return members, required, full


def _raw_loads(practice, assessments, parameters):
    stages = practice.stages
    eta = parameters.familiarity
    logarithmic = parameters.load_law == "L2"
    saving = eta.denominator - eta.numerator

    @cache
    def sources(donors):
        records = frozenset().union(*(assessments[s] for s in donors))
        return tuple(sorted(records, key=lambda r: (practice.records[r].ticks, r)))

    @cache
    def steps(record):
        return frozenset(key for key in _distinct_keys(practice.records[record]) if key[0] == "step")

    @cache
    def known_steps(donors):
        return frozenset().union(*(steps(r) for r in sources(donors)))

    @cache
    def witnessed(donors, key):
        return any(key in practice.records[r].probe_ticks and key in practice.witnesses.get(r, ())
                   for r in sources(donors))

    @cache
    def bindings(donor):
        return {practice.records[r].binding for r in assessments[donor]}

    @cache
    def ordered(record):
        return sorted(practice.records[record].invocations, key=lambda c: (c.start, -c.stop))

    @lru_cache(maxsize=256)
    def cold_size(record):
        return _load_size(Counter(practice.records[record].keys), "L2")

    def load(stage, held):
        target = stages[stage]
        members = assessments[stage]
        subscope = frozenset(s for s in held if not stages[s].full
                             and stages[s].head == target.head and assessments[s] < members)
        invoked = defaultdict(list)
        for s in held:
            invoked[stages[s].head].append(s)
        maximum = 0
        for record in members:
            row = practice.records[record]
            if len(row.keys) != row.ticks:
                raise ValueError("the raw donor decoder must account for every charged tick")
            if not held:
                size = cold_size(record) if logarithmic else row.ticks
                maximum = max(maximum, size * eta.denominator)
                continue
            if any(record in assessments[s] for s in subscope):
                continue
            events = defaultdict(list)
            covered_through = 0
            for call in ordered(record):
                if not 0 <= call.start <= call.stop <= row.ticks:
                    raise ValueError("invocation interval is outside the raw key stream")
                if call.stop <= covered_through:
                    continue
                eligible = invoked[call.head]
                if any(stages[s].full or call.binding in bindings(s) for s in eligible):
                    events[call.start].append((None, 1))
                    events[call.stop].append((None, -1))
                    covered_through = call.stop
                elif eta < 1:
                    for s in eligible:
                        events[call.start].append((s, 1))
                        events[call.stop].append((s, -1))

            events[row.ticks]
            amount = last = 0
            current = Counter()
            uncovered, unfamiliar = Counter(), Counter()
            flat = tuple(row.keys) if logarithmic and len(events) > 1 else row.keys
            for end, changes in sorted(events.items()):
                if end > last and not current[None]:
                    donors = subscope.union(s for s in current if s is not None)
                    if logarithmic or saving and donors:
                        counts = Counter(flat if last == 0 and end == row.ticks else flat[last:end])
                        keys = known_steps(donors)
                        known = {key for key in counts if key in keys
                                 or key[0] == "probe" and witnessed(donors, key)}
                        if logarithmic:
                            uncovered.update(counts)
                            unfamiliar.update({key: n for key, n in counts.items() if key not in known})
                        else:
                            amount -= saving * sum(counts[key] for key in known)
                    amount += (end - last) * eta.denominator
                for s, delta in changes:
                    current[s] += delta
                    if current[s] == 0:
                        del current[s]
                last = end
            if logarithmic:
                amount = (eta.numerator * _load_size(uncovered, "L2")
                          + saving * _load_size(unfamiliar, "L2"))
            maximum = max(maximum, amount)
        return Fraction(maximum, eta.denominator)

    return load


def _ancestors(stages, covers):
    earlier = {s: set() for s in stages}
    for tail, head in covers:
        if tail not in stages or head not in stages:
            raise ValueError("a cover endpoint is outside the selected stages")
        earlier[head].add(tail)
    direct = {s: frozenset(tails) for s, tails in earlier.items()}
    for head in earlier:
        pending = list(earlier[head])
        while pending:
            other = pending.pop()
            for tail in direct[other] - earlier[head]:
                earlier[head].add(tail)
                pending.append(tail)
        if head in earlier[head]:
            raise ValueError("the claimed order contains a directed cycle")
    reduction = frozenset(
        (tail, head) for head in stages
        for tail in earlier[head] - set().union(*(earlier[j] for j in earlier[head]))
    )
    if reduction != covers:
        raise ValueError("the claimed covers are not the transitive reduction")
    return {s: frozenset(tails) for s, tails in earlier.items()}


def _check_link(catalogue, chosen, atoms, bits):
    if catalogue.link is None:
        return
    linked = catalogue.link(chosen)
    linked.verify_relocation()
    if any(footprint > catalogue.parameters.ell for footprint in linked.entry_footprints.values()):
        raise ValueError("a linked entry exceeds the local storage ceiling")
    if linked.atoms != atoms or linked.image.bits != bits:
        raise ValueError("the packed image disagrees with the charged physical atom union")


def _with_load_law(catalogue, load_law):
    if load_law is None or load_law == catalogue.parameters.load_law:
        return catalogue
    return replace(catalogue, parameters=replace(catalogue.parameters, load_law=load_law))


def certify(catalogue: Catalogue, schedules, stages, covers, *, faithful=False,
            load_law: str | None = None) -> Design:
    """Certify a proposed Hasse graph and price it from the unaggregated traces."""
    catalogue = _with_load_law(catalogue, load_law)
    keys = tuple(schedules)
    if len(keys) != len(catalogue.blocks):
        raise ValueError("choose exactly one schedule per dispatch block")
    chosen = []
    for block, key in zip(catalogue.blocks, keys):
        matches = [row for row in block.schedules if row.key == key]
        if len(matches) != 1:
            raise ValueError("chosen schedule does not belong to its dispatch block")
        chosen.extend(matches)

    deployment_weights, _, conflicts, dependencies = _catalogue_data(catalogue)
    atoms = frozenset().union(*(row.atoms for row in chosen))
    parameters = catalogue.parameters
    if (any(not _fits_schedule(row, parameters) for row in chosen)
            or not _fits_union(atoms, conflicts, dependencies, parameters)):
        raise ValueError("selected schedules violate storage limits or binding compatibility")
    bits = _bits(atoms)
    _check_link(catalogue, tuple(chosen), atoms, bits)

    active = frozenset(r for row in chosen for r in row.records)
    practice = catalogue.practice
    members, required, full = _members(practice, active)
    selected, covers = frozenset(stages), frozenset(covers)
    if not required <= selected <= members.keys():
        raise ValueError("selection omits a full head or includes a dormant or duplicate stage")
    earlier = _ancestors(selected, covers)
    for s in selected - required:
        if s not in earlier[full[practice.stages[s].head]]:
            raise ValueError("a proper stage must precede its own full head")
    assessments = {s: members[s] for s in selected}
    load = _raw_loads(practice, assessments, parameters)
    references = {s: max(practice.references[r] for r in rows) for s, rows in assessments.items()}
    loads = {s: load(s, earlier[s]) for s in selected}
    if any(amount > parameters.H for amount in loads.values()):
        raise ValueError("a lesson exceeds the acquisition ceiling")
    for tail, head in covers:
        if load(head, earlier[head] - {tail}) <= loads[head]:
            raise ValueError(f"cover {(tail, head)} fails strict marginal help")
        if faithful:
            avoiding = frozenset(s for s in selected if tail != s and tail not in earlier[s])
            if load(head, avoiding) <= parameters.H:
                raise ValueError(f"cover {(tail, head)} fails the largest avoiding ideal")
    order = frozenset((prior, s) for s, tails in earlier.items() for prior in tails)
    deployment = sum((deployment_weights[r] for r in active), Fraction())
    objective = (parameters.kappa * bits + parameters.assessment_weight * len(selected)
                 + parameters.order_weight * len(order) + deployment
                 + sum(parameters.price(loads[s], references[s]) for s in selected))
    return Design(keys, selected, covers, order, bits, MappingProxyType(references),
                  MappingProxyType(loads), objective, MappingProxyType(assessments),
                  deployment, practice, active, parameters)


def verify(catalogue: Catalogue, design: Design, *, faithful=False,
           load_law: str | None = None) -> None:
    """Check all exact prices and order constraints under the selected load law."""
    expected = certify(catalogue, design.schedules, design.stages, design.covers,
                       faithful=faithful,
                       load_law=design.parameters.load_law if load_law is None else load_law)
    if design != expected:
        raise ValueError("solution certificate disagrees with independent trace evaluation")


def _neg(literal):
    return not literal if type(literal) is bool else literal.Not()


class _Booleans:
    """Reified Boolean expressions with constant folding and shared gates."""

    def __init__(self, model):
        self.model = model
        self.disjunctions = {}
        self.switch_blocks = {}

    def any(self, values):
        pins = {}
        for value in values:
            if value is True:
                return True
            if value is False:
                continue
            index = value.Index()
            if -index - 1 in pins:
                return True
            pins[index] = value
        if len(pins) <= 1:
            return next(iter(pins.values()), False)
        signature = tuple(sorted(pins))
        if signature not in self.disjunctions:
            out = self.model.NewBoolVar("")
            self.disjunctions[signature] = out
            self.model.AddBoolOr((*pins.values(), out.Not()))
            groups = defaultdict(list)
            for index, pin in pins.items():
                groups[self.switch_blocks.get(index, index), index in self.switch_blocks].append(pin)
            for group in groups.values():
                if len(group) == 1:
                    self.model.AddImplication(group[0], out)
                else:
                    self.model.Add(sum(group) <= out)
        return self.disjunctions[signature]

    def all(self, values):
        return _neg(self.any(_neg(value) for value in values))

    def imply(self, premise, conclusion):
        if premise is not False and conclusion is not True:
            self.model.AddBoolOr((_neg(premise), conclusion))

def _first_acquisition_floor(record, heads, eta):
    # When a record is assessed for the first time, no held proper stage
    # covers it locally. Grant every possible invocation and key hit credit.
    end = covered = 0
    intervals = sorted((call.start, call.stop) for call in record.invocations if call.head in heads)
    for start, stop in intervals:
        covered += max(0, stop - max(start, end))
        end = max(end, stop)
    return eta * (record.ticks - covered)


def _stage_index(practice):
    by_head = defaultdict(list)
    for stage in practice.stages.values():
        by_head[stage.head].append(stage)
    return {head: tuple(sorted(stages, key=lambda s: not s.full)) for head, stages in by_head.items()}


def _dyadic_size(counts, shift):
    size = 0
    for count in counts:
        if count:
            segment = count.bit_length()
            start = 1 << (segment - 1)
            size += (segment << shift) + ((count - start) << (shift - segment + 1))
    return size


def _merge_histograms(histograms):
    histograms = iter(histograms)
    first = next(histograms, {})
    second = next(histograms, None)
    if second is None:
        return first
    counts = defaultdict(int, first)
    for histogram in chain((second,), histograms):
        for key, n in histogram.items():
            counts[key] += n
    return counts


def _ready_schedules(catalogue, stages_by_head, candidates=None):
    """Remove switches whose optimistic first acquisition is impossible."""
    practice, p = catalogue.practice, catalogue.parameters
    rows = practice.records
    if candidates is None:
        candidates = tuple(block.schedules for block in catalogue.blocks)
    allowed = tuple(tuple(s for s in block if _fits_schedule(s, p)) for block in candidates)
    groups = {}
    records = {r for block in allowed for schedule in block for r in schedule.records}
    logarithmic = p.load_law == "L2"
    max_ticks = max((rows[r].ticks for r in records), default=1) if logarithmic else 1
    shift = max(1, max_ticks).bit_length() - 1
    familiar = p.familiarity
    numerator, denominator = familiar.numerator, familiar.denominator
    unit = denominator << shift
    ceiling = p.H.numerator * unit // p.H.denominator
    saving = denominator - numerator

    def size(counts):
        return _dyadic_size(counts, shift) if logarithmic else sum(counts)

    for alternatives in allowed:
        for schedule in alternatives:
            local = defaultdict(set)
            for record in schedule.records:
                local[rows[record].head].add(record)
            groups[schedule] = {head: frozenset(records) for head, records in local.items()}

    @cache
    def seen(record):
        return _distinct_keys(rows[record])

    while all(allowed):
        owners = defaultdict(set)
        for block, alternatives in enumerate(allowed):
            for schedule in alternatives:
                for head in groups[schedule]:
                    owners[head].add(block)

        active = {r for block in allowed for schedule in block for r in schedule.records}
        outside = {}

        def outside_counts(record):
            if record not in outside:
                outside[record] = _merge_histograms(
                    counts for calls, counts in _key_segments(rows[record])
                    if all(call.head not in owners for call in calls))
            return outside[record]

        exposed = {r: (size(outside_counts(r).values()) if logarithmic
                       else _first_acquisition_floor(rows[r], owners, 1)) for r in active}

        @cache
        def reachable(head, records):
            maximum = max(exposed[r] for r in records)
            if maximum * numerator > ceiling:
                return False
            if maximum * denominator <= ceiling or len(owners[head]) > 1:
                return True
            scopes = {records.intersection(stage.members) for stage in stages_by_head[head]}
            reached = []
            for scope in sorted(scopes - {frozenset()}, key=lambda rs: (len(rs), tuple(sorted(rs)))):
                granted = frozenset().union(*(earlier for earlier in reached if earlier < scope))
                difficult = tuple(r for r in scope - granted if exposed[r] * denominator > ceiling)
                if difficult:
                    if not granted:
                        continue
                    keys = set().union(*(seen(r) for r in granted))
                    if any(exposed[r] * numerator + saving * size(
                            n for key, n in outside_counts(r).items() if key not in keys
                            ) > ceiling for r in difficult):
                        continue
                reached.append(scope)
            return bool(reached and reached[-1] == records)

        surviving = tuple(tuple(s for s in alternatives
                                if all(reachable(head, records) for head, records in groups[s].items()))
                          for alternatives in allowed)
        if surviving == allowed:
            break
        allowed = surviving
    return allowed


class _ScheduleMaster:
    def __init__(self, catalogue, search, cp_model, allowed=None, *, compile_check=None,
                 pricing_budget=None):
        self.catalogue = catalogue
        self.practice = catalogue.practice
        self.parameters = catalogue.parameters
        self.search = search
        self.model = cp_model.CpModel()
        self.boolean = _Booleans(self.model)
        self.terms = []
        self.head_terms = defaultdict(list)
        self.lazy = {}
        self._installation(_ready_schedules(catalogue, search.stages_by_head) if allowed is None else allowed)
        self.owners = defaultdict(set)
        for block, alternatives in enumerate(self.switches):
            for schedule, _ in alternatives:
                for record in schedule.records:
                    self.owners[search.full[self.practice.records[record].head]].add(block)
        if search.head_order is not None and all(self.switches):
            self._local_prices(compile_check or (lambda: None), pricing_budget)
        self._objective()

    def _local_prices(self, compile_check, budget):
        deadline = None if budget is None else perf_counter() + budget

        def check():
            if deadline is not None and perf_counter() >= deadline:
                raise _SearchExpired()
            compile_check()

        search = self.search
        self.live = {h: self.boolean.any(self.active[r] for r in records)
                     for h, records in search.head_records.items()}
        for head in search.head_order:
            if self.live[head] is False:
                continue
            local = search.head_records[head]
            foreign = tuple(h for h in sorted(search.incoming[head]) if self.live[h] is not False)
            variable = tuple(h for h in foreign if self.live[h] is not True)
            cap = CAP >> len(variable)
            signatures = {frozenset()}
            if deadline is not None and perf_counter() >= deadline:
                self._defer(head, foreign)
                continue
            if len(variable) <= DEGREE and cap:
                for block in sorted(self.owners[head]):
                    projected = {local.intersection(row.records) for row, _ in self.switches[block]}
                    combined = set()
                    for a, b in product(signatures, projected):
                        combined.add(a | b)
                        if len(combined) > cap:
                            break
                    signatures = combined
                    if len(signatures) > cap:
                        break
            if len(variable) > DEGREE or len(signatures) > cap:
                self._defer(head, foreign)
                continue

            fixed = sum(1 << h for h in foreign if self.live[h] is True)
            rows = []
            try:
                for records in sorted(signatures, key=lambda rs: tuple(sorted(rs))):
                    check()
                    lookup = _LocalPrices(search, head, records, foreign) if records else None
                    for flags in product((False, True), repeat=len(variable)):
                        check()
                        offered = fixed | sum(1 << h for h, on in zip(variable, flags) if on)
                        cost = lookup.minimum(offered, check) if lookup else 0
                        if cost < search.infinity:
                            rows.append((cost, records, flags))
            except _SearchExpired:
                self._defer(head, foreign)
                continue
            self._encode_rows(head, rows, variable)

    def _defer(self, head, foreign):
        self.lazy[head] = foreign, set()
        self._head_charge(head, self.search.assessment, self.live[head])

    def _head_charge(self, head, cost, pin):
        start = len(self.terms)
        self._add_term(Fraction(cost, self.search.price_scale), pin, 1)
        self.head_terms[head].extend(self.terms[start:])

    def _encode_rows(self, head, rows, foreign):
        groups = {self.active[r].Index(): r for r in sorted(self.search.head_records[head])
                  if type(self.active[r]) is not bool}
        records = tuple(groups.values())
        inputs = [self.active[r] for r in records] + [self.live[h] for h in foreign] + [self.live[head]]
        pins = []
        for cost, members, flags in rows:
            pin = self.model.NewBoolVar("")
            pins.append((pin, tuple(r in members for r in records) + flags + (bool(members),)))
            self._head_charge(head, cost, pin)
        self.model.AddExactlyOne(pin for pin, _ in pins)
        for i, pin in enumerate(inputs):
            self.model.Add(pin == sum(row for row, data in pins if data[i]))

    def _refine(self, solver, remaining):
        search = self.search
        changed = False
        for head, (foreign, seen) in self.lazy.items():
            local = search.head_records[head]
            records = frozenset(r for r in local if solver.Value(self.active[r]))
            if not records:
                continue
            mask = sum(1 << h for h in foreign if solver.Value(self.live[h]))
            if (records, mask) in seen:
                continue
            cost = _LocalPrices(search, head, records, foreign).minimum(mask, remaining)
            inputs = [self.active[r] for r in local] + [self.live[h] for h in foreign]
            pin = self.boolean.all(x if solver.Value(x) else _neg(x) for x in inputs)
            if cost == search.infinity:
                self.boolean.imply(pin, False)
            else:
                self._head_charge(head, cost - search.assessment, pin)
            seen.add((records, mask))
            changed = True
        if changed:
            self._objective()
        return changed

    def local_bounds(self, solver, search):
        return {
            head: sum(int(price * search.price_scale) * solver.Value(var)
                      for price, var, _ in terms)
            for head, terms in self.head_terms.items()
        }

    def hint(self, design):
        self.model.ClearHints()
        for key, block in zip(design.schedules, self.switches, strict=True):
            for row, switch in block:
                if switch is not True:
                    self.model.AddHint(switch, int(row.key == key))

    def blocks_for(self, heads):
        return set().union(*(self.owners[h] for h in heads))

    def _add_term(self, cost, variable, upper):
        if cost and variable is not False:
            self.terms.append((Fraction(cost), variable, upper))

    def _installation(self, allowed):
        deployment, atoms, conflicts, dependencies = _catalogue_data(self.catalogue)
        record_sources = defaultdict(list)
        forced_records = set()
        atom_sources = defaultdict(list)
        forced_atoms = set()
        self.switches = []
        for index, valid in enumerate(allowed):
            if not valid:
                self.model.AddBoolOr([])
            switches = [(row, True if len(valid) == 1 else self.model.NewBoolVar(""))
                        for row in valid]
            if len(valid) > 1:
                self.model.AddExactlyOne(var for _, var in switches)
                self.boolean.switch_blocks.update((var.Index(), index) for _, var in switches)
            self.switches.append(switches)
            if valid:
                forced_records.update(set(valid[0].records).intersection(*(r.records for r in valid)))
                forced_atoms.update(valid[0].atoms.intersection(*(r.atoms for r in valid)))
            for row, var in switches:
                for record in row.records:
                    record_sources[record].append(var)
                for atom in row.atoms:
                    atom_sources[atom].append(var)

        self.active = {i: True if i in forced_records else self.boolean.any(record_sources[i])
                       for i in self.practice.records}
        atom_used = {atom: True if atom in forced_atoms else self.boolean.any(atom_sources[atom])
                     for atom in atoms}
        self.bit_total = sum(atom.bits * used for atom, used in atom_used.items())
        for atom, used in atom_used.items():
            self._add_term(self.parameters.kappa * atom.bits, used, 1)
        for i, cap in enumerate(CAPACITIES):
            self.model.Add(sum(atom.counts[i] * used for atom, used in atom_used.items()) <= cap)
        if self.parameters.storage_limit is not None:
            self.model.Add(self.bit_total <= min(self.parameters.storage_limit, sum(a.bits for a in atoms)))
        for left, right in conflicts:
            self.boolean.imply(atom_used[left], _neg(atom_used[right]))
        for atom, references in dependencies.items():
            for allowed in references:
                self.boolean.imply(atom_used[atom], self.boolean.any(atom_used[other] for other in allowed))
        for record, cost in deployment.items():
            self._add_term(cost, self.active[record], 1)
        self.deployment = deployment

    def _objective(self):
        scale = lcm(*(cost.denominator for cost, _, _ in self.terms))
        scaled = [(cost.numerator * (scale // cost.denominator), var, bound)
                  for cost, var, bound in self.terms]
        ceiling = 1 << 50
        total = sum(cost * max(bound, 1) for cost, _, bound in scaled)
        linear = total < ceiling
        self.objective_scale = scale
        self.objective_exact = True
        if not linear:
            # The exact total gives an upper bound on every scale with safe rounded-up coefficients.
            upper_scale = (ceiling * scale - 1) // total
            trial = (1 << (upper_scale.bit_length() - 1)) if upper_scale else 0
            while trial:
                rounded_up = sum(((cost * trial + scale - 1) // scale) * max(bound, 1)
                                 for cost, _, bound in scaled)
                if rounded_up < ceiling:
                    scaled = [(cost * trial // scale, var, bound) for cost, var, bound in scaled]
                    self.objective_scale = trial
                    self.objective_exact = False
                    linear = True
                    break
                trial >>= 1
        self.objective_bits = []
        if linear:
            self.objective = sum(cost * var for cost, var, _ in scaled)
            self.model.Minimize(self.objective)
        else:
            self.model.ClearObjective()
            # Keep large coefficients outside CP-SAT, adding their Boolean encodings by column.
            self.objective = 0
            columns = defaultdict(list)
            upper_total = 0
            encodings = {}
            for cost, var, upper in scaled:
                if isinstance(var, int):
                    self.objective += cost * var
                    continue
                index = var.Index()
                if upper > 1:
                    if index not in encodings:
                        digits = tuple(self.model.NewBoolVar("") for _ in range(upper.bit_length()))
                        self.model.Add(var == sum(bit * (1 << i) for i, bit in enumerate(digits)))
                        encodings[index] = digits
                digits = encodings.get(index, (var,))
                upper_total += cost * ((1 << len(digits)) - 1)
                for place, digit in enumerate(digits):
                    for bit in _low_bits(cost):
                        columns[place + bit.bit_length() - 1].append(digit)
            carry, upper = 0, 0
            for i in range(upper_total.bit_length()):
                inputs = columns[i]
                upper = (upper + len(inputs)) // 2
                if upper >= 2**61:
                    raise ValueError("objective carry exceeds CP-SAT's safe integer range")
                following = self.model.NewIntVar(0, upper, "") if upper else 0
                digit = self.model.NewBoolVar("")
                self.model.Add(sum(inputs) + carry == digit + 2 * following)
                self.objective_bits.append(digit)
                carry = following
        if error := self.model.Validate():
            raise ValueError(f"invalid Apex CP-SAT model: {error}")

    def support_basis(self):
        if self.objective_bits or not all(self.switches):
            return None
        return self.model.Clone(), self.objective, self.objective_scale, self.objective_exact

    def competitive_switches(self, cp_model, cutoff, remaining, *, workers=1, basis=None):
        """Prove switch support in the initial relaxation below an incumbent."""
        if basis is None:
            basis = self.support_basis()
        if basis is None:
            return None
        model, objective, scale, exact = basis
        model = model.Clone()
        bound = int(cutoff * scale) if exact else ceil(cutoff * scale)
        if bound < (1 << 53):
            model.Add(objective <= bound)
        cp = _solver(cp_model, workers)
        unseen = {var.Index(): var for alternatives in self.switches for _, var in alternatives
                  if var is not True}
        supported = set()
        while unseen:
            try:
                budget = remaining()
            except _SearchExpired:
                return None
            if budget is not None:
                cp.parameters.max_time_in_seconds = budget
            model.Maximize(sum(unseen.values()))
            status = cp.Solve(model)
            if status == cp_model.INFEASIBLE:
                break
            if status == cp_model.UNKNOWN:
                return None
            if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
                raise RuntimeError(f"Apex support CP-SAT returned {cp.StatusName(status)}")
            more = {index for index, var in unseen.items() if cp.Value(var)}
            if not more:
                if status != cp_model.OPTIMAL:
                    return None
                break
            supported.update(more)
            for index in more:
                del unseen[index]
        return tuple(frozenset(s.key for s, var in block if var is True or var.Index() in supported)
                     for block in self.switches)

    def selected_switches(self, solver):
        return tuple(next((row, var) for row, var in block if solver.Value(var))
                     for block in self.switches)

    def minimum(self, solver, cp_model, remaining, observe=None):
        bound = Fraction()
        assignment = None
        try:
            while (value := self._minimum(solver, cp_model, remaining, observe)) is not None:
                bound = Fraction(value, self.objective_scale)
                assignment = self.selected_switches(solver)
                if not self._refine(solver, remaining):
                    return value
        except _SearchExpired as expired:
            raise _SearchExpired(max(bound, expired.lower_bound),
                                 expired.assignment or assignment) from None

    def _minimum(self, solver, cp_model, remaining, observe):
        model = self.model
        digits = self.objective_bits
        if digits:
            model = model.Clone()

        assignment = None

        def integer_bound():
            response = solver.ResponseProto()
            if not response.inner_objective_lower_bound and not response.best_objective_bound:
                # An interrupted presolve can return without either bound.
                return 0
            # CP-SAT reports the integer expression before adding the objective offset.
            return max(0, response.inner_objective_lower_bound + int(model.Proto().objective.offset))

        def optimize(prefix=0, place=0):
            nonlocal assignment
            try:
                limit = remaining()
            except _SearchExpired:
                raise _SearchExpired(Fraction(prefix, self.objective_scale), assignment) from None
            if limit is not None:
                solver.parameters.max_time_in_seconds = limit
            status = solver.Solve(model)
            if status == cp_model.INFEASIBLE:
                return False
            if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
                assignment = self.selected_switches(solver)
            if status in (cp_model.FEASIBLE, cp_model.UNKNOWN):
                bound = prefix + (integer_bound() << place)
                raise _SearchExpired(Fraction(bound, self.objective_scale), assignment)
            if status != cp_model.OPTIMAL:
                raise RuntimeError(f"Apex CP-SAT returned {solver.StatusName(status)}")
            return True

        if not digits:
            if not optimize():
                return None
            value = solver.Value(self.objective)
            if observe is not None:
                bound = integer_bound()
                observe(Fraction(bound, self.objective_scale), assignment, approximate=bound < value)
                if bound < value:
                    # Refinement and schedule cuts need a proved relaxation minimizer.
                    gap = solver.parameters.relative_gap_limit
                    solver.parameters.relative_gap_limit = 0
                    try:
                        if not optimize():
                            return None
                        value = solver.Value(self.objective)
                        observe(Fraction(value, self.objective_scale), assignment)
                    finally:
                        solver.parameters.relative_gap_limit = gap
            return value
        # A digit's relative gap does not bound the complete objective.
        gap = solver.parameters.relative_gap_limit
        solver.parameters.relative_gap_limit = 0
        try:
            value = self.objective
            for i in reversed(range(len(digits))):
                digit = digits[i]
                model.Minimize(digit)
                if not optimize(value, i):
                    if i == len(digits) - 1:
                        return None
                    raise RuntimeError("proven objective prefix became infeasible")
                optimum = solver.Value(digit)
                value += optimum << i
                if observe is not None:
                    observe(Fraction(value, self.objective_scale), None)
                if i:
                    model.Add(digit == optimum)
        finally:
            solver.parameters.relative_gap_limit = gap
        return value


class _SearchExpired(Exception):
    def __init__(self, lower_bound=Fraction(), assignment=None):
        self.lower_bound = lower_bound
        self.assignment = assignment


def _labels(mask):
    return (bit.bit_length() - 1 for bit in _low_bits(mask))


def _maximal(mask, parents):
    maximal = mask
    for stage in _labels(mask):
        maximal &= ~parents[stage]
    return maximal


def _boundary(parents, donors):
    relevant = donors
    for stage in _labels(donors):
        relevant |= parents[stage]
    return tuple((stage, parents[stage]) for stage in _labels(relevant))


class _KeyCounts:
    """Combine equal invocation contexts without expanding their shared keys."""

    def __init__(self, batches):
        self.batches = tuple(batches)
        self.ticks = sum(ticks for _, ticks in self.batches)

    @cached_property
    def counts(self):
        return _merge_histograms(histogram for histogram, _ in self.batches)


class _HeadRows:
    def __init__(self, search, head, active, *, only_foreign_full=False):
        self.search = search
        self.head = head
        self.active = active
        self.practice = search.practice
        self.members = {}
        active_by_head = defaultdict(set)
        for r in active:
            active_by_head[self.practice.records[r].head].add(r)
        for name, records in active_by_head.items():
            seen = set()
            for stage in search.stages_by_head[name]:
                if only_foreign_full and stage.key != head and not stage.full and search.head_of[stage.key] != head:
                    continue
                extension = frozenset(records.intersection(stage.members))
                if extension and extension not in seen:
                    self.members[stage.key] = extension
                    seen.add(extension)
        self.local = tuple(sorted((s for s in self.members if s != head and search.head_of[s] == head),
                                  key=lambda s: (len(self.members[s]), s)))
        self.local_mask = sum(1 << s for s in self.local)
        self.foreign = sum(1 << h for h in search.incoming[head] if h != head and h in self.members)
        self.fixed = {s: search.assessment + search.reference * max(
            self.practice.references[r] for r in self.members[s]) for s in (*self.local, head)}
        self.donors = defaultdict(list)
        for s, records in self.members.items():
            label = self.practice.stages[s]
            self.donors[label.head].append(
                (1 << s, label.full, frozenset(self.practice.records[r].binding for r in records)))
        self.basis = {r: 1 << i for i, r in enumerate(sorted(self.members[head]))}
        self.incidence = {s: sum(self.basis[r] for r in self.members[s]) for s in self.local}
        self.canonical = {}
        self.local_union = lru_cache(maxsize=4096)(self._local_union)
        self.groups = cache(self._groups)
        self.rows = cache(self._rows)
        self.evaluate = lru_cache(maxsize=4096)(self._evaluate)
        self.bracket = lru_cache(maxsize=4096)(self._bracket)
        self.witnessed = lru_cache(maxsize=4096)(self._witnessed)
        self.sources = lru_cache(maxsize=4096)(self._sources)

    def _local_union(self, mask):
        out = 0
        for s in _labels(mask):
            out |= self.incidence[s]
        return out

    def canonical_local(self, stage, mask):
        if len(self.canonical) >= 4096:
            self.canonical.clear()
        return self.canonical.setdefault((stage, self.local_union(mask)), mask)

    def _groups(self, record):
        groups = defaultdict(list)
        row = self.practice.records[record]
        for calls, histogram in _key_segments(row):
            cover = practiced = 0
            for call in calls:
                for bit, full, bindings in self.donors[call.head]:
                    if full or call.binding in bindings:
                        cover |= bit
                    else:
                        practiced |= bit
            groups[cover, practiced & ~cover].append((histogram, sum(histogram.values())))
        result = tuple((cover, practiced, _KeyCounts(batches))
                       for (cover, practiced), batches in groups.items())
        if sum(keys.ticks for _, _, keys in result) != row.ticks:
            raise ValueError("the compact donor decoder must account for every charged tick")
        return result

    def _rows(self, stage):
        rows = []
        support = 0
        siblings = tuple(s for s in self.local if self.members[s] < self.members[stage])
        local_practice = sum(1 << s for s in siblings)
        for record in sorted(self.members[stage], key=lambda r: -self.practice.records[r].ticks):
            local_cover = sum(1 << s for s in siblings if record in self.members[s])
            row = []
            for inherited, keys, counts in self.groups(record):
                cover = inherited | local_cover
                practiced = (keys | local_practice) & ~cover
                support |= cover | practiced
                row.append((cover, practiced, counts))
            rows.append(row)
        return rows, support

    def _sources(self, donors):
        records = frozenset().union(*(self.members[s] for s in _labels(donors)))
        return tuple(sorted(records, key=lambda r: (self.practice.records[r].ticks, r)))

    def _bracket(self, histogram, sources):
        step_keys, probe_keys = self.search.observed_keys(sources)
        step_count = 0
        possible = []
        for key, n in histogram.counts.items():
            if key[0] == "step":
                if key in step_keys:
                    step_count += n
            elif key in probe_keys:
                possible.append((key, n))
        return step_count, sum(n for _, n in possible), tuple(possible)

    def _witnessed(self, histogram, sources):
        return sum(n for key, n in self.bracket(histogram, sources)[2]
                   if self.search.knows_probe(sources, key))

    def _evaluate(self, stage, held, *, readiness_only=False):
        q = self.search
        if q.logarithmic:
            return self._logarithmic(stage, held, readiness_only)
        # A proved upper bound at the ceiling suffices for a readiness test.
        maximum = q.ceiling if readiness_only else 0
        pending = []
        saving = q.load_scale - q.familiar
        for row in self.rows(stage)[0]:
            remaining = [(key_mask & held, histogram) for cover, key_mask, histogram in row if not cover & held]
            ticks = sum(histogram.ticks for _, histogram in remaining)
            if ticks * q.familiar > q.ceiling:
                return q.ceiling + 1
            upper = ticks * q.load_scale
            if upper <= maximum:
                continue
            uncertain = 0
            tests = []
            if saving:
                for practice, histogram in remaining:
                    if not practice:
                        continue
                    sources = self.sources(practice)
                    sure, possible, _ = self.bracket(histogram, sources)
                    upper -= saving * sure
                    uncertain += possible
                    if possible:
                        tests.append((histogram, sources))
            lower = upper - saving * uncertain
            if lower > q.ceiling:
                return q.ceiling + 1
            maximum = max(maximum, lower)
            if lower < upper:
                pending.append((upper, tests))
        for upper, tests in sorted(pending, key=lambda item: -item[0]):
            if upper <= maximum:
                break
            actual = upper - saving * sum(self.witnessed(histogram, sources) for histogram, sources in tests)
            if actual > q.ceiling:
                return q.ceiling + 1
            maximum = max(maximum, actual)
        return maximum

    def _logarithmic(self, stage, held, readiness_only):
        q = self.search
        maximum = q.ceiling if readiness_only else 0
        shift = q.dyadic_shift
        for row in self.rows(stage)[0]:
            remaining = [(practiced & held, histogram.counts)
                         for cover, practiced, histogram in row if not cover & held]
            uncovered = _merge_histograms(counts for _, counts in remaining)
            size = _dyadic_size(uncovered.values(), shift)
            upper = (q.familiar_unit + q.saving_unit) * size
            if upper <= maximum:
                continue
            base = q.familiar_unit * size
            if base > q.ceiling:
                return q.ceiling + 1
            if not any(practiced for practiced, _ in remaining):
                if upper > q.ceiling:
                    return q.ceiling + 1
                maximum = upper
                continue
            unfamiliar, possible = defaultdict(int), []
            for practiced, counts in remaining:
                if not practiced:
                    for key, n in counts.items():
                        unfamiliar[key] += n
                    continue
                sources = self.sources(practiced)
                steps, probes = q.observed_keys(sources)
                for key, n in counts.items():
                    if key in probes:
                        possible.append((key, n, sources))
                    elif key not in steps:
                        unfamiliar[key] += n
            lower = base + q.saving_unit * _dyadic_size(unfamiliar.values(), shift)
            if lower > q.ceiling:
                return q.ceiling + 1
            if possible:
                for key, n, sources in possible:
                    if not q.knows_probe(sources, key):
                        unfamiliar[key] += n
                lower = base + q.saving_unit * _dyadic_size(unfamiliar.values(), shift)
            if lower > q.ceiling:
                return q.ceiling + 1
            maximum = max(maximum, lower)
        return maximum

    def _supported(self, stage, held):
        held &= self.rows(stage)[1]
        if self.head not in self.search.incoming[self.head]:
            local = self.canonical_local(stage, held & self.local_mask)
            held = (held & ~self.local_mask) | local
        return held

    def load(self, stage, held):
        return self.evaluate(stage, self._supported(stage, held))

    def ready(self, stage, held):
        return self.evaluate(stage, self._supported(stage, held),
                             readiness_only=True) <= self.search.ceiling

    def charge(self, stage, load):
        return self.fixed[stage] + self.search.price(load)


class _LocalPrices:
    """Head price for a fixed local record signature and offered incoming mask."""

    def __init__(self, search, head, records, foreign):
        active = records | frozenset(min(search.head_records[h]) for h in foreign)
        self.rows = _HeadRows(search, head, active, only_foreign_full=True)
        self.search = search
        self.price = lru_cache(maxsize=8192)(self._price)
        self.support = {
            stage: sum(1 << s for s in self.rows.local
                       if self.rows.members[s] < self.rows.members[stage])
            for stage in (*self.rows.local, head)
        }

    def _price(self, stage, local, offered, check):
        rows, search = self.rows, self.search
        check()
        load = rows.load(stage, local | offered)
        if load > search.ceiling:
            return search.infinity
        best = rows.charge(stage, load) + offered.bit_count() * search.pair
        for bit in _low_bits(offered):
            best = min(best, self.price(stage, local, offered ^ bit, check))
        return best

    def minimum(self, mask, check=lambda: None, *, compulsory=False):
        rows, search = self.rows, self.search
        if len(rows.local) > PROPER_LIMIT:
            return _depth_bound(rows, mask, check)
        allowed = rows.local
        if not rows.ready(rows.head, mask):
            ready = []
            reached = 0
            for stage in rows.local:
                check()
                if rows.ready(stage, mask | reached):
                    ready.append(stage)
                    reached |= 1 << stage
            if not rows.ready(rows.head, mask | reached):
                return search.infinity
            allowed = ready

        def charge(stage, held):
            local = rows.canonical_local(stage, held & self.support[stage])
            return self.price(stage, local, mask & rows.rows(stage)[1], check)

        future = [tuple(dict.fromkeys(self.support[s] for s in (*allowed[i:], rows.head)))
                  for i in range(len(allowed) + 1)]
        queue = [(0, 0, 0)]
        seen = set()
        best = search.infinity
        fixed = rows.fixed[rows.head]
        while queue:
            cost, i, held = heappop(queue)
            if cost + fixed >= best:
                break
            check()
            signature = i, tuple(rows.local_union(held & scopes) for scopes in future[i])
            if signature in seen:
                continue
            seen.add(signature)
            finish = charge(rows.head, held)
            best = min(best, cost + finish)
            if search.faithful and not compulsory and finish < search.infinity:
                continue
            if cost + fixed + search.assessment + search.pair >= best:
                continue
            for j in range(i, len(allowed)):
                stage = allowed[j]
                if cost + rows.fixed[stage] + search.pair + fixed >= best:
                    continue
                subtotal = cost + charge(stage, held) + search.pair
                if subtotal + fixed < best:
                    heappush(queue, (subtotal, j + 1, held | (1 << stage)))
        return best

def _depth_bound(rows, mask, check):
    """Grant every affordable stage at each depth and price only the cheapest."""
    search = rows.search
    granted = prefix = 0
    best = search.infinity
    while True:
        check()
        load = rows.load(rows.head, mask | granted)
        if load <= search.ceiling:
            best = min(best, prefix + rows.charge(rows.head, load))
        if prefix + search.assessment + search.pair + rows.fixed[rows.head] >= best:
            return best
        extended = granted
        cheapest = search.infinity
        for stage in rows.local:
            load = rows.load(stage, mask | granted)
            if load <= search.ceiling:
                extended |= 1 << stage
                cheapest = min(cheapest, rows.charge(stage, load))
        if extended == granted:
            return best
        granted = extended
        prefix += cheapest + search.pair


class _OrderSearch:
    def __init__(self, catalogue, faithful, stages_by_head=None, allowed=None, *, load_basis=None):
        self.stages_by_head = _stage_index(catalogue.practice) if stages_by_head is None else stages_by_head
        if allowed is None:
            allowed = tuple(b.schedules for b in catalogue.blocks)
        self.practice = catalogue.practice
        self.faithful = faithful
        p = catalogue.parameters
        self.logarithmic = p.load_law == "L2"
        possible = frozenset(r for block in allowed for s in block for r in s.records)
        denominator = p.familiarity.denominator
        self.cold_sizes = {}
        self.dyadic_shift = 0
        if self.logarithmic:
            if load_basis is None:
                max_count = 1
                for r in possible:
                    counts = _merge_histograms(histogram for _, histogram in
                                               _key_segments(self.practice.records[r]))
                    largest = max(counts.values(), default=1)
                    max_count = max(max_count, largest)
                    shift = max(largest, 1).bit_length() - 1
                    self.cold_sizes[r] = Fraction(_dyadic_size(counts.values(), shift), 1 << shift)
                self.dyadic_shift = max_count.bit_length() - 1
            else:
                self.dyadic_shift = load_basis.dyadic_shift
            # Familiarity multiplies the dyadic interpolant, so clear their product.
            denominator <<= self.dyadic_shift
        self.load_scale = lcm(denominator, p.eta.denominator, p.H.denominator, p.c.denominator)
        self.price_scale = self.load_scale * lcm(
            p.gamma.denominator, p.rho.denominator,
            p.assessment_weight.denominator, p.order_weight.denominator)
        self.familiar, self.ceiling, self.hinge = (
            int(x * self.load_scale) for x in (p.familiarity, p.H, p.c))
        self.familiar_unit, familiar_remainder = divmod(self.familiar, 1 << self.dyadic_shift)
        self.saving_unit, saving_remainder = divmod(self.load_scale - self.familiar, 1 << self.dyadic_shift)
        if familiar_remainder or saving_remainder:
            raise RuntimeError("Apex dyadic load scaling lost precision")
        self.assessment, self.pair, self.reference = (
            int(x * self.price_scale) for x in (p.assessment_weight, p.order_weight, p.rho))
        self.load_price = self.price_scale // self.load_scale
        self.overload_price = int(p.gamma * self.load_price)
        self.full = {s.head: label for label, s in self.practice.stages.items() if s.full}
        self.head_of = {label: self.full[s.head] for label, s in self.practice.stages.items()}
        self.head_records = {h: frozenset(self.practice.stages[h].members) for h in self.full.values()}
        self.record_calls = {r: frozenset(self.full[call.head] for call in row.invocations if call.head in self.full)
                             for r, row in self.practice.records.items()}
        self.incoming = {
            h: set().union(*(self.record_calls[r] for r in records & possible))
            for h, records in self.head_records.items()
        }
        self.scope_records = {h: frozenset().union(*(self.head_records[u] for u in incoming | {h}))
                              for h, incoming in self.incoming.items()}
        self.head_order = self._topological_order(self.incoming)
        self.step_keys = cache(lambda r: frozenset(
            key for key in _distinct_keys(self.practice.records[r]) if key[0] == "step"))
        self.observed_keys = lru_cache(maxsize=256)(self._observed_keys)
        self.knows_probe = lru_cache(maxsize=8192)(self._knows_probe)
        size = len(self.head_of)
        self.infinity = 1 + size * (self.assessment + self.pair * size + self.price(self.ceiling)
                                     + self.reference * max(self.practice.references.values(), default=0))
        self.rows = cache(lambda head, active: _HeadRows(self, head, active))
        self.extend = lru_cache(maxsize=256)(
            lambda rows, boundary, proper, check: tuple(self._extend(rows, boundary, proper, check)))
        self.accepted_cones = set()

    def _observed_keys(self, sources):
        return (
            frozenset().union(*(self.step_keys(r) for r in sources)),
            frozenset().union(*(self.practice.records[r].probe_ticks for r in sources)),
        )

    def _knows_probe(self, sources, key):
        return any(key in self.practice.records[r].probe_ticks and key in self.practice.witnesses.get(r, ())
                   for r in sources)

    @staticmethod
    def _topological_order(incoming):
        pending = set(incoming)
        order = []
        while pending:
            head = next((h for h in sorted(pending) if not incoming[h] & pending), None)
            if head is None:
                return None
            pending.remove(head)
            order.append(head)
        return tuple(order)

    def price(self, load):
        return self.load_price * load + self.overload_price * max(0, load - self.hinge)

    def greedy(self, active, check):
        """Find a compulsory incumbent by teaching feasible proper scopes first."""
        live = {head: records & active for head, records in self.head_records.items() if records & active}
        order = self._topological_order({head: set().union(*(self.record_calls[r] for r in records))
                                         for head, records in live.items()})
        if order is None:
            return
        parents, charges = {}, {}
        for head in order:
            rows = self.rows(head, active & self.scope_records[head])

            def teach(stage):
                check()
                _, support = rows.rows(stage)
                held = sum(1 << s for s in parents if support & (1 << s))
                for s in _labels(held):
                    held |= parents[s]
                load = rows.load(stage, held)
                if load > self.ceiling:
                    return False
                while True:
                    redundant = next((s for s in _labels(_maximal(held, parents))
                                      if rows.load(stage, held ^ (1 << s)) == load), None)
                    if redundant is None:
                        break
                    held ^= 1 << redundant
                parents[stage] = held
                charges[stage] = rows.charge(stage, load) + self.pair * held.bit_count()
                return True

            proper = sorted(rows.local, key=lambda s: (-len(rows.members[s]), s))
            while not teach(head):
                stage = next((s for s in proper if teach(s)), None)
                if stage is None:
                    return
                proper.remove(stage)
            for stage in rows.local:
                if stage in parents and not parents[head] & (1 << stage):
                    del parents[stage], charges[stage]
        return sum(charges.values()), parents

    def lists(self, rows, limit, check):
        """Enumerate affordable lists with optimistic foreign full heads held."""
        full = rows.head

        def visit(start, held, subtotal, picked):
            check()
            fixed = subtotal + rows.fixed[full]
            if fixed > limit():
                return
            load = rows.load(full, rows.foreign | held)
            if load <= self.ceiling:
                total = fixed + self.price(load)
                if total <= limit():
                    yield total, picked
                if self.faithful:
                    return
            if fixed + self.assessment + self.pair > limit():
                return
            for i in range(start, len(rows.local)):
                stage = rows.local[i]
                load = rows.load(stage, rows.foreign | held)
                if load <= self.ceiling:
                    yield from visit(i + 1, held | (1 << stage),
                                     subtotal + rows.charge(stage, load) + self.pair, (*picked, stage))

        return visit(0, 0, 0, ())

    def minimum(self, rows, check=lambda: None):
        best = self.infinity
        for cost, _ in self.lists(rows, lambda: best - 1, check):
            best = cost
        return best

    def _ideals(self, rows, stage, parents, donors, own, check, *, shortcut=False):
        _, support = rows.rows(stage)
        donors &= support
        if rows.load(stage, donors) > self.ceiling:
            return
        after = {u: 0 for u in _labels(donors)}
        for v in after:
            for u in _labels(parents[v] & donors):
                after[u] |= 1 << v
        if shortcut:
            # A donor is necessary exactly when its largest avoiding ideal is unready.
            ideal = 0
            for u, descendants in after.items():
                bit = 1 << u
                if rows.load(stage, donors & ~(bit | descendants)) > self.ceiling:
                    ideal |= bit | parents[u]
            if own & ~ideal == 0:
                load = rows.load(stage, ideal)
                if load <= self.ceiling:
                    yield ideal, load
            return

        def antichains(remaining, ideal, covers):
            check()
            if not own & ~ideal:
                load = rows.load(stage, ideal)
                if load <= self.ceiling and all(
                        rows.load(stage, ideal ^ bit) > load for bit in _low_bits(covers)):
                    yield ideal, load
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                u = bit.bit_length() - 1
                yield from antichains(remaining & ~(parents[u] | after[u]),
                                      ideal | bit | parents[u], covers | bit)

        yield from antichains(donors, 0, 0)

    def _extend(self, rows, boundary, proper, check, limit=None):
        parents = dict(boundary)
        stages = (*proper, rows.head)
        own = sum(1 << s for s in proper)

        def visit(index, donors, cost, added, fixed_remaining):
            check()
            if limit is not None and cost + fixed_remaining > limit:
                return
            if index == len(stages):
                yield cost, added
                return
            s = stages[index]
            for ideal, load in self._ideals(rows, s, parents, donors, own if s == rows.head else 0, check,
                                            shortcut=self.faithful):
                parents[s] = ideal
                yield from visit(index + 1, donors | (1 << s),
                                 cost + rows.charge(s, load) + self.pair * ideal.bit_count(),
                                 (*added, (s, ideal)), fixed_remaining - rows.fixed[s])
                del parents[s]

        # Ancestors are included in the boundary. Only incoming heads can be direct donors here.
        donors = sum(1 << s for s in parents if self.head_of[s] in self.incoming[rows.head])
        return visit(0, donors, 0, (), sum(rows.fixed[s] for s in stages))

    def _acyclic(self, contexts, bounds, heads, limit, check, *, feasibility=False, improve=None,
                 bounded_memory=False):
        incoming = {h: self.incoming[h] & heads for h in heads}
        sinks = heads - set().union(*incoming.values())
        visited = {}
        sink_cache = {}
        winner = None

        def sink_extension(head, boundary, budget, accept):
            key = head, boundary
            checked, best = sink_cache.get(key, (-1, None))
            if best is not None or checked >= budget:
                return best
            rows, bound = contexts[head], bounds[head]
            band = min(budget, max(checked + 1, self.pair))
            while True:
                for _, proper in self.lists(rows, lambda: bound + band, check):
                    for actual, additions in self._extend(rows, boundary, proper, check, bound + band):
                        delta = actual - bound
                        if delta < 0:
                            raise RuntimeError("Apex local bound exceeds its exact extension")
                        if checked < delta <= band:
                            best = delta, additions
                            band = delta - 1
                            if accept is not None:
                                accept(delta, additions)
                            if band == checked:
                                break
                    if band == checked:
                        break
                if best is not None or band >= budget:
                    break
                checked, band = band, min(budget, 2 * max(1, band))
            if len(sink_cache) >= 4096:
                sink_cache.clear()
            # A hit is optimal; a miss only rules out extensions through this budget.
            sink_cache[key] = budget, best
            return best

        def visit(pending, parents, cost):
            check()
            if cost >= limit:
                return False
            if not pending:
                accept_order(cost, parents)
                return feasibility
            future_donors = set().union(*(incoming[h] for h in pending))
            signature = (pending, _boundary(parents, sum(
                1 << s for s in parents if self.head_of[s] in future_donors)))
            if visited.get(signature, self.infinity) <= cost:
                return False
            if len(visited) >= 8192:
                visited.clear()
            visited[signature] = cost
            ready = (h for h in pending if not incoming[h] & pending)
            head = min(ready, key=lambda h: (h not in sinks, h))
            rows, bound = contexts[head], bounds[head]
            boundary = _boundary(parents, sum(1 << s for s in parents if self.head_of[s] in incoming[head]))
            rest = pending - {head}
            if head in sinks:
                def accept(delta, additions):
                    accept_order(cost + delta, parents | dict(additions))

                extension = sink_extension(head, boundary, limit - cost - 1, accept if not rest else None)
                if extension is None:
                    return False
                delta, additions = extension
                if not rest:
                    if cost + delta < limit:
                        accept(delta, additions)
                    return feasibility
                return cost + delta < limit and visit(rest, parents | dict(additions), cost + delta)
            band = min(limit - cost - 1, self.pair)
            previous = -1
            while band > previous:
                def extensions():
                    for _, proper in self.lists(rows, lambda: bound + band, check):
                        candidates = (self._extend(rows, boundary, proper, check, bound + band)
                                      if bounded_memory else self.extend(rows, boundary, proper, check))
                        for actual, additions in candidates:
                            delta = actual - bound
                            if delta < 0:
                                raise RuntimeError("Apex local bound exceeds its exact extension")
                            if previous < delta <= band:
                                yield delta, additions

                choices = extensions() if bounded_memory else sorted(extensions())
                for delta, additions in choices:
                    if cost + delta >= limit:
                        continue
                    if visit(rest, parents | dict(additions), cost + delta):
                        return True
                previous, band = band, min(limit - cost - 1, 2 * max(1, band))
            return False

        def accept_order(cost, parents):
            nonlocal limit, winner
            limit, winner = cost, parents
            if improve is not None:
                improve(cost, parents)

        visit(heads, {}, 0)
        return limit, winner

    def acyclic(self, active, local_bounds, limit, check, *, seed=False, improve=None):
        contexts = {h: self.rows(h, active & self.scope_records[h]) for h in self.head_order
                    if self.head_records[h] & active}
        bounds = {h: local_bounds[h] if h in local_bounds else (
            _depth_bound(rows, rows.foreign, check) if seed else 0) for h, rows in contexts.items()}
        if any(bound == self.infinity for bound in bounds.values()):
            return limit, None, None
        if seed and improve is not None:
            offset = sum(bounds.values())

            def accept(cost, parents):
                improve(cost + offset, parents)
        else:
            accept = improve
        if self.faithful and not seed:
            cones = {}
            for h in contexts:
                cones[h] = frozenset({h}).union(*(cones[u] for u in self.incoming[h] if u in contexts))
            for cone in sorted(cones.values(), key=lambda c: (len(c), tuple(sorted(c)))):
                signature = tuple((h, contexts[h].active) for h in sorted(cone))
                if signature not in self.accepted_cones:
                    _, witness = self._acyclic(contexts, bounds, cone, self.infinity, check, feasibility=True)
                    if witness is None:
                        # Fix the inactive incoming heads as well as the active cone.
                        return limit, None, cone.union(*(self.incoming[h] for h in cone))
                    self.accepted_cones.add(signature)
        cost, witness = self._acyclic(contexts, bounds, frozenset(contexts), limit, check,
                                      feasibility=seed, improve=accept)
        return cost, witness, None

    def cyclic(self, active, limit, check, *, seed=False, improve=None):
        members, required, _ = _members(self.practice, active)
        optional = sum(1 << s for s in members.keys() - required)
        full = sum(1 << s for s in required)
        rows = {h: self.rows(h, active & self.scope_records[h]) for h in required}
        parents = {}
        winner = None

        def visit(pending, held, own, cost, fixed_remaining):
            nonlocal limit, winner
            check()
            if cost + fixed_remaining >= limit:
                return
            signature = tuple(sorted(parents.items()))
            if signature in visited:
                return
            if len(visited) >= 8192:
                visited.clear()
            visited.add(signature)
            if not pending:
                if self.faithful:
                    for s, prior in parents.items():
                        row = rows[self.head_of[s]]
                        for u in _labels(_maximal(prior, parents)):
                            avoiding = sum(1 << t for t in parents if t != u and not parents[t] & (1 << u))
                            if row.load(s, avoiding) <= self.ceiling:
                                return
                limit, winner = cost, parents.copy()
                if improve is not None:
                    improve(cost, winner)
                return seed
            for s in _labels(pending):
                h = self.head_of[s]
                if s == h and own[h] & pending:
                    continue
                row = rows[h]
                for ideal, load in self._ideals(row, s, parents, held, own[h] if s == h else 0, check):
                    parents[s] = ideal
                    bit = 1 << s
                    found = visit(pending ^ bit, held | bit, own,
                                  cost + row.charge(s, load) + self.pair * ideal.bit_count(),
                                  fixed_remaining - row.fixed[s])
                    del parents[s]
                    if found:
                        return True

        def selections():
            if seed and optional:
                yield 0
            selection = optional
            while True:
                if selection or not seed or not optional:
                    yield selection
                if not selection:
                    break
                selection = (selection - 1) & optional

        for selection in selections():
            check()
            own = dict.fromkeys(required, 0)
            for s in _labels(selection):
                own[self.head_of[s]] |= 1 << s
            chosen = full | selection
            fixed = sum(rows[self.head_of[s]].fixed[s] for s in _labels(chosen))
            visited = set()
            if visit(chosen, 0, own, 0, fixed):
                break
        return limit, winner


def _structural_installations(switches, fallback, search, check):
    """Offer checked, normalized call heads as public skills in starting designs."""
    heads, calls, choices = {}, {}, defaultdict(dict)
    for block, alternatives in enumerate(switches):
        for schedule, _ in alternatives:
            check()
            heads[block, schedule.key] = {search.full[search.practice.records[r].head] for r in schedule.records}
            calls[block, schedule.key] = set().union(*(search.record_calls[r] for r in schedule.records))
            for head in heads[block, schedule.key]:
                choices[head].setdefault(block, schedule)

    def rank(block, schedule):
        return -len(calls[block, schedule.key] & choices.keys())

    def close(prefix, block, schedule):
        check()
        installed = prefix | {block: schedule}
        selected_heads = set().union(*(heads[b, s.key] for b, s in installed.items()))
        pending = sorted(calls[block, schedule.key] & choices.keys())
        while pending:
            head = pending.pop()
            if head in selected_heads:
                continue
            # shortcut: use the first available public owner, widen if head matches need backtracking.
            choice = next(((b, s) for b, s in choices[head].items() if b not in installed), None)
            if choice is None:
                return
            owner, schedule = choice
            installed[owner] = schedule
            selected_heads.update(heads[owner, schedule.key])
            pending.extend(sorted(calls[owner, schedule.key] & choices.keys()))
        return installed

    candidates = [sorted((s for s, _ in alternatives), key=lambda s: rank(block, s))
                  for block, alternatives in enumerate(switches)]
    fill_order = sorted(range(len(fallback)), key=lambda b: -max(
        (search.practice.records[r].ticks for r in fallback[b].records), default=0))

    def complete(installed):
        return tuple(installed.get(block, schedule) for block, schedule in enumerate(fallback))

    seeds = ((block, schedule) for block, alternatives in enumerate(candidates) for schedule in alternatives)
    for block, seed in sorted(seeds, key=lambda item: rank(*item)):
        if rank(block, seed) == 0:
            break
        base = close({}, block, seed)
        if base is None:
            continue
        installed = base
        for other in fill_order:
            if other not in installed:
                for schedule in candidates[other]:
                    extended = close(installed, other, schedule)
                    if extended is not None:
                        installed = extended
                        break
        yield complete(installed)
        if installed != base:
            yield complete(base)


def _polish(catalogue, design, *, faithful=False, time_limit=None, load_basis=None):
    """Improve each call component and retain its proved conditional bound."""
    deadline = None if time_limit is None else perf_counter() + float(time_limit)
    allowed = tuple(tuple(row for row in block.schedules if row.key == key)
                    for block, key in zip(catalogue.blocks, design.schedules, strict=True))
    search = _OrderSearch(catalogue, faithful, allowed=allowed, load_basis=load_basis)
    active = design.active_records
    installation = catalogue.parameters.kappa * design.bits + design.deployment
    heads = {h for h, records in search.head_records.items() if records & active}
    neighbours = {h: search.incoming[h] & heads for h in heads}
    for head in heads:
        for donor in search.incoming[head] & heads:
            neighbours[donor].add(head)
    pending = heads.copy()
    components = []
    while pending:
        component = set()
        stack = [min(pending)]
        while stack:
            head = stack.pop()
            if head in pending:
                pending.remove(head)
                component.add(head)
                stack.extend(neighbours[head] & pending)
        weight = sum(len(search.stages_by_head[search.practice.stages[h].head]) for h in component)
        components.append((weight, frozenset(component)))

    held = dict.fromkeys(design.stages, 0)
    for u, s in design.order:
        held[s] |= 1 << u
    by_head = defaultdict(dict)
    for s, prior in held.items():
        by_head[search.head_of[s]][s] = prior
    remaining_weight = sum(weight for weight, _ in components)
    parents = {}
    total = conditional = 0
    for weight, component in sorted(components, key=lambda item: (item[0], min(item[1]))):
        if deadline is not None:
            now = perf_counter()
            component_deadline = now + max(0, deadline - now) * weight / remaining_weight
        remaining_weight -= weight
        best = {s: prior for h in component for s, prior in by_head[h].items()}
        cost = sum(search.assessment + search.reference * design.references[s] + search.pair * prior.bit_count()
                   + search.price(int(design.loads[s] * search.load_scale)) for s, prior in best.items())
        bounds = {h: search.assessment + search.reference * design.references[h] for h in component}
        offset = sum(bounds.values())

        def check():
            if deadline is not None and perf_counter() >= component_deadline:
                raise _SearchExpired()

        def improve(price, order):
            nonlocal cost, best
            cost, best = price, order

        try:
            check()
            incoming = {h: search.incoming[h] & component for h in component}
            acyclic = search._topological_order(incoming) is not None
            for h in sorted(component):
                check()
                if h in incoming[h]:
                    # Same-head calls can use incomparable scopes omitted by local pricing.
                    continue
                local = _LocalPrices(search, h, active & search.head_records[h], sorted(incoming[h]))
                bound = local.minimum(local.rows.foreign, check, compulsory=not acyclic)
                if bound == search.infinity or offset - bounds[h] + bound > cost:
                    raise RuntimeError("Apex fixed-installation bound exceeds the certified incumbent")
                offset += bound - bounds[h]
                bounds[h] = bound
            if offset < cost:
                if acyclic:
                    contexts = {h: search.rows(h, active & search.scope_records[h]) for h in component}

                    def accept(delta, order):
                        improve(offset + delta, order)

                    search._acyclic(contexts, bounds, component, cost - offset, check,
                                    improve=accept, bounded_memory=True)
                else:
                    records = frozenset().union(*(search.head_records[h] for h in component)) & active
                    search.cyclic(records, cost, check, improve=improve)
        except _SearchExpired:
            conditional += offset
        else:
            conditional += cost
        parents.update(best)
        total += cost

    lower = installation + Fraction(conditional, search.price_scale)
    objective = installation + Fraction(total, search.price_scale)
    if parents == held:
        if objective != design.objective:
            raise RuntimeError("Apex fixed-installation scaling lost precision")
        return design, lower
    covers = {(u, s) for s, mask in parents.items() for u in _labels(_maximal(mask, parents))}
    candidate = certify(catalogue, design.schedules, parents, covers, faithful=faithful)
    if (candidate.objective != objective
            or candidate.order != {(u, s) for s, mask in parents.items() for u in _labels(mask)}):
        raise RuntimeError("Apex search and independent certification disagree")
    return candidate, lower


def _make_search(catalogue, faithful, cp_model, candidates=None, *, compile_check=None,
                 pricing_budget=None):
    stages = _stage_index(catalogue.practice)
    allowed = _ready_schedules(catalogue, stages, candidates)
    search = _OrderSearch(catalogue, faithful, stages, allowed)
    return search, _ScheduleMaster(catalogue, search, cp_model, allowed, compile_check=compile_check,
                                   pricing_budget=pricing_budget)


def _solver(cp_model, workers):
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = 0
    solver.parameters.absolute_gap_limit = solver.parameters.relative_gap_limit = 0
    solver.parameters.linearization_level = 2
    solver.parameters.cp_model_probing_level = 0
    solver.parameters.symmetry_level = 0
    solver.parameters.max_presolve_iterations = 1
    return solver


def solve(catalogue: Catalogue, *, faithful=False, time_limit=None, workers: int = 1,
          incumbent: Design | None = None, relative_gap: Price = 0,
          load_law: str | None = None) -> SolveResult:
    """Stop joint search at the requested gap or time and polish the fixed installation."""
    from ortools.sat.python import cp_model

    catalogue = _with_load_law(catalogue, load_law)
    if type(workers) is not int or workers < 1:
        raise ValueError("workers must be a positive integer")
    if time_limit is not None and time_limit <= 0:
        raise ValueError("time limit must be positive")
    relative_gap = _fraction(relative_gap)
    if relative_gap < 0:
        raise ValueError("relative gap must be nonnegative")
    start = perf_counter()
    pricing_budget = None if time_limit is None else time_limit / 4
    search, master = _make_search(catalogue, faithful, cp_model, pricing_budget=pricing_budget)
    start_search = perf_counter()
    compile_seconds = start_search - start
    deadline = None if time_limit is None else start_search + time_limit
    check_deadline = deadline

    def remaining():
        if check_deadline is None:
            return None
        seconds = check_deadline - perf_counter()
        if seconds <= 0:
            raise _SearchExpired()
        return seconds

    cp = _solver(cp_model, workers)
    cp.parameters.relative_gap_limit = float(relative_gap)
    design = (None if incumbent is None else certify(
        catalogue, incumbent.schedules, incumbent.stages, incumbent.covers, faithful=faithful))
    lower_bound = Fraction()

    support_basis = (master.support_basis()
                     if sum(max(0, len(block) - 1) for block in master.switches) >= 16 else None)

    extra_compile = 0.0

    def stop_at_gap():
        if (relative_gap and design is not None
                and design.objective - lower_bound <= relative_gap * design.objective):
            raise _SearchExpired()

    def reduce_support():
        nonlocal support_basis, check_deadline, deadline, search, master, extra_compile
        stop_at_gap()
        if support_basis is None or design is None:
            return
        old_deadline = check_deadline
        if deadline is not None:
            now = perf_counter()
            check_deadline = now + max(0, (deadline - now) / 3)
        try:
            support = master.competitive_switches(
                cp_model, design.objective, remaining, workers=workers, basis=support_basis)
        finally:
            check_deadline = old_deadline
            support_basis = None
        if support is None:
            return
        if any(key not in kept for key, kept in zip(design.schedules, support, strict=True)):
            raise RuntimeError("Apex support proof excluded the certified incumbent")
        if all(len(kept) == len(block) for kept, block in zip(support, master.switches, strict=True)):
            return
        candidates = tuple(tuple(s for s, _ in block if s.key in kept)
                           for block, kept in zip(master.switches, support, strict=True))
        begin = perf_counter()
        search, master = _make_search(catalogue, faithful, cp_model, candidates,
                                      pricing_budget=pricing_budget)
        elapsed = perf_counter() - begin
        extra_compile += elapsed
        if deadline is not None:
            deadline += elapsed
            check_deadline = deadline
        master.hint(design)

    def install_price(chosen):
        active = frozenset(r for row in chosen for r in row.records)
        atoms = frozenset().union(*(row.atoms for row in chosen))
        price = catalogue.parameters.kappa * _bits(atoms) + sum(master.deployment[r] for r in active)
        return active, atoms, price

    def improve(chosen, base, cost, parents):
        nonlocal design
        objective = base + Fraction(cost, search.price_scale)
        if design is not None and objective >= design.objective:
            return
        covers = {(u, s) for s, mask in parents.items() for u in _labels(_maximal(mask, parents))}
        candidate = certify(catalogue, (row.key for row in chosen), parents, covers, faithful=faithful)
        if (candidate.objective != objective
                or candidate.order != {(u, s) for s, mask in parents.items() for u in _labels(mask)}):
            raise RuntimeError("Apex search and independent certification disagree")
        design = candidate

    def seed(chosen, active, installation):
        if not faithful:
            result = search.greedy(active, remaining)
            if result is not None:
                cost, parents = result
                improve(chosen, installation, cost, parents)
                return

        def found(cost, parents):
            improve(chosen, installation, cost, parents)

        if search.head_order is None:
            search.cyclic(active, search.infinity, remaining, seed=True, improve=found)
        else:
            search.acyclic(active, {}, search.infinity, remaining, seed=True, improve=found)

    # Try inexpensive and low-load installations before spending time on order search.
    if all(master.switches):
        _, _, conflicts, dependencies = _catalogue_data(catalogue)

        def standalone_price(row):
            return (sum(master.deployment[i] for i in row.records)
                    + catalogue.parameters.kappa * _bits(row.atoms))

        def cold(r):
            return search.cold_sizes[r] if search.logarithmic else search.practice.records[r].ticks

        def peak(row):
            return max(cold(r) for r in row.records)

        first = tuple(min((row for row, _ in block), key=standalone_price) for block in master.switches)
        quick = tuple(min((row for row, _ in block), key=lambda row: (peak(row), standalone_price(row)))
                      for block in master.switches)
        seeds = []
        for chosen in dict.fromkeys((first, quick)):
            active, atoms, installation = install_price(chosen)
            if not _fits_union(atoms, conflicts, dependencies, catalogue.parameters):
                continue
            members, full, _ = _members(search.practice, active)
            loads = {head: int(search.load_scale * max(cold(r) for r in members[head])) for head in full}
            if all(amount <= search.ceiling for amount in loads.values()):
                cost = sum(search.assessment + search.price(amount) + search.reference * max(
                    search.practice.references[r] for r in members[head])
                    for head, amount in loads.items())
                improve(chosen, installation, cost, dict.fromkeys(full, 0))
            else:
                seeds.append((chosen, active, installation))

        if incumbent is None:
            check_deadline = start_search + (5 if time_limit is None else min(5, time_limit / 4))
            tried = set()
            try:
                for chosen in _structural_installations(master.switches, first, search, remaining):
                    keys = tuple(row.key for row in chosen)
                    if keys in tried:
                        continue
                    tried.add(keys)
                    active, atoms, installation = install_price(chosen)
                    if not _fits_union(atoms, conflicts, dependencies, catalogue.parameters):
                        continue
                    previous = design
                    if faithful:
                        seed(chosen, active, installation)
                    elif (result := search.greedy(active, remaining)) is not None:
                        improve(chosen, installation, *result)
                    if design is not previous:
                        break
            except _SearchExpired:
                pass
            finally:
                check_deadline = deadline

        if design is None and seeds:
            chosen, active, installation = seeds[0]
            seed_start = start_search if faithful else perf_counter()
            seed_deadline = seed_start + (1 if time_limit is None else min(1, time_limit / 4))
            check_deadline = seed_deadline if deadline is None else min(seed_deadline, deadline)

            try:
                seed(chosen, active, installation)
            except _SearchExpired:
                pass
            finally:
                check_deadline = deadline
        if design is not None:
            master.hint(design)

    first_minimum = True
    tried_seeds = set()

    def observe(bound, assignment, *, approximate=False):
        nonlocal check_deadline, lower_bound
        lower_bound = max(lower_bound, bound)
        stop_at_gap()
        if assignment is None or (design is not None and not approximate):
            return
        chosen = tuple(row for row, _ in assignment)
        keys = tuple(row.key for row in chosen)
        if keys in tried_seeds:
            return
        tried_seeds.add(keys)
        active, _, installation = install_price(chosen)
        old_deadline = check_deadline
        if deadline is not None:
            check_deadline = min(old_deadline, perf_counter() + time_limit / 8)
        try:
            seed(chosen, active, installation)
        except _SearchExpired:
            pass
        finally:
            check_deadline = old_deadline
        stop_at_gap()
        if design is not None:
            master.hint(design)

    observer = observe if relative_gap else None

    def minimum():
        nonlocal first_minimum, check_deadline, lower_bound
        if first_minimum:
            first_minimum = False
            if design is None and deadline is not None:
                # Leave time to certify a schedule from an interrupted relaxation.
                now = perf_counter()
                check_deadline = now + max(0, (deadline - now) * 0.75)
                try:
                    return master.minimum(cp, cp_model, remaining, observer)
                except _SearchExpired as expired:
                    lower_bound = max(lower_bound, expired.lower_bound)
                    stop_at_gap()
                    assignment = expired.assignment
                finally:
                    check_deadline = deadline
                if assignment is not None:
                    chosen = tuple(row for row, _ in assignment)
                    active, _, installation = install_price(chosen)
                    seed(chosen, active, installation)
                    if design is not None:
                        master.hint(design)
                        reduce_support()
        return master.minimum(cp, cp_model, remaining, observer)

    try:
        stop_at_gap()
        if incumbent is not None and not relative_gap:
            reduce_support()
        while (value := minimum()) is not None:
            lower = Fraction(value, master.objective_scale)
            lower_bound = max(lower_bound, lower)
            stop_at_gap()
            if design is not None and lower >= design.objective:
                break
            # A rounded tie can still beat the incumbent. Price each surviving assignment exactly.
            choices = master.selected_switches(cp)
            chosen = tuple(row for row, _ in choices)
            active, atoms, installation = install_price(chosen)
            _check_link(catalogue, chosen, atoms, _bits(atoms))
            bounds = master.local_bounds(cp, search)
            exact_lower = installation + Fraction(sum(bounds.values()), search.price_scale)
            if lower > exact_lower or (master.objective_exact and lower != exact_lower):
                raise RuntimeError("Apex master and exact schedule price disagree")
            limit = search.infinity if design is None else min(
                search.infinity, ceil((design.objective - exact_lower) * search.price_scale))
            cut = None

            def found(cost, parents):
                improve(chosen, exact_lower, cost, parents)
                stop_at_gap()

            if search.head_order is None:
                search.cyclic(active, limit, remaining, improve=found)
            else:
                _, _, cut = search.acyclic(active, bounds, limit, remaining, improve=found)
            blocks = range(len(chosen)) if cut is None else sorted(master.blocks_for(cut))
            master.model.AddBoolOr(_neg(choices[b][1]) for b in blocks)
            reduce_support()
    except _SearchExpired as expired:
        lower_bound = max(lower_bound, expired.lower_bound)
        status = "FEASIBLE" if design is not None else "UNKNOWN"
        if design is not None and lower_bound >= design.objective:
            status = "OPTIMAL"
    else:
        status = "OPTIMAL" if design is not None else "INFEASIBLE"

    conditional_lower_bound = None
    if design is not None:
        if status == "OPTIMAL":
            lower_bound = conditional_lower_bound = design.objective
        else:
            design, conditional_lower_bound = _polish(
                catalogue, design, faithful=faithful, time_limit=time_limit, load_basis=search)
            if design.objective < lower_bound:
                raise RuntimeError("Apex joint bound exceeds the certified fixed-installation optimum")
            if design.objective == lower_bound:
                status = "OPTIMAL"
                conditional_lower_bound = design.objective
    elif status == "INFEASIBLE":
        lower_bound = None
    solve_seconds = perf_counter() - start_search - extra_compile
    compile_seconds += extra_compile
    proto = master.model.Proto()
    return SolveResult(status, design, compile_seconds, solve_seconds,
                       len(proto.variables), len(proto.constraints), lower_bound,
                       conditional_lower_bound)


def _low_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def brute_force(catalogue: Catalogue, *, faithful=False, max_labels=12,
                load_law: str | None = None) -> OracleResult:
    """Enumerate small orders by inserting maximal elements over prior ideals.

    The oracle reads raw tick donors and checks native readiness on each ideal.
    It works from explicit installations and has no dependency on CP-SAT or
    guarded histograms.
    """
    catalogue = _with_load_law(catalogue, load_law)
    practice = catalogue.practice
    p = catalogue.parameters
    weights, _, conflicts, dependencies = _catalogue_data(catalogue)
    best = None
    winners = set()

    groups = [tuple(schedule for schedule in block.schedules if _fits_schedule(schedule, p))
              for block in catalogue.blocks]
    for choices in product(*groups):
        atoms = frozenset().union(*(schedule.atoms for schedule in choices))
        if not _fits_union(atoms, conflicts, dependencies, p):
            continue
        active = frozenset(r for schedule in choices for r in schedule.records)
        assessments, required, full = _members(practice, active)
        labels = tuple(assessments)
        if len(labels) > max_labels:
            raise ValueError(f"oracle slice has {len(labels)} live labels, exceeding {max_labels}")
        bits = {s: 1 << j for j, s in enumerate(labels)}
        by_bit = {bit: s for s, bit in bits.items()}
        available = (1 << len(labels)) - 1
        required_mask = sum(bits[s] for s in required)
        stage_masks = defaultdict(int)
        full_bit = {}
        for s in labels:
            head = practice.stages[s].head
            if s not in required:
                stage_masks[full[head]] |= bits[s]
                full_bit[s] = bits[full[head]]
        parents = {}
        visited = set()
        amount = _raw_loads(practice, assessments, p)
        reference = {s: max(practice.references[r] for r in assessments[s]) for s in labels}
        total_bits = _bits(atoms)
        _check_link(catalogue, choices, atoms, total_bits)
        external = p.kappa * total_bits + sum(weights[r] for r in active)
        schedule_keys = tuple(row.key for row in choices)
        held = {0: frozenset()}
        loads = {}

        def load(s, mask):
            if mask not in held:
                held[mask] = frozenset(by_bit[bit] for bit in _low_bits(mask))
            if (s, mask) not in loads:
                loads[s, mask] = amount(s, held[mask])
            return loads[s, mask]

        def explore(chosen, ideals, subtotal):
            nonlocal best
            if best is not None and subtotal > best:
                return
            signature = frozenset(parents.items())
            if signature in visited:
                return
            visited.add(signature)
            if (required_mask & ~chosen == 0
                    and (not faithful or all(
                        (load(by_bit[bit], ideal) <= p.H) == (parents[bit] & ~ideal == 0)
                        for ideal in ideals for bit in _low_bits(chosen & ~ideal)
                    ))):
                covers = set()
                for bit, prior in parents.items():
                    immediate = prior
                    for predecessor in _low_bits(prior):
                        immediate &= ~parents[predecessor]
                    covers.update((by_bit[donor], by_bit[bit]) for donor in _low_bits(immediate))
                proposed = schedule_keys, frozenset(by_bit[b] for b in _low_bits(chosen)), frozenset(covers)
                if best is None or subtotal < best:
                    winners.clear()
                    best = subtotal
                if subtotal == best:
                    winners.add(proposed)
            for bit in _low_bits(available & ~chosen):
                s = by_bit[bit]
                if full_bit.get(s, 0) & chosen:
                    continue
                for prior in ideals:
                    if stage_masks[s] & chosen & ~prior:
                        continue
                    effort = load(s, prior)
                    if effort > p.H:
                        continue
                    immediate = prior
                    for donor in _low_bits(prior):
                        immediate &= ~parents[donor]
                    if any(load(s, prior ^ donor) <= effort for donor in _low_bits(immediate)):
                        continue
                    parents[bit] = prior
                    new_ideals = ideals + tuple(ideal | bit for ideal in ideals if prior & ~ideal == 0)
                    explore(chosen | bit, new_ideals,
                            subtotal + p.assessment_weight + p.order_weight * prior.bit_count()
                            + p.price(effort, reference[s]))
                    del parents[bit]

        explore(0, (0,), external)
    return OracleResult(best, frozenset(winners))


__all__ = [
    "Block", "Catalogue", "Design", "OracleResult", "Parameters", "Population",
    "Question", "Schedule", "SolveResult", "Stratum", "brute_force", "certify",
    "solve", "verify",
]
