"""Joint schedule selection and exact orders over a checked Apex catalogue."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import ceil, lcm
from time import perf_counter
from types import MappingProxyType
from typing import TYPE_CHECKING, Callable, Hashable, Mapping

if TYPE_CHECKING:
    from .linkage import Atom, LinkedImage
    from .practice import FrozenPractice

Price = int | Fraction
Edge = tuple[int, int]
CAPACITIES = (16384, 256, 65535, 65535)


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

    def __post_init__(self):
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
        load = _raw_loads(self.practice, self.active_records, self.assessments, self.parameters.eta)
        return load(stage, held)

    def lesson_price(self, stage: int, mastered) -> Fraction:
        return self.parameters.price(self.novelty(stage, mastered), self.references[stage])


@dataclass(frozen=True, slots=True)
class SolveResult:
    status: str
    design: Design | None
    compile_seconds: float
    solve_seconds: float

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


def _raw_loads(practice, active, assessments, eta):
    cache = {}

    def load(stage, held):
        maximum = 0
        for record in assessments[stage]:
            key = stage, record
            if key not in cache:
                cache[key] = practice.raw_donors(stage, record, active, labels=assessments)
            ticks = cache[key]
            if len(ticks) != practice.records[record].ticks:
                raise ValueError("the raw donor decoder must account for every charged tick")
            amount = sum(
                eta.numerator if not keys.isdisjoint(held) else eta.denominator
                for coverage, keys in ticks if coverage.isdisjoint(held)
            )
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


def certify(catalogue: Catalogue, schedules, stages, covers, *, faithful=False) -> Design:
    """Certify a proposed Hasse graph and price it from the unaggregated traces."""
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
    load = _raw_loads(practice, active, assessments, parameters.eta)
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


def verify(catalogue: Catalogue, design: Design, *, faithful=False) -> None:
    """Independently check linkage, order, every marginal and every exact price."""
    expected = certify(catalogue, design.schedules, design.stages, design.covers, faithful=faithful)
    if design != expected:
        raise ValueError("solution certificate disagrees with independent trace evaluation")


def _literal_index(literal):
    return literal.Index() if type(literal) is not bool else "true" if literal else "false"


def _neg(literal):
    return not literal if type(literal) is bool else literal.Not()


class _Booleans:
    """Reified Boolean expressions with constant folding and shared gates."""

    def __init__(self, model):
        self.model = model
        self.disjunctions = {}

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
            for pin in pins.values():
                self.model.AddImplication(pin, out)
        return self.disjunctions[signature]

    def all(self, values):
        return _neg(self.any(_neg(value) for value in values))

    def imply(self, premise, conclusion):
        if premise is not False and conclusion is not True:
            self.model.AddBoolOr((_neg(premise), conclusion))

    def equal(self, left, right):
        self.imply(left, right)
        self.imply(right, left)


class _OrderModel:
    def __init__(self, catalogue, faithful, cp_model):
        self.catalogue = catalogue
        self.practice = catalogue.practice
        self.parameters = catalogue.parameters
        self.model = cp_model.CpModel()
        self.boolean = _Booleans(self.model)
        self.terms = []
        self.membership_groups = {}
        self.subset = {}
        self.guards = {}
        self.row_costs = {}
        self.maxima = {}
        parameters = self.parameters
        self.scale = lcm(parameters.eta.denominator, parameters.H.denominator,
                         parameters.c.denominator)
        self.tick_max = self.scale * max((record.ticks for record in self.practice.records.values()),
                                        default=0)
        self.ceiling = int(parameters.H * self.scale)
        self.hinge = int(parameters.c * self.scale)
        self.familiar = int(parameters.eta * self.scale)
        if max(self.tick_max, self.ceiling, self.hinge, self.scale) >= 2**61:
            raise ValueError("scaled acquisition loads exceed CP-SAT's safe integer range")
        self._installation()
        self._stages()
        incoming = self._histograms()
        self._order(incoming)
        self._rehearsal(incoming, faithful)
        self._objective()

    def _add_term(self, cost, variable, upper):
        if cost and not (type(variable) in (bool, int) and variable == 0):
            self.terms.append((Fraction(cost), variable, upper))

    def _installation(self):
        deployment, atoms, conflicts, dependencies = _catalogue_data(self.catalogue)
        record_sources = defaultdict(list)
        forced_records = set()
        atom_sources = defaultdict(list)
        forced_atoms = set()
        self.switches = []
        for block in self.catalogue.blocks:
            valid = [row for row in block.schedules if _fits_schedule(row, self.parameters)]
            if not valid:
                self.model.AddBoolOr([])
            switches = [(row, True if len(valid) == 1 else self.model.NewBoolVar(""))
                        for row in valid]
            if len(valid) > 1:
                self.model.AddExactlyOne(var for _, var in switches)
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

    def _union(self, records):
        signature = frozenset(records)
        if signature not in self.membership_groups:
            self.membership_groups[signature] = self.boolean.any(self.active[r] for r in signature)
        return self.membership_groups[signature]

    def _stages(self):
        stages = self.practice.stages
        self.potential = {s: frozenset(r for r in stage.members if self.active[r] is not False)
                          for s, stage in stages.items()}
        self.present = {s: self._union(rows) for s, rows in self.potential.items()}
        self.full = {stage.head: s for s, stage in stages.items() if stage.full}
        by_head = defaultdict(list)
        self.selected = {}
        for s in sorted(stages, key=lambda key: not stages[key].full):
            stage = stages[s]
            if stage.full:
                self.selected[s] = self.present[s]
            else:
                rows = self.potential[s]
                eligible = self.boolean.all((
                    self.present[s], *(self._union(rows ^ self.potential[p])
                                       for p in by_head[stage.head])
                ))
                self.selected[s] = (False if eligible is False else self.model.NewBoolVar(""))
                self.boolean.imply(self.selected[s], eligible)
            by_head[stage.head].append(s)
            self._add_term(self.parameters.assessment_weight, self.selected[s], 1)

    def _strict_subset(self, donor, target):
        key = donor, target
        if key not in self.subset:
            left, right = self.potential[donor], self.potential[target]
            self.subset[key] = self.boolean.all((
                self.present[donor], _neg(self._union(left - right)), self._union(right - left)
            ))
        return self.subset[key]

    def _guard(self, index):
        if index not in self.guards:
            op, *args = self.practice.guard_expressions[index]
            if op == "active":
                value = self.active[args[0]]
            elif op == "subset":
                value = self._strict_subset(*args)
            elif op == "true":
                value = True
            elif op == "false":
                value = False
            elif op == "not":
                value = _neg(self._guard(args[0]))
            elif op in ("any", "all"):
                operator = self.boolean.any if op == "any" else self.boolean.all
                value = operator(self._guard(child) for child in args)
            else:
                raise ValueError(f"unknown practice guard {op!r}")
            self.guards[index] = value
        return self.guards[index]

    def _histograms(self):
        self.histograms = {}
        incoming = {}
        for s in self.practice.stages:
            candidate_rows = self.practice.histograms.get(s, {})
            rows = defaultdict(list)
            candidates = set()
            if self.selected[s] is not False:
                for record in self.potential[s]:
                    histogram = defaultdict(int)
                    for (covers, keys), count in candidate_rows[record].items():
                        maps = tuple(
                            tuple((donor, guard) for donor, guard in mapping
                                  if self.selected[donor] is not False and self._guard(guard) is not False)
                            for mapping in (covers, keys if self.familiar < self.scale else ())
                        )
                        for mapping in maps:
                            candidates.update(d for d, _ in mapping)
                        histogram[maps] += count
                    normalized = tuple(sorted(histogram.items()))
                    rows[normalized].append(record)
            self.histograms[s] = tuple((classes, self._union(records))
                                       for classes, records in rows.items())
            incoming[s] = candidates - {s}
        return incoming

    def _order(self, incoming):
        self.covers = {(u, s): self.model.NewBoolVar("") for s, tails in incoming.items()
                       for u in sorted(tails)}
        rank = {s: self.model.NewIntVar(0, len(self.selected) - 1, "") for s in self.selected
                if self.selected[s] is not False}
        for (u, s), edge in self.covers.items():
            self.boolean.imply(edge, self.selected[u])
            self.boolean.imply(edge, self.selected[s])
            self.model.Add(rank[u] < rank[s]).OnlyEnforceIf(edge)

        possible = {}
        self.order = {}
        for s, tails in incoming.items():
            reached = set(tails)
            pending = list(tails)
            while pending:
                u = pending.pop()
                added = incoming[u] - reached
                reached.update(added)
                pending.extend(added)
            possible[s] = reached - {s}
            for u in sorted(possible[s]):
                self.order[u, s] = self.model.NewBoolVar("")
        for s, tails in possible.items():
            for u in sorted(tails):
                edge = self.covers.get((u, s), False)
                bypass = self.boolean.any(
                    self.boolean.all((self.order[u, j], self.covers[j, s]))
                    for j in sorted(incoming[s]) if (u, j) in self.order
                )
                prior = self.order[u, s]
                self.boolean.equal(prior, self.boolean.any((edge, bypass)))
                self.boolean.imply(edge, _neg(bypass))
                self._add_term(self.parameters.order_weight, prior, 1)
        for s, stage in self.practice.stages.items():
            if not stage.full:
                self.boolean.imply(self.selected[s], self.order.get((s, self.full[stage.head]), False))

    def _gate(self, expression, enabled, upper):
        if enabled is True:
            return expression
        if enabled is False or type(expression) is int and expression == 0:
            return 0
        if type(expression) is int:
            return expression * enabled
        out = self.model.NewIntVar(0, upper, "")
        self.model.Add(out == expression).OnlyEnforceIf(enabled)
        self.model.Add(out == 0).OnlyEnforceIf(enabled.Not())
        return out

    def _row(self, classes, held):
        weighted = defaultdict(int)
        for (covered, practiced), weight in classes:
            coverage = self.boolean.any(
                self.boolean.all((held.get(label, False), self._guard(guard)))
                for label, guard in covered
            )
            if coverage is True:
                continue
            key_hit = self.boolean.any(
                self.boolean.all((held.get(label, False), self._guard(guard)))
                for label, guard in practiced
            )
            familiar = self.boolean.all((key_hit, _neg(coverage)))
            weighted[_literal_index(_neg(coverage)), _literal_index(familiar)] += weight

        signature = tuple(sorted(weighted.items(), key=repr))
        if signature not in self.row_costs:
            def literal(index):
                if type(index) is str:
                    return int(index == "true")
                if index >= 0:
                    return self.model.GetBoolVarFromProtoIndex(index)
                return self.model.GetBoolVarFromProtoIndex(-index - 1).Not()

            self.row_costs[signature] = sum(
                weight * (self.scale * literal(uncovered) - (self.scale - self.familiar) * literal(familiar))
                for (uncovered, familiar), weight in signature
            )
        return self.row_costs[signature]

    def _max(self, expressions, upper):
        nonconstant = [x for x in expressions if type(x) is not int]
        constant = max((x for x in expressions if type(x) is int), default=0)
        if not nonconstant:
            return constant
        if len(nonconstant) == 1 and not constant:
            return nonconstant[0]
        out = self.model.NewIntVar(0, upper, "")
        self.model.AddMaxEquality(out, (*nonconstant, constant))
        return out

    def _load(self, s, held):
        key = s, tuple((donor, _literal_index(var)) for donor, var in sorted(held.items()) if var is not False)
        if key not in self.maxima:
            self.maxima[key] = self._max([
                self._gate(self._row(classes, held), live, self.tick_max)
                for classes, live in self.histograms[s]
            ], self.tick_max)
        return self.maxima[key]

    def _rehearsal(self, incoming, faithful):
        p = self.parameters
        self.loads = {}
        self.references = {}
        for s, selected in self.selected.items():
            ancestors = {u: var for (u, head), var in self.order.items() if head == s}
            load = self.loads[s] = self._load(s, ancestors)
            self.model.Add(load <= self.ceiling).OnlyEnforceIf(selected)
            by_reference = defaultdict(list)
            for record in self.potential[s]:
                by_reference[self.practice.references[record]].append(record)
            reference = self.references[s] = self._max([
                ticks * self._union(records) for ticks, records in by_reference.items()
            ], max(by_reference, default=0))
            self._add_term(p.rho, self._gate(reference, selected, max(by_reference, default=0)),
                           max(by_reference, default=0))
            self._add_term(Fraction(1, self.scale), self._gate(load, selected, self.tick_max), self.tick_max)
            if p.gamma:
                if type(load) is int:
                    overload = max(0, load - self.hinge)
                else:
                    overload = self.model.NewIntVar(0, self.tick_max, "")
                    self.model.AddMaxEquality(overload, (load - self.hinge, 0))
                self._add_term(p.gamma / self.scale, self._gate(overload, selected, self.tick_max), self.tick_max)
            for u in sorted(incoming[s]):
                edge = self.covers[u, s]
                withheld = self._load(s, {v: var for v, var in ancestors.items() if v != u})
                self.model.Add(withheld >= load + 1).OnlyEnforceIf(edge)
                if faithful:
                    avoid = {v: self.boolean.all((self.selected[v], _neg(self.order.get((u, v), False))))
                             for v in set(ancestors) | incoming[s] if v != u}
                    # Donors need not be possible ancestors of this target after a
                    # particular selection, but are usable in the avoiding ideal.
                    forbidden = self._load(s, avoid)
                    self.model.Add(forbidden >= self.ceiling + 1).OnlyEnforceIf(edge)

    def _objective(self):
        self.objective_scale = lcm(*(cost.denominator for cost, _, _ in self.terms))
        scaled = [(int(cost * self.objective_scale), var, bound) for cost, var, bound in self.terms]
        if sum(cost * max(bound, 1) for cost, _, bound in scaled) >= 2**53:
            raise ValueError("scaled objective exceeds the exact integer range of CP-SAT")
        self.objective = sum(cost * var for cost, var, _ in scaled)
        self.model.Minimize(self.objective)
        if error := self.model.Validate():
            raise ValueError(f"invalid Apex CP-SAT model: {error}")


def solve(catalogue: Catalogue, *, faithful=False, time_limit=None) -> SolveResult:
    """Return an independently checked optimum or a proved infeasibility."""
    from ortools.sat.python import cp_model

    start = perf_counter()
    compiled = _OrderModel(catalogue, faithful, cp_model)
    compile_seconds = perf_counter() - start
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 0
    if time_limit is not None:
        if time_limit <= 0:
            raise ValueError("time limit must be positive")
        solver.parameters.max_time_in_seconds = time_limit
    start = perf_counter()
    status = solver.Solve(compiled.model)
    solve_seconds = perf_counter() - start
    name = solver.StatusName(status)
    if status == cp_model.INFEASIBLE:
        return SolveResult(name, None, compile_seconds, solve_seconds)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(f"Apex CP-SAT returned {name} without proving an exact result")

    schedules = tuple(next(row.key for row, switch in block if solver.Value(switch))
                      for block in compiled.switches)
    selected = frozenset(s for s, var in compiled.selected.items() if solver.Value(var))
    covers = frozenset(edge for edge, var in compiled.covers.items() if solver.Value(var))
    design = certify(catalogue, schedules, selected, covers, faithful=faithful)
    solver_order = frozenset(edge for edge, var in compiled.order.items() if solver.Value(var))
    if (design.order != solver_order or design.bits != solver.Value(compiled.bit_total)
            or design.objective != Fraction(solver.Value(compiled.objective), compiled.objective_scale)
            or design.objective != Fraction(ceil(solver.BestObjectiveBound() - 1e-9), compiled.objective_scale)
            or any(design.references[s] != solver.Value(compiled.references[s]) for s in selected)
            or any(design.loads[s] != Fraction(solver.Value(compiled.loads[s]), compiled.scale)
                   for s in selected)):
        raise RuntimeError("CP-SAT and the independent verification disagree")
    return SolveResult(name, design, compile_seconds, solve_seconds)


def _low_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def brute_force(catalogue: Catalogue, *, faithful=False, max_labels=12) -> OracleResult:
    """Enumerate small orders by inserting maximal elements over prior ideals.

    The oracle reads raw tick donors and checks native readiness on each ideal.
    It works from explicit installations and has no dependency on CP-SAT or
    guarded histograms.
    """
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
        amount = _raw_loads(practice, active, assessments, p.eta)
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
