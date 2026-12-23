"""Joint schedule selection and exact orders over a checked Apex catalogue."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import ceil, lcm, prod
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
    variables: int
    constraints: int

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

class _ScheduleMaster:
    def __init__(self, catalogue, search, cp_model):
        self.catalogue = catalogue
        self.practice = catalogue.practice
        self.parameters = catalogue.parameters
        self.model = cp_model.CpModel()
        self.boolean = _Booleans(self.model)
        self.terms = []
        self._installation()
        self.bounds = {}
        self.owners = defaultdict(set)
        for block, alternatives in enumerate(self.switches):
            for schedule, _ in alternatives:
                for record in schedule.records:
                    self.owners[search.full[self.practice.records[record].head]].add(block)
        if search.head_order is not None:
            for head in search.head_order:
                scope = search.incoming[head] | {head}
                blocks = sorted(self.blocks_for(scope))
                groups = [self.switches[b] for b in blocks]
                # shortcut: wide contexts use zero until pricing their Cartesian product is cheap
                if prod(map(len, groups)) > 1024:
                    continue
                for choices in product(*groups):
                    active = frozenset(r for row, _ in choices for r in row.records)
                    context = active & search.scope_records[head]
                    if not context & search.head_records[head]:
                        continue
                    if (head, context) not in self.bounds:
                        rows = search.rows(head, context)
                        self.bounds[head, context] = search.minimum(rows)
                    bound = self.bounds[head, context]
                    gate = self.boolean.all(switch for _, switch in choices)
                    if bound == search.infinity:
                        self.boolean.imply(gate, False)
                    else:
                        self._add_term(Fraction(bound, search.price_scale), gate, 1)
        self._objective()

    def blocks_for(self, heads):
        return set().union(*(self.owners[h] for h in heads))

    def _add_term(self, cost, variable, upper):
        if cost and variable is not False:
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
        self.deployment = deployment

    def _objective(self):
        self.objective_scale = lcm(*(cost.denominator for cost, _, _ in self.terms))
        scaled = [(int(cost * self.objective_scale), var, bound) for cost, var, bound in self.terms]
        self.objective_bits = []
        if sum(cost * max(bound, 1) for cost, _, bound in scaled) < 2**53:
            self.objective = sum(cost * var for cost, var, _ in scaled)
            self.model.Minimize(self.objective)
        else:
            # The constant is kept outside CP-SAT. Each column only sums Boolean digits and carries.
            self.objective = sum(cost for cost, var, _ in scaled if var is True)
            columns = defaultdict(list)
            for cost, var, _ in scaled:
                if var is not True:
                    for bit in _low_bits(cost):
                        columns[bit.bit_length() - 1].append(var)
            carry, upper = 0, 0
            for i in range(sum(cost for cost, var, _ in scaled if var is not True).bit_length()):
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

    def minimum(self, solver, cp_model, remaining):
        model = self.model
        digits = self.objective_bits
        if digits:
            model = model.Clone()

        def optimize():
            if (limit := remaining()) is not None:
                solver.parameters.max_time_in_seconds = limit
            status = solver.Solve(model)
            if status == cp_model.INFEASIBLE:
                return False
            if status != cp_model.OPTIMAL:
                raise RuntimeError(f"Apex CP-SAT returned {solver.StatusName(status)} without an exact proof")
            return True

        if not digits:
            return solver.Value(self.objective) if optimize() else None
        value = self.objective
        for i in reversed(range(len(digits))):
            digit = digits[i]
            model.Minimize(digit)
            if not optimize():
                if i == len(digits) - 1:
                    return None
                raise RuntimeError("proven objective prefix became infeasible")
            optimum = solver.Value(digit)
            value += optimum << i
            if i:
                model.Add(digit == optimum)
        return value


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


class _HeadRows:
    def __init__(self, search, head, active):
        self.search = search
        self.head = head
        self.active = active
        self.practice = search.practice
        self.members, _, _ = _members(self.practice, active)
        self.local = tuple(sorted((s for s in self.members if s != head and search.head_of[s] == head),
                                  key=lambda s: (len(self.members[s]), s)))
        self.foreign = sum(1 << h for h in search.incoming[head] if h != head and h in self.members)
        self.fixed = {s: search.assessment + search.reference * max(
            self.practice.references[r] for r in self.members[s]) for s in (*self.local, head)}
        self.enabled = cache(self._enabled)
        self.mask = cache(self._mask)
        self.rows = cache(self._rows)
        self.evaluate = cache(self._evaluate)

    def _enabled(self, guard):
        op, *args = self.practice.guard_expressions[guard]
        if op == "active":
            return args[0] in self.active
        if op == "subset":
            small, big = (self.active.intersection(self.practice.stages[s].members) for s in args)
            return bool(small) and small < big
        if op == "true" or op == "false":
            return op == "true"
        if op == "not":
            return not self.enabled(args[0])
        if op == "any":
            return any(map(self.enabled, args))
        if op == "all":
            return all(map(self.enabled, args))
        raise ValueError(f"unknown practice guard {op!r}")

    def _mask(self, guarded):
        mask = 0
        for stage, guard in guarded:
            if stage in self.members and self.enabled(guard):
                mask |= 1 << stage
        return mask

    def _rows(self, stage):
        rows = set()
        support = 0
        for record in self.members[stage]:
            coefficients = defaultdict(int)
            for (coverage, practice), count in self.practice.histograms[stage][record].items():
                a = self.mask(coverage)
                coefficients[a] += count * self.search.familiar
                if self.search.familiar != self.search.load_scale:
                    coefficients[a | self.mask(practice)] += count * (
                        self.search.load_scale - self.search.familiar)
            row = tuple(sorted(coefficients.items()))
            rows.add(row)
            for mask, _ in row:
                support |= mask
        return tuple(sorted(rows)), support

    def _evaluate(self, stage, held):
        rows, _ = self.rows(stage)
        return max(sum(cost for mask, cost in row if not mask & held) for row in rows)

    def load(self, stage, held):
        _, support = self.rows(stage)
        return self.evaluate(stage, support & held)

    def charge(self, stage, load):
        return self.fixed[stage] + self.search.price(load)


class _OrderSearch:
    def __init__(self, catalogue, faithful):
        self.practice = catalogue.practice
        self.faithful = faithful
        p = catalogue.parameters
        self.load_scale = lcm(p.eta.denominator, p.H.denominator, p.c.denominator)
        self.price_scale = self.load_scale * lcm(
            p.gamma.denominator, p.rho.denominator,
            p.assessment_weight.denominator, p.order_weight.denominator)
        self.familiar, self.ceiling, self.hinge = (int(x * self.load_scale) for x in (p.eta, p.H, p.c))
        self.assessment, self.pair, self.reference = (
            int(x * self.price_scale) for x in (p.assessment_weight, p.order_weight, p.rho))
        self.load_price = self.price_scale // self.load_scale
        self.overload_price = int(p.gamma * self.load_price)
        self.full = {s.head: label for label, s in self.practice.stages.items() if s.full}
        self.head_of = {label: self.full[s.head] for label, s in self.practice.stages.items()}
        self.head_records = {h: frozenset(self.practice.stages[h].members) for h in self.full.values()}
        self.incoming = {
            h: {self.full[call.head] for r in records for call in self.practice.records[r].invocations
                if call.head in self.full}
            for h, records in self.head_records.items()
        }
        self.scope_records = {h: frozenset().union(*(self.head_records[u] for u in incoming | {h}))
                              for h, incoming in self.incoming.items()}
        self.head_order = self._topological_order()
        size = len(self.head_of)
        self.infinity = 1 + size * (self.assessment + self.pair * size + self.price(self.ceiling)
                                     + self.reference * max(self.practice.references.values(), default=0))
        self.rows = cache(lambda head, active: _HeadRows(self, head, active))
        self.extend = cache(self._extend)
        self.accepted_cones = set()

    def _topological_order(self):
        pending = set(self.incoming)
        order = []
        while pending:
            head = next((h for h in sorted(pending) if not self.incoming[h] & pending), None)
            if head is None:
                return None
            pending.remove(head)
            order.append(head)
        return tuple(order)

    def price(self, load):
        return self.load_price * load + self.overload_price * max(0, load - self.hinge)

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

    def minimum(self, rows):
        best = self.infinity
        for cost, _ in self.lists(rows, lambda: best - 1, lambda: None):
            best = cost
        return best

    def _ideals(self, rows, stage, parents, donors, own, *, shortcut=False):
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

    def _extend(self, rows, boundary, proper):
        parents = dict(boundary)
        answers = []
        stages = (*proper, rows.head)
        own = sum(1 << s for s in proper)

        def visit(index, donors, cost, added):
            if index == len(stages):
                answers.append((cost, added))
                return
            s = stages[index]
            for ideal, load in self._ideals(rows, s, parents, donors, own if s == rows.head else 0,
                                            shortcut=self.faithful):
                parents[s] = ideal
                visit(index + 1, donors | (1 << s),
                      cost + rows.charge(s, load) + self.pair * ideal.bit_count(),
                      (*added, (s, ideal)))
                del parents[s]

        # Ancestors are included in the boundary. Only incoming heads can be direct donors here.
        donors = sum(1 << s for s in parents if self.head_of[s] in self.incoming[rows.head])
        visit(0, donors, 0, ())
        return tuple(sorted(answers))

    def _acyclic(self, contexts, bounds, heads, limit, check, *, feasibility=False):
        incoming = {h: self.incoming[h] & heads for h in heads}
        sinks = heads - set().union(*incoming.values())
        visited = {}
        winner = None

        def visit(pending, parents, cost):
            nonlocal limit, winner
            check()
            if cost >= limit:
                return False
            if not pending:
                limit, winner = cost, parents
                return feasibility
            future_donors = set().union(*(incoming[h] for h in pending))
            signature = (pending, _boundary(parents, sum(
                1 << s for s in parents if self.head_of[s] in future_donors)))
            if visited.get(signature, self.infinity) <= cost:
                return False
            visited[signature] = cost
            ready = (h for h in pending if not incoming[h] & pending)
            head = min(ready, key=lambda h: (h not in sinks, h))
            rows, bound = contexts[head], bounds[head]
            boundary = _boundary(parents, sum(1 << s for s in parents if self.head_of[s] in incoming[head]))
            rest = pending - {head}
            band = limit - cost - 1 if self.faithful else min(limit - cost - 1, 100 * self.price_scale)
            previous = -1
            while band > previous:
                choices = []
                for _, proper in self.lists(rows, lambda: bound + band, check):
                    for actual, additions in self.extend(rows, boundary, proper):
                        delta = actual - bound
                        if delta < 0:
                            raise RuntimeError("Apex local bound exceeds its exact extension")
                        if previous < delta <= band:
                            choices.append((delta, additions))
                if head in sinks and choices:
                    choices = [min(choices)]
                for delta, additions in sorted(choices):
                    if cost + delta >= limit:
                        break
                    if visit(rest, parents | dict(additions), cost + delta):
                        return True
                if head in sinks and choices:
                    break
                previous, band = band, min(limit - cost - 1, 2 * max(1, band))
            return False

        visit(heads, {}, 0)
        return limit, winner

    def acyclic(self, active, local_bounds, limit, check):
        contexts = {h: self.rows(h, active & self.scope_records[h]) for h in self.head_order
                    if self.head_records[h] & active}
        bounds = {h: local_bounds.get((h, rows.active), 0) for h, rows in contexts.items()}
        if self.faithful:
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
        cost, witness = self._acyclic(contexts, bounds, frozenset(contexts), limit, check)
        return cost, witness, None

    def cyclic(self, active, limit, check):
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
                return
            for s in _labels(pending):
                h = self.head_of[s]
                if s == h and own[h] & pending:
                    continue
                row = rows[h]
                for ideal, load in self._ideals(row, s, parents, held, own[h] if s == h else 0):
                    parents[s] = ideal
                    bit = 1 << s
                    visit(pending ^ bit, held | bit, own,
                          cost + row.charge(s, load) + self.pair * ideal.bit_count(),
                          fixed_remaining - row.fixed[s])
                    del parents[s]

        selection = optional
        while True:
            check()
            own = dict.fromkeys(required, 0)
            for s in _labels(selection):
                own[self.head_of[s]] |= 1 << s
            chosen = full | selection
            fixed = sum(rows[self.head_of[s]].fixed[s] for s in _labels(chosen))
            visited = set()
            visit(chosen, 0, own, 0, fixed)
            if not selection:
                break
            selection = (selection - 1) & optional
        return limit, winner


def solve(catalogue: Catalogue, *, faithful=False, time_limit=None, workers: int = 1) -> SolveResult:
    """Prove the optimum or infeasibility over the checked catalogue."""
    from ortools.sat.python import cp_model

    if type(workers) is not int or workers < 1:
        raise ValueError("workers must be a positive integer")
    if time_limit is not None and time_limit <= 0:
        raise ValueError("time limit must be positive")
    start = perf_counter()
    search = _OrderSearch(catalogue, faithful)
    master = _ScheduleMaster(catalogue, search, cp_model)
    start_search = perf_counter()
    compile_seconds = start_search - start
    deadline = None if time_limit is None else start_search + time_limit

    def remaining():
        if deadline is not None:
            seconds = deadline - perf_counter()
            if seconds <= 0:
                raise RuntimeError("Apex search exhausted its time limit without an exact proof")
            return seconds
        return None

    cp = cp_model.CpSolver()
    cp.parameters.num_search_workers = workers
    cp.parameters.random_seed = 0
    cp.parameters.absolute_gap_limit = cp.parameters.relative_gap_limit = 0
    objective = None
    winner = None
    while (value := master.minimum(cp, cp_model, remaining)) is not None:
        lower = Fraction(value, master.objective_scale)
        if objective is not None and lower >= objective:
            break
        chosen = tuple(next((row, var) for row, var in block if cp.Value(var)) for block in master.switches)
        active = frozenset(r for row, _ in chosen for r in row.records)
        atoms = frozenset().union(*(row.atoms for row, _ in chosen))
        bits = _bits(atoms)
        _check_link(catalogue, tuple(row for row, _ in chosen), atoms, bits)
        installation = catalogue.parameters.kappa * bits + sum(master.deployment[r] for r in active)
        local = sum(master.bounds.get((h, active & scope), 0) for h, scope in search.scope_records.items())
        if lower != installation + Fraction(local, search.price_scale):
            raise RuntimeError("Apex master and exact schedule price disagree")
        limit = search.infinity if objective is None else min(
            search.infinity, ceil((objective - lower) * search.price_scale))
        cut = None
        if search.head_order is None:
            cost, parents = search.cyclic(active, limit, remaining)
        else:
            cost, parents, cut = search.acyclic(active, master.bounds, limit, remaining)
        if parents is not None:
            objective = lower + Fraction(cost, search.price_scale)
            winner = tuple(row.key for row, _ in chosen), parents
        blocks = range(len(chosen)) if cut is None else sorted(master.blocks_for(cut))
        master.model.AddBoolOr(_neg(chosen[b][1]) for b in blocks)

    solve_seconds = perf_counter() - start_search
    proto = master.model.Proto()
    dimensions = len(proto.variables), len(proto.constraints)
    if winner is None:
        return SolveResult("INFEASIBLE", None, compile_seconds, solve_seconds, *dimensions)
    keys, parents = winner
    covers = {(u, s) for s, mask in parents.items() for u in _labels(_maximal(mask, parents))}
    design = certify(catalogue, keys, parents, covers, faithful=faithful)
    if (design.objective != objective
            or design.order != {(u, s) for s, mask in parents.items() for u in _labels(mask)}):
        raise RuntimeError("Apex search and independent certification disagree")
    verify(catalogue, design, faithful=faithful)
    return SolveResult("OPTIMAL", design, compile_seconds, solve_seconds, *dimensions)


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
