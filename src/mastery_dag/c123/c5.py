"""C5 schedule-indexed optimization and the C2 arithmetic reference catalogue."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from math import ceil, lcm
from time import perf_counter
from typing import Iterable, Mapping

from . import c1, c2, c3a

__all__ = [
    "ArithmeticProfile", "Catalogue", "Design", "OracleResult", "Overload",
    "ReplayProfile", "Schedule", "SolveResult", "arithmetic_catalogue",
    "arithmetic_profile", "brute_force_orders", "scale_catalogue",
    "solve_mastery_dag", "synthetic_catalogue",
]

Price = int | Fraction
Pair = tuple[str, str]


def _rational(value: Price) -> bool:
    return type(value) in (int, Fraction)


@dataclass(frozen=True)
class Schedule:
    """One affordable precompiled strategy for a complete head workload."""

    head: str
    support: frozenset[str]
    atoms: frozenset[str]
    price: Price
    variant: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "support", frozenset(self.support))
        object.__setattr__(self, "atoms", frozenset(self.atoms))
        if not _rational(self.price) or self.price <= 0:
            raise ValueError("schedule prices must be positive rationals")


@dataclass(frozen=True)
class Overload:
    """Strictly increasing convex rehearsal price, with the cheapest row as reference."""

    beta: Price
    c0: Price
    gamma: Price

    def __post_init__(self) -> None:
        if (not all(map(_rational, (self.beta, self.c0, self.gamma)))
                or not 0 <= self.beta <= 1 or self.c0 <= 0 or self.gamma < 0):
            raise ValueError("overload requires rational 0 <= beta <= 1, c0 > 0, gamma >= 0")

    def price(self, raw: Price, reference: Price) -> Price:
        return (self.beta * reference + raw - reference
                + self.gamma * max(0, raw - max(self.c0, reference)))


@dataclass(frozen=True)
class Catalogue:
    """Retained schedules and physical atom incidences after per-run C2 filtering."""

    skills: tuple[str, ...]
    terminals: tuple[str, ...]
    atom_bits: Mapping[str, int]
    rehearsals: tuple[Schedule, ...]
    deployments: tuple[Schedule, ...]
    budget: int
    mandatory_atoms: Mapping[str, frozenset[str]] = field(default_factory=dict)
    incompatible: tuple[Pair, ...] = ()
    skill_weight: Price = 1
    order_weight: Price = 1
    terminal_weights: Mapping[str, Price] = field(default_factory=dict)
    overloads: Mapping[str, Overload] = field(default_factory=dict)

    def __post_init__(self) -> None:
        for name in ("skills", "terminals", "rehearsals", "deployments", "incompatible"):
            object.__setattr__(self, name, tuple(getattr(self, name)))
        for name in ("atom_bits", "terminal_weights", "overloads"):
            object.__setattr__(self, name, dict(getattr(self, name)))
        object.__setattr__(self, "mandatory_atoms", {
            head: frozenset(atoms) for head, atoms in self.mandatory_atoms.items()
        })
        skills, terminals, atoms = set(self.skills), set(self.terminals), set(self.atom_bits)
        if (len(skills) != len(self.skills) or len(terminals) != len(self.terminals)
                or skills & terminals):
            raise ValueError("head names must be distinct")
        if (type(self.budget) is not int or self.budget < 0
                or any(type(bits) is not int or bits <= 0 for bits in self.atom_bits.values())):
            raise ValueError("bit charges must be positive integers and budget nonnegative")
        weights = (self.skill_weight, self.order_weight, *self.terminal_weights.values())
        if any(not _rational(weight) or weight <= 0 for weight in weights):
            raise ValueError("objective weights must be positive rationals")
        if not (self.mandatory_atoms.keys() <= skills and self.overloads.keys() <= skills
                and self.terminal_weights.keys() <= terminals):
            raise ValueError("head parameters refer to an unknown head")
        if any(not required <= atoms for required in self.mandatory_atoms.values()):
            raise ValueError("mandatory footprint uses an unknown atom")
        if any(a == b or a not in atoms or b not in atoms for a, b in self.incompatible):
            raise ValueError("incompatibility requires distinct known atoms")
        for rows, heads in ((self.rehearsals, skills), (self.deployments, terminals)):
            for row in rows:
                if (row.head not in heads or row.head in row.support
                        or not row.support <= skills or not row.atoms <= atoms):
                    raise ValueError(f"invalid schedule incidence for {row.head}")


@dataclass(frozen=True)
class Design:
    skills: frozenset[str]
    atoms: frozenset[str]
    order: frozenset[Pair]
    covers: frozenset[Pair]
    objective: Fraction
    bits: int
    rehearsals: Mapping[str, Schedule]
    deployments: Mapping[str, Schedule]


@dataclass(frozen=True)
class SolveResult:
    status: str
    design: Design | None
    bound: Fraction | None
    solve_seconds: float
    compile_seconds: float


@dataclass(frozen=True)
class OracleResult:
    objective: Fraction | None
    minimizers: frozenset[tuple[frozenset[str], frozenset[Pair], frozenset[str]]]


def _group(heads: Iterable[str], rows: Iterable[Schedule]) -> dict[str, list[Schedule]]:
    groups: dict[str, list[Schedule]] = {head: [] for head in heads}
    for row in rows:
        groups[row.head].append(row)
    return groups


def _rehearsal_prices(catalogue: Catalogue, groups: Mapping[str, list[Schedule]]):
    prices = {}
    for head, rows in groups.items():
        if head in catalogue.overloads and rows:
            reference = min(row.price for row in rows)
            prices.update((row, catalogue.overloads[head].price(row.price, reference)) for row in rows)
        else:
            prices.update((row, row.price) for row in rows)
    return prices


def _predecessors(supports: Mapping[str, Iterable[str]]) -> dict[str, frozenset[str]]:
    ancestors = {}
    for head, parents in supports.items():
        reached = set()
        pending = list(parents)
        while pending:
            node = pending.pop()
            if node not in reached:
                reached.add(node)
                pending.extend(supports[node])
        ancestors[head] = frozenset(reached)
    return ancestors


def _covers(ancestors: Mapping[str, frozenset[str]]) -> frozenset[Pair]:
    return frozenset(
        (parent, head)
        for head, earlier in ancestors.items()
        for parent in earlier.difference(*(ancestors[node] for node in earlier))
    )


def _reachable(groups: Mapping[str, list[Schedule]], atoms: frozenset[str], away: str):
    reached: set[str] = set()
    while True:
        enabled = {
            head for head in groups if head != away and head not in reached
            and any(row.atoms <= atoms and row.support <= reached for row in groups[head])
        }
        if not enabled:
            return reached
        reached.update(enabled)


def _decode(catalogue, rehearsals, deployments, atoms, *, faithful, certify_optimal):
    all_groups = _group(rehearsals, (row for row in catalogue.rehearsals if row.head in rehearsals))
    prices = _rehearsal_prices(catalogue, all_groups)
    while True:
        earlier = _predecessors({head: row.support for head, row in rehearsals.items()})
        if any(head in earlier[head] for head in earlier):
            raise RuntimeError("solver selected cyclic rehearsal calls")
        covers = _covers(earlier)
        changed = False
        for head, row in rehearsals.items():
            parents = {u for u, t in covers if t == head}
            available = [
                alt for alt in all_groups[head] if alt.atoms <= atoms and alt.support <= earlier[head]
            ]
            best = min(available, key=lambda alt: (alt.price, len(alt.support & parents)))
            if best.price < row.price or not parents <= best.support:
                if certify_optimal:
                    raise RuntimeError(f"optimal solution failed minimization or strict help for {head}")
                rehearsals[head] = best
                changed = True
        if not changed:
            break
    for head, rows in _group(catalogue.terminals, catalogue.deployments).items():
        best = min(
            (row for row in rows if row.atoms <= atoms and row.support <= rehearsals.keys()),
            key=lambda row: row.price,
        )
        if certify_optimal and best.price < deployments[head].price:
            raise RuntimeError(f"optimal solution failed terminal minimization for {head}")
        deployments[head] = best

    skills = frozenset(rehearsals)
    for tail, head in covers:
        price = rehearsals[head].price
        if any(row.atoms <= atoms and row.support <= earlier[head] - {tail} and row.price <= price
               for row in all_groups[head]):
            raise RuntimeError(f"decoded cover {tail} -> {head} failed strict help")
    if faithful:
        for tail in skills:
            reachable = _reachable(all_groups, atoms, tail)
            if any(tail in earlier[head] for head in reachable):
                raise RuntimeError(f"decoded order failed non-reachability without {tail}")

    atoms = frozenset().union(
        *(catalogue.mandatory_atoms.get(head, ()) for head in skills),
        *(row.atoms for row in (*rehearsals.values(), *deployments.values())),
    )
    order = frozenset((tail, head) for head, ancestors in earlier.items() for tail in ancestors)
    objective = (catalogue.skill_weight * len(skills) + catalogue.order_weight * len(order)
                 + sum(prices[row] for row in rehearsals.values())
                 + sum(catalogue.terminal_weights.get(head, 1) * row.price
                       for head, row in deployments.items()))
    bits = sum(catalogue.atom_bits[atom] for atom in atoms)
    return Design(skills, atoms, order, covers, Fraction(objective), bits, rehearsals, deployments)


def solve_mastery_dag(
    catalogue: Catalogue, *, faithful: bool = False, time_limit: float | None = None,
) -> SolveResult:
    """Compile the polynomial row model and decode its strict-order certificate."""
    from ortools.sat.python import cp_model

    start = perf_counter()
    model = cp_model.CpModel()
    r_groups = _group(catalogue.skills, catalogue.rehearsals)
    f_groups = _group(catalogue.terminals, catalogue.deployments)
    prices = _rehearsal_prices(catalogue, r_groups)
    x = {s: model.NewBoolVar(f"x:{s}") for s in catalogue.skills}
    b = {k: model.NewBoolVar(f"b:{k}") for k in catalogue.atom_bits}
    possible = _predecessors({
        head: frozenset().union(*(row.support for row in rows)) for head, rows in r_groups.items()
    })
    y = {
        (u, t): model.NewBoolVar(f"y:{u}:{t}")
        for t in catalogue.skills for u in sorted(possible[t] - {t})
    }
    terms = [(catalogue.skill_weight, var) for var in x.values()]
    terms.extend((catalogue.order_weight, var) for var in y.values())
    total_bits = sum(catalogue.atom_bits.values())
    if total_bits >= 2**62:
        raise ValueError("bit cap expression exceeds the safe CP-SAT integer range")
    model.Add(sum(catalogue.atom_bits[k] * var for k, var in b.items())
              <= min(catalogue.budget, total_bits))
    for a, k in catalogue.incompatible:
        model.AddBoolOr(b[a].Not(), b[k].Not())
    for head, atoms in catalogue.mandatory_atoms.items():
        for atom in sorted(atoms):
            model.AddImplication(x[head], b[atom])

    by_section = []
    for groups, rehearsal in ((r_groups, True), (f_groups, False)):
        selected = []
        for head, rows in groups.items():
            switches = []
            for i, row in enumerate(rows):
                z = model.NewBoolVar(f"z:{head}:{i}")
                selected.append((row, z))
                switches.append(z)
                price = prices[row] if rehearsal else catalogue.terminal_weights.get(head, 1) * row.price
                terms.append((price, z))
                for atom in sorted(row.atoms):
                    model.AddImplication(z, b[atom])
                for u in sorted(row.support):
                    model.AddImplication(z, x[u])
                    if rehearsal:
                        model.AddImplication(z, y[u, head])
                        for i in sorted(possible[u] - {u}):
                            clause = [z.Not(), y[i, u].Not()]
                            if i != head:
                                clause.append(y[i, head])
                            model.AddBoolOr(clause)
            model.Add(sum(switches) == (x[head] if rehearsal else 1))
        by_section.append(selected)

    if faithful:
        d = {
            (u, t): model.NewBoolVar(f"d:{u}:{t}")
            for u in catalogue.skills for t in catalogue.skills if u != t
        }
        for (u, t), var in y.items():
            model.AddBoolOr(var.Not(), d[u, t].Not())
        for row in catalogue.rehearsals:
            for u in catalogue.skills:
                if u != row.head and u not in row.support:
                    model.AddBoolOr(
                        x[row.head].Not(), *(b[atom].Not() for atom in sorted(row.atoms)),
                        *(d[u, v].Not() for v in sorted(row.support)), d[u, row.head],
                    )

    scale = lcm(*(Fraction(cost).denominator for cost, _ in terms))
    scaled = [(int(cost * scale), var) for cost, var in terms]
    if sum(cost for cost, _ in scaled) >= 2**53:
        raise ValueError("objective exceeds the exact integer range of CP-SAT's reported bound")
    model.Minimize(sum(cost * var for cost, var in scaled))
    if error := model.Validate():
        raise ValueError(f"invalid C5 CP-SAT model: {error}")
    compile_seconds = perf_counter() - start

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 0
    solver.parameters.linearization_level = 2
    if time_limit is not None:
        if time_limit <= 0:
            raise ValueError("time_limit must be positive")
        solver.parameters.max_time_in_seconds = time_limit
    start = perf_counter()
    status = solver.Solve(model)
    solve_seconds = perf_counter() - start
    name = solver.StatusName(status)
    if status == cp_model.INFEASIBLE:
        return SolveResult(name, None, None, solve_seconds, compile_seconds)
    if status == cp_model.MODEL_INVALID:
        raise RuntimeError("CP-SAT rejected the validated C5 model")
    bound = Fraction(ceil(solver.BestObjectiveBound() - 1e-9), scale)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return SolveResult(name, None, bound, solve_seconds, compile_seconds)
    rehearsals, deployments = (
        {row.head: row for row, var in section if solver.Value(var)} for section in by_section
    )
    atoms = frozenset(atom for atom, var in b.items() if solver.Value(var))
    design = _decode(catalogue, rehearsals, deployments, atoms, faithful=faithful,
                     certify_optimal=status == cp_model.OPTIMAL)
    if design.objective < bound or (status == cp_model.OPTIMAL and design.objective != bound):
        raise RuntimeError("decoded objective is inconsistent with the solver's certificate")
    return SolveResult(name, design, bound, solve_seconds, compile_seconds)


def brute_force_orders(catalogue: Catalogue, *, faithful: bool = False) -> OracleResult:
    """Independently enumerate installations and strict orders by maximal insertion."""
    skills = catalogue.skills
    skill_bits = {head: 1 << i for i, head in enumerate(skills)}
    full = (1 << len(skills)) - 1
    r_groups = _group(skills, catalogue.rehearsals)
    f_groups = _group(catalogue.terminals, catalogue.deployments)
    prices = _rehearsal_prices(catalogue, r_groups)
    best = None
    winners = set()

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit
            mask ^= bit

    def mask(support):
        return sum(skill_bits[skill] for skill in support)

    def minima(rows, installed):
        candidates = [(mask(row.support), row.price) for row in rows if row.atoms <= installed]
        return tuple(min((price for need, price in candidates if need & ~held == 0), default=None)
                     for held in range(full + 1))

    for size in range(len(catalogue.atom_bits) + 1):
        for inventory in combinations(catalogue.atom_bits, size):
            installed = frozenset(inventory)
            if (sum(catalogue.atom_bits[k] for k in inventory) > catalogue.budget
                    or any(a in installed and b in installed for a, b in catalogue.incompatible)):
                continue
            r_min = [minima(r_groups[s], installed) for s in skills]
            f_min = {head: minima(rows, installed) for head, rows in f_groups.items()}
            if any(values[full] is None for values in f_min.values()):
                continue
            f_lower = sum(catalogue.terminal_weights.get(head, 1) * values[full]
                          for head, values in f_min.items())
            fit = sum(skill_bits[s] for s in skills if catalogue.mandatory_atoms.get(s, frozenset()) <= installed
                      ) if catalogue.mandatory_atoms else full
            rho, lam = catalogue.order_weight, catalogue.skill_weight
            weighted = [{row.price: prices[row] for row in r_groups[s]} for s in skills]
            parents = [0] * len(skills)

            def search(chosen, maxima, ideals, covers, subtotal):
                nonlocal best
                if best is not None and subtotal + f_lower > best:
                    return
                terminal = [values[chosen] for values in f_min.values()]
                if all(price is not None for price in terminal):
                    value = subtotal + sum(
                        catalogue.terminal_weights.get(head, 1) * price
                        for head, price in zip(f_min, terminal)
                    )
                    if best is None or value <= best:
                        native = all(
                            (r_min[i][ideal] is not None) == (parents[i] & ~ideal == 0)
                            for ideal in ideals for i in range(len(skills))
                            if (1 << i) & chosen & ~ideal
                        ) if faithful else True
                        if native:
                            if best is None or value < best:
                                winners.clear()
                                best = value
                            winners.add((frozenset(skills[b.bit_length() - 1] for b in bits(chosen)),
                                         frozenset(covers), installed))

                for bit in bits(fit & ~chosen):
                    i = bit.bit_length() - 1
                    for background in ideals:
                        if maxima & ~background >= bit:
                            continue
                        price = r_min[i][background]
                        if price is None:
                            continue
                        immediate = background
                        for parent in bits(background):
                            immediate &= ~parents[parent.bit_length() - 1]
                        if any(r_min[i][background ^ parent] == price for parent in bits(immediate)):
                            continue
                        parents[i] = background
                        new_ideals = ideals + tuple(
                            ideal | bit for ideal in ideals if background & ~ideal == 0
                        )
                        edges = tuple((skills[b.bit_length() - 1], skills[i]) for b in bits(immediate))
                        search(chosen | bit, (maxima & ~background) | bit, new_ideals, covers + edges,
                               subtotal + lam + rho * background.bit_count() + weighted[i][price])

            search(0, 0, (0,), (), 0)

    return OracleResult(None if best is None else Fraction(best), frozenset(winners))


def synthetic_catalogue(
    h: int, *, budget: int, ticks: int = 23, joint_price: int = 1,
) -> Catalogue:
    """The C5 cyclic small-order oracle workloads."""
    if h not in (5, 6, 7):
        raise ValueError("the small-order fixture uses five, six, or seven heads")
    skills = tuple(map(str, range(h)))
    rehearsals = []
    for i, head in enumerate(skills):
        first, second = skills[(i - 1) % h], skills[(i - 2) % h]
        rehearsals.extend(Schedule(head, support, atoms, price) for support, atoms, price in (
            ((), ("r",), 8 if i == 0 else 20 + i),
            ((first,), ("u",), 4), ((second,), ("v",), 4),
            ((first, second), ("u", "v"), joint_price),
        ) if price <= ticks)
    deployments = tuple(Schedule(head, (support,), (atom,), price)
                        for head, support, atom, price in (
                            ("forward", skills[-1], "u", 4), ("forward", skills[-1], "v", 9),
                            ("inverse", skills[-2], "u", 14), ("inverse", skills[-2], "v", 4),
                        ) if price <= ticks)
    return Catalogue(skills, ("forward", "inverse"), {"r": 2, "u": 3, "v": 4},
                     rehearsals, deployments, budget)


def scale_catalogue(h: int, *, budget: int | None = None, ticks: int = 190) -> Catalogue:
    """The cyclic five-head strands of C5 §6."""
    if h <= 0 or h % 10:
        raise ValueError("scale fixtures require an even positive number of five-head strands")
    w = h // 5

    def skill(i, letter):
        return f"{letter}{i % w:03d}"

    atoms = {}
    mandatory = {}
    r_rows, f_rows = [], []
    for i in range(w):
        a, b, c, d, e = (skill(i, letter) for letter in "ABCDE")
        shared = f"strand:{i}"
        pair = f"pair:{i // 2}"
        atoms.update({shared: 160, pair: 128})
        for k, head in enumerate((a, b, c, d, e)):
            atoms[head] = 32 * (5 + (3 * i + k) % 5)
            mandatory[head] = frozenset((head, shared, pair) if head == b else (head, shared))

        r_rows.extend(Schedule(head, support, (), price) for head, support, price in (
            (a, (), 45 + i % 5), (b, (a,), 64 + i % 7),
            (c, (), 190 + 5 * (i % 4)), (c, (a,), 185), (c, (b,), 90 + (7 * i) % 31),
            (d, (c,), 170), (d, (c, skill(i + 1, "B")), 85 + (11 * i) % 31),
            (e, (d,), 150), (e, (d, skill(i + 2, "B")), 117),
            (e, (d, skill(i - 1, "B")), 95 + (13 * i) % 31),
        ) if price <= ticks)
        f_rows.extend(Schedule(head, support, (), price) for head, support, price in (
            (f"forward:{i}", (e,), 140), (f"forward:{i}", (e, b), 90 + (3 * i) % 19),
            (f"inverse:{i}", (d,), 175),
            (f"inverse:{i}", (d, skill(i + 1, "B")), 100 + (5 * i) % 19),
        ) if price <= ticks)
    terminals = tuple(f"{direction}:{i}" for i in range(w) for direction in ("forward", "inverse"))
    return Catalogue(tuple(mandatory), terminals,
                     atoms, r_rows, f_rows, 1200 * w if budget is None else budget, mandatory)


@dataclass(frozen=True)
class ReplayProfile:
    tested: int
    correct: int
    paper: int
    peak_ticks: int
    total_ticks: int
    descriptors: frozenset[int]


@dataclass(frozen=True)
class ArithmeticProfile:
    """Standalone interpreter measurements reusable across joint budget regimes."""

    profiles: Mapping[Pair, ReplayProfile]
    images: Mapping[Pair, c2.Image]
    prime_prefix: Mapping[str, tuple[ReplayProfile, ...]]
    shared_indexes: Mapping[Pair, Mapping[int, int]]

    def replay_profile(self, head: str, variant: str, *, bound: int | None = None) -> ReplayProfile:
        if head != "Q" or bound is None:
            return self.profiles[head, variant]
        prefixes = self.prime_prefix[variant]
        if not 0 <= bound < len(prefixes):
            raise ValueError("Prime bound outside the measured workload")
        return prefixes[bound]

    def link(self, mul_variant: str, prime_variant: str) -> c2.Image:
        """Link all three guarded controllers into one actual canonical C2 image."""
        from .c3b import MUL_TAG

        add, mul, prime = ("S", "001"), ("M", mul_variant), ("Q", prime_variant)
        code_offset = 3
        tables = list(self.images[add].tables)
        op = c2.Op
        code = [
            c2.ins(op.READ, c2.Reg(15), c2.Reg(0)),
            c2.ins(op.EQ, c2.Reg(15), c2.Lit(c1.PRIME_TAG),
                   3 + len(self.images[add].code) + len(self.images[mul].code)),
            c2.ins(op.EQ, c2.Reg(15), c2.Lit(MUL_TAG), 3 + len(self.images[add].code)),
        ]
        for key in (add, mul, prime):
            image = self.images[key]
            index_map = dict(self.shared_indexes[key])
            for i, table in enumerate(image.tables):
                if i not in index_map:
                    index_map[i] = len(tables)
                    tables.append(table)
            for instruction in image.code:
                opcode = instruction.op
                args = instruction.args
                if opcode in (op.EQ, op.NE, op.JUMP, op.CALL):
                    args = (*args[:-1], args[-1] + code_offset)
                if opcode == op.PROBE:
                    args = (index_map[args[0]], *args[1:])
                code.append(c2.ins(opcode, *args))
            code_offset += len(image.code)
        return c2.Image(tuple(code), tuple(tables))


def _inspect(image, workload, *, prefixes=False):
    machine = c2.Machine(c2.Image.from_bytes(image.canonical_bytes))
    tested = correct = paper = peak = ticks = 0
    visited = set()
    history = []
    for raw, expected, inspect_probes in workload:
        run = machine.run(raw, profile=inspect_probes)
        tested += 1
        correct += run.reason is None and run.output == expected
        paper = max(paper, run.paper)
        peak = max(peak, run.ticks)
        ticks += run.ticks
        if any(pair is None for _, _, _, _, pair in run.probes) and run.reason is None:
            raise RuntimeError("successful profiled arithmetic run probed an unsupported cue")
        visited.update(index for _, index, _, _, _ in run.probes)
        if prefixes:
            history.append(ReplayProfile(tested, correct, paper, peak, ticks, frozenset(visited)))
    return ReplayProfile(tested, correct, paper, peak, ticks, frozenset(visited)), tuple(history)


def arithmetic_profile(
    add_layout: c3a.ChainLayout, mul_discovery, prime_discovery, *, bound: int,
) -> ArithmeticProfile:
    """Measure the full width-two arithmetic cut and the requested Prime prefix."""
    from . import c3b

    if add_layout.mask != (0, 0, 1) or type(bound) is not int or bound < 100:
        raise ValueError("the joint catalogue requires 001 and at least the Prime training slice")
    c3b._certified_actions(add_layout, c1.DECIMAL, 2)
    images = {("S", "001"): add_layout.image, ("D", "001"): add_layout.image}
    for variant in ("prepared", "iterated", "interned"):
        images["M", variant] = getattr(mul_discovery, variant)
    for variant in ("inverse", "scan"):
        images["Q", variant] = getattr(prime_discovery, variant)
    train = c1.PrimeVerifier(100)
    direct = c3a.fit_decision(
        ((prompt.words[0], train.expected(prompt)[0]) for prompt in c1.prime_slice(100)), c1.PRIME_TAG,
    )
    for layout in direct.layouts:
        if not c3a.verify_decision_certificate(layout):
            raise ValueError(f"failed C3a direct decision certificate for {layout.axes}")
        images["Q", layout.axes] = layout.image

    profiles = {}
    for head, modes in (("S", c1.ADD_MODES[:1]), ("D", c1.ADD_MODES[1:])):
        workload = []
        for mode in modes:
            verifier = c1.AddVerifier(2, mode)
            workload.extend((prompt.raw, verifier.expected(prompt), i in {99, 999, 1999})
                            for i, prompt in enumerate(c1.add_slice(2, mode)))
        profiles[head, "001"], _ = _inspect(add_layout.image, workload)

    mul_verifier = c3b.MulVerifier(2)
    mul_rows = tuple((prompt.raw, mul_verifier.expected(prompt), i in {1213, 9999})
                     for i, prompt in enumerate(c3b.mul_slice(2)))
    for variant in ("prepared", "iterated", "interned"):
        profiles["M", variant], _ = _inspect(images["M", variant], mul_rows)

    prime_verifier = c1.PrimeVerifier(bound)
    prime_rows = tuple((prompt.raw, prime_verifier.expected(prompt), True)
                       for prompt in c1.prime_slice(bound))
    prefixes = {}
    for head, variant in images:
        if head == "Q":
            profiles[head, variant], prefixes[variant] = _inspect(
                images[head, variant], prime_rows, prefixes=True,
            )

    forward, inverse = add_layout.vectors[:2]
    shared = {key: {} for key in images}
    shared["S", "001"] = shared["D", "001"] = {i: i for i in range(len(add_layout.image.tables))}
    shared["M", "prepared"] = dict(enumerate(forward))
    shared["Q", "inverse"] = dict(enumerate(forward + inverse))
    shared["Q", "scan"] = dict(enumerate(forward))
    for key, assignments in shared.items():
        for i, j in assignments.items():
            if images[key].tables[i] != add_layout.image.tables[j]:
                raise ValueError(f"shared C3a index certificate failed for {key}")

    return ArithmeticProfile(profiles, images, prefixes, shared)


def arithmetic_catalogue(
    profile: ArithmeticProfile, *, bound: int, budget: int, ticks: int = 10000,
    forward_only: bool = False,
) -> Catalogue:
    """Apply joint caps to measured schedules and charge precisely the linked union."""
    c2.SkillLimits(ticks=ticks, bits=budget)
    add_key = ("S", "001")
    variants = tuple(key for key in profile.images if key[0] in ("M", "Q"))
    bits = {"dispatch": 3 * 32}
    footprints = {}
    codes = {}
    for key in (add_key, *variants):
        head, variant = key
        image = profile.images[key]
        code_atom = f"code:{head}:{variant}"
        codes[key] = code_atom
        bits[code_atom] = 32 * len(image.code)
        atoms = {code_atom}
        for i, table in enumerate(image.tables):
            if key == add_key or i not in profile.shared_indexes[key]:
                index_atom = f"index:{head}:{variant}:{i}"
                cells = len(table.rows) * len(table.rows[0])
                bits[index_atom] = 32 + 16 * (cells + cells % 2)
            else:
                index_atom = f"index:S:001:{profile.shared_indexes[key][i]}"
            atoms.add(index_atom)
            for row in table.rows:
                for cell in row:
                    if cell is not None:
                        payload = f"payload:{cell[0]}:{cell[1]}"
                        bits[payload] = 16
                        atoms.add(payload)
        footprints[key] = frozenset(atoms)
    base = footprints[add_key] | {"dispatch"}
    footprints["D", "001"] = footprints[add_key]

    incompatible = []
    for head in ("M", "Q"):
        incompatible.extend(combinations((codes[key] for key in variants if key[0] == head), 2))
    for mul in ("prepared", "iterated", "interned"):
        for head, prime in variants:
            if head == "Q":
                image = profile.link(mul, prime)
                union = base | footprints["M", mul] | footprints["Q", prime]
                if image.bits != sum(bits[atom] for atom in union):
                    raise RuntimeError(f"storage atoms do not match linked C2 bytes for {mul}, {prime}")

    terminals = {"S": "Add", "D": "Sub", "M": "Mul", "Q": "Prime"}
    r_rows, f_rows = [], []
    forward_indexes = set(profile.shared_indexes["M", "prepared"].values())
    for head, variant in (add_key, ("D", "001"), *variants):
        report = profile.replay_profile(head, variant, bound=bound)
        dispatch_ticks = 2 if head == "Q" else 3
        if (report.correct != report.tested or report.paper > c2.PAPER_CELLS
                or report.peak_ticks + dispatch_ticks > ticks):
            continue
        exported = {
            index for i, index in profile.shared_indexes[head, variant].items()
            if i in report.descriptors
        }
        support = frozenset()
        if head in ("M", "Q"):
            support = frozenset(
                ("S" if index in forward_indexes else "D") for index in exported
            )
            expected = {
                ("M", "prepared"): {"S"}, ("Q", "inverse"): {"D"}, ("Q", "scan"): {"S"},
            }.get((head, variant), set())
            if support != expected:
                raise RuntimeError(f"incomplete prepared-probe evidence for {head}/{variant}: {support}")
        price = report.total_ticks + dispatch_ticks * report.tested
        atoms = footprints[head, variant] | base
        r_rows.append(Schedule(head, support, atoms, price, variant))
        if not (head == "D" and forward_only):
            f_rows.append(Schedule(terminals[head], support | {head}, atoms, price, variant))
    terminal_heads = tuple(task for head, task in terminals.items() if head != "D" or not forward_only)
    return Catalogue(tuple(terminals), terminal_heads, bits, r_rows, f_rows, budget,
                     incompatible=tuple(incompatible))
