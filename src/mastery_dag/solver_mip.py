"""Sparse CP-SAT optimization of the primary M5 objective."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, gcd, inf, isfinite, lcm, nextafter
from time import perf_counter
from typing import TYPE_CHECKING

from ._mip_traces import TracePrices, supports_trace_pricing
from .cross_rep import _help_chain, _objective
from .dag import Budgets
from .optimize import ObjectiveWeights, _indices, _subsets, _weighted_mean
from .progressive import ScopedDAG
from .unified import UnifiedEffort, UnifiedValidationReport, validate_unified_dag

if TYPE_CHECKING:
    from ortools.sat.python import cp_model

_TABLE_WIDTH_LIMIT = 12


@dataclass(frozen=True)
class UnifiedMIPResult:
    """A CP-SAT outcome with a bound in the original objective units.

    The gap is (objective - bound) / max(1, abs(objective)). The bound and
    gap are floats for reporting. The incumbent objective is exact.
    """

    feasible: bool
    proven_optimal: bool
    status: str
    objective: Fraction | None
    best_bound: float | None
    optimality_gap: float | None
    dag: ScopedDAG | None
    report: UnifiedValidationReport | None
    solve_seconds: float


def _forest(
    model: cp_model.CpModel, selected: list[cp_model.IntVar], helpers: tuple[int, ...],
) -> tuple[list[cp_model.IntVar], list[cp_model.IntVar], dict[tuple[int, int], cp_model.IntVar]]:
    """Encode selected components with one rooted spanning tree in each."""
    neighbors: list[set[int]] = [set() for _ in selected]
    for s, support in enumerate(helpers):
        for u in _indices(support):
            neighbors[s].add(u)
            neighbors[u].add(s)

    roots = [model.NewBoolVar(f"root_{s}") for s in range(len(selected))]
    labels = [model.NewIntVar(0, s, f"component_{s}") for s in range(len(selected))]
    depths = [model.NewIntVar(0, len(selected) - 1, f"depth_{s}") for s in range(len(selected))]
    same = {}
    for s, adjacent in enumerate(neighbors):
        parents = []
        for u in sorted(adjacent):
            pair = min(s, u), max(s, u)
            if pair not in same:
                together = same[pair] = model.NewBoolVar(f"same_{pair[0]}_{pair[1]}")
                model.Add(labels[s] == labels[u]).OnlyEnforceIf(together)
                model.Add(labels[s] != labels[u]).OnlyEnforceIf(together.Not())
            parent = model.NewBoolVar(f"parent_{u}_{s}")
            parents.append(parent)
            model.AddImplication(parent, same[pair])
            model.AddImplication(parent, selected[u])
            model.Add(depths[s] == depths[u] + 1).OnlyEnforceIf(parent)
        model.Add(roots[s] + sum(parents) == selected[s])
        model.Add(labels[s] == s).OnlyEnforceIf(roots[s])
        model.Add(labels[s] == s).OnlyEnforceIf(selected[s].Not())
        model.Add(depths[s] == 0).OnlyEnforceIf(roots[s])
        model.Add(depths[s] == 0).OnlyEnforceIf(selected[s].Not())
    # Depth forces parent paths to terminate. Each label is the index of its
    # unique root (the smallest member). An absent vertex labels only itself.
    return roots, labels, same


def _selected_blocks(traversal, chosen, helpers):
    """Split a rank chain without losing any potential learning credit."""
    membership = {s: s for s in chosen}

    def root(s):
        while membership[s] != s:
            membership[s] = membership[membership[s]]
            s = membership[s]
        return s

    for s in traversal:
        if s in chosen:
            for u in _indices(helpers[s]):
                if u in chosen:
                    membership[root(s)] = root(u)
    blocks = {}
    for s in traversal:
        if s in chosen:
            blocks.setdefault(root(s), []).append(s)
    return blocks


def _blocks(model, selected, helpers):
    """Allow any component partition, charging one cover per nonroot."""
    roots = [model.NewBoolVar(f"root_{s}") for s in range(len(selected))]
    labels = [model.NewIntVar(0, s, f"component_{s}") for s in range(len(selected))]
    for s, (root, label) in enumerate(zip(roots, labels)):
        model.Add(label == s).OnlyEnforceIf(root)
        model.AddImplication(root, selected[s])
        model.Add(label != s).OnlyEnforceIf([selected[s], root.Not()])
        model.Add(label == s).OnlyEnforceIf(selected[s].Not())
        model.AddElement(label, roots[:s + 1], selected[s])
    same = {}
    for s, support in enumerate(helpers):
        for u in _indices(support):
            pair = min(s, u), max(s, u)
            together = same[pair] = model.NewBoolVar("")
            model.Add(labels[s] == labels[u]).OnlyEnforceIf(together)
            model.Add(labels[s] != labels[u]).OnlyEnforceIf(together.Not())
    return roots, labels, same


@dataclass
class _PriceTable:
    bits: list[cp_model.IntVar]
    rows: list[tuple[tuple[int, ...], Fraction]]


def _bits(mask: int, support: tuple[int, ...]) -> tuple[int, ...]:
    return tuple((mask >> s) & 1 for s in support)


def _price_tables(
    model: cp_model.CpModel, effort: UnifiedEffort, budgets: Budgets, weights: ObjectiveWeights,
    selected: list[cp_model.IntVar], same: dict[tuple[int, int], cp_model.IntVar],
    order: list[cp_model.IntVar] | None,
) -> list[_PriceTable]:
    bounds = budgets.bounds_for(effort.observed)
    alphas = weights.weights_for(effort.observed)
    tables = []
    for q, (request, mask) in enumerate(zip(effort.requests, effort.supports)):
        support = tuple(_indices(mask))
        rows = [
            (_bits(active, support), weights.w_D * _weighted_mean(mean, alphas[request]))
            for active in _subsets(0, mask)
            for worst, mean in (effort.task(q, active),)
            if worst <= bounds[request]
        ]
        tables.append(_PriceTable([selected[s] for s in support], rows))

    for s, mask in enumerate(effort.helpers):
        support = tuple(_indices(mask))
        prep = []
        for u in support:
            together = same[min(s, u), max(s, u)]
            if order is None:
                prep.append(together)
            else:
                before = model.NewBoolVar(f"helps_{u}_{s}")
                model.AddImplication(before, together)
                # Use the same (position, skill index) order as reconstruction,
                # including ties in a time-limited incumbent.
                position = order[u] + int(u > s)
                model.Add(position <= order[s]).OnlyEnforceIf(before)
                model.Add(position > order[s]).OnlyEnforceIf([together, before.Not()])
                prep.append(before)
        rows = [((0,) * (1 + len(support)), Fraction())]
        rows.extend(
            ((1, *_bits(active, support)), weights.w_L * price)
            for active in _subsets(0, mask)
            for price in (effort.learning(s, active),)
            if price <= budgets.learn_budget
        )
        tables.append(_PriceTable([selected[s], *prep], rows))
    return tables


def _minimize(
    model: cp_model.CpModel, tables: list[_PriceTable],
    linear: list[tuple[cp_model.IntVar, Fraction]],
) -> tuple[cp_model.LinearExpr | int, Fraction, Fraction]:
    """Subtract table constants, then choose the coarsest exact integer unit."""
    offset = Fraction()
    shifts = []
    denominator = lcm(*(weight.denominator for _, weight in linear))
    for table in tables:
        shift = min((price for _, price in table.rows), default=Fraction())
        shifts.append(shift)
        offset += shift
        denominator = lcm(denominator, *((price - shift).denominator for _, price in table.rows))
    coefficients = [int(weight * denominator) for _, weight in linear]
    integers = [
        [int((price - shift) * denominator) for _, price in table.rows]
        for table, shift in zip(tables, shifts)
    ]
    divisor = gcd(*coefficients, *(value for row in integers for value in row)) or 1
    unit = Fraction(divisor, denominator)
    # Leave headroom for CP-SAT's signed 64-bit objective and domain arithmetic.
    limit = (1 << 62) - 1
    magnitude = sum(map(abs, coefficients)) + sum(max(row, default=0) for row in integers)
    if magnitude // divisor > limit:
        raise OverflowError("Exact M5 objective exceeds the CP-SAT integer range after scaling")

    terms = [var * (coef // divisor) for (var, _), coef in zip(linear, coefficients) if coef]
    for i, (table, values) in enumerate(zip(tables, integers)):
        if not table.rows:
            model.AddBoolOr([])
        elif any(values):
            cost = model.NewIntVar(0, max(values) // divisor, f"cost_{i}")
            model.AddAllowedAssignments(
                [*table.bits, cost],
                [(*bits, value // divisor) for (bits, _), value in zip(table.rows, values)],
            )
            terms.append(cost)
        elif table.bits:
            model.AddAllowedAssignments(table.bits, [bits for bits, _ in table.rows])

    objective = sum(terms)
    model.Minimize(objective)
    return objective, offset, unit


def _bound_float(value: Fraction, *, lower: bool = False) -> float:
    try:
        result = float(value)
    except OverflowError:
        result = inf
    return nextafter(result, -inf) if lower and result > value else result


def solve_unified_mip(
    effort: UnifiedEffort,
    budgets: Budgets,
    weights: ObjectiveWeights,
    *,
    time_limit_seconds: float | None = None,
    num_workers: int = 1,
    deterministic_time_limit: float | None = None,
    initial_dag: ScopedDAG | None = None,
    allow_near_optimal: bool = True,
) -> UnifiedMIPResult:
    """Minimize the exact scalar M5 objective and validate the returned Hasse DAG.

    By the component lemma, a chain from a linear extension of a weak
    component preserves predecessors and attains the minimum cover count.
    Splitting that chain along undirected help components preserves learning
    and terminal costs. Thus each needed block has a spanning tree in the
    help graph. We charge one cover per nonroot and reconstruct the chains.
    With acyclic help, topological chains use all helpers in their block.
    With cyclic help, integer positions encode a linear extension of the
    model's helper comparisons. Ties can be sorted by skill index.

    The time limit applies to CP-SAT search. Reported time includes model
    building and validation. One worker gives deterministic search without a
    wall-clock cutoff. On wide, offer-free instances with a deterministic
    cutoff and near-optimal solutions allowed, solve the repertoire relaxation.
    Its price uses all available earlier helpers and charges only the covers
    forced by learning budgets. Splitting the selected rank chain into help
    components preserves these prices and yields a validated upper bound.
    An initial DAG can seed that bounded search. TimeoutError signals an
    incumbent without proof when allow_near_optimal is false. UNKNOWN means
    CP-SAT found no incumbent.
    Raise OverflowError if the exact scaled objective exceeds the integer range.
    """
    start = perf_counter()
    if time_limit_seconds is not None and (not isfinite(time_limit_seconds) or time_limit_seconds <= 0):
        raise ValueError("time_limit_seconds must be finite and positive")
    if type(num_workers) is not int or num_workers < 1:
        raise ValueError("num_workers must be a positive integer")
    try:
        from ortools.sat.python import cp_model
    except (ImportError, ValueError) as error:
        raise ImportError("solve_unified_mip requires a working OR-Tools CP-SAT installation") from error

    if deterministic_time_limit is not None and (
        not isfinite(deterministic_time_limit) or deterministic_time_limit <= 0
    ):
        raise ValueError("deterministic_time_limit must be finite and positive")

    count = len(effort.candidates)
    # Rank descends on calls, and proper focal scopes have fewer contexts.
    # Without offers this is a linear extension of every potential help edge.
    direct = supports_trace_pricing(effort) and max(
        (mask.bit_count() for mask in (*effort.supports, *effort._backgrounds)), default=0
    ) > _TABLE_WIDTH_LIMIT
    if direct:
        helpers = effort._backgrounds
        chain = sorted(range(count), key=lambda i: (effort.candidates[i].rho, i))
    else:
        helpers = effort.helpers
        chain = _help_chain(effort, (1 << count) - 1)
    model = cp_model.CpModel()
    selected = [model.NewBoolVar(f"selected_{s}") for s in range(count)]
    # A bounded large-domain search can optimize the repertoire with every
    # earlier helper available. Its cover-free objective bounds the full M5
    # optimum below. The block reconstruction preserves all of those credits.
    relaxed = direct and allow_near_optimal and deterministic_time_limit is not None
    if relaxed:
        roots, labels = (), ()
        same = {(min(s, u), max(s, u)): selected[u]
                for s, support in enumerate(helpers) for u in _indices(support)}
    else:
        components = _blocks if direct else _forest
        roots, labels, same = components(model, selected, helpers)
    if initial_dag is not None:
        if not relaxed or initial_dag.dictionary is not effort.dictionary:
            raise ValueError("Initial DAG requires bounded trace search and a matching dictionary")
        for skill, variable in zip(effort.candidates, selected):
            model.AddHint(variable, int(skill in initial_dag.vertices))
    order = (
        [model.NewIntVar(0, count - 1, f"order_{s}") for s in range(count)]
        if chain is None else None
    )
    needs_predecessor = (
        frozenset(s for s in range(count) if effort._background_cost(s, 0) > budgets.learn_budget)
        if relaxed else frozenset(range(count))
    )
    # Each skill that is over budget without preparation must have an
    # incoming cover, even in the relaxed price model.
    linear = [(var, weights.w_V + (weights.w_E if s in needs_predecessor else 0))
              for s, var in enumerate(selected)]
    linear.extend((root, -weights.w_E) for root in roots)
    if direct:
        prices = TracePrices(model, effort, budgets, weights, selected)
        objective, offset, unit = prices.minimize(same, linear)
    else:
        tables = _price_tables(model, effort, budgets, weights, selected, same, order)
        objective, offset, unit = _minimize(model, tables, linear)

    incumbent = None
    if initial_dag is not None:
        # CP-SAT first completes the hinted graph's route and price assignment.
        # A complete feasible solution can be injected before bounded search.
        incumbent = cp_model.CpSolver()
        incumbent.parameters.num_search_workers = 1
        incumbent.parameters.fix_variables_to_their_hinted_value = True
        if incumbent.Solve(model) != cp_model.OPTIMAL:
            raise ValueError("Initial DAG has no valid complete CP-SAT assignment")
        model.ClearHints()
        for i in range(len(model.Proto().variables)):
            var = model.GetIntVarFromProtoIndex(i)
            model.AddHint(var, incumbent.Value(var))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.absolute_gap_limit = 0
    solver.parameters.relative_gap_limit = 0
    if time_limit_seconds is not None:
        solver.parameters.max_time_in_seconds = time_limit_seconds
    if deterministic_time_limit is not None:
        solver.parameters.max_deterministic_time = deterministic_time_limit
    code = solver.Solve(model)
    status = solver.StatusName(code)
    if code == cp_model.MODEL_INVALID:
        raise RuntimeError(f"Invalid M5 CP-SAT model: {model.Validate()}")
    if code == cp_model.UNKNOWN and incumbent is not None:
        assignment = incumbent
        status = "FEASIBLE"
    elif code in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        assignment = solver
    else:
        return UnifiedMIPResult(False, False, status, None, None, None, None, None, perf_counter() - start)

    optimal = code == cp_model.OPTIMAL and not relaxed
    if not optimal and not allow_near_optimal:
        raise TimeoutError("CP-SAT found an admissible incumbent without proving optimality")

    traversal = chain if order is None else sorted(range(count), key=lambda s: (assignment.Value(order[s]), s))
    assert traversal is not None
    chosen = {s for s in traversal if assignment.BooleanValue(selected[s])}
    if relaxed:
        chosen_mask = sum(1 << s for s in chosen)
        supports = [0] * len(helpers)
        for s in traversal:
            if s not in chosen:
                continue
            support = helpers[s] & chosen_mask
            price = effort._background_cost(s, support)
            for u in _indices(support):
                without = support ^ (1 << u)
                if effort._background_cost(s, without) == price:
                    support = without
            supports[s] = support
        blocks = _selected_blocks(traversal, chosen, supports)
    else:
        blocks = {}
        for s in traversal:
            if s in chosen:
                blocks.setdefault(assignment.Value(labels[s]), []).append(s)
    skills = effort.candidates
    dag = ScopedDAG(effort.dictionary, (skills[s] for block in blocks.values() for s in block), (
        (skills[u], skills[s]) for block in blocks.values() for u, s in zip(block, block[1:])
    ))
    report = validate_unified_dag(effort, dag, budgets)
    if not report.admissible or report.total_learn_effort is None or dag.edges != report.covers:
        raise RuntimeError("CP-SAT incumbent failed M5 Hasse DAG validation")

    alphas = weights.weights_for(effort.observed)
    mean = sum((_weighted_mean(solution.mean, alphas[q]) for q, solution in report.task_solutions.items()),
               Fraction())
    exact = _objective(weights, len(dag.vertices), len(report.covers), report.total_learn_effort, mean)
    encoded = offset + unit * assignment.Value(objective)
    # A time-limited trace model can improve its route choices without
    # changing the incumbent graph. Validation recomputes their exact minima.
    omitted_edge_cost = weights.w_E * (len(report.covers) - len(chosen & needs_predecessor)) if relaxed else 0
    expected = exact - omitted_edge_cost
    if expected != encoded and (not direct or code == cp_model.OPTIMAL or expected > encoded):
        raise RuntimeError("CP-SAT objective disagrees with the exact M5 objective")

    bound = exact
    if relaxed and code == cp_model.OPTIMAL:
        bound = encoded
    elif not optimal:
        integer_bound = solver.BestObjectiveBound()
        # The CP-SAT API returns a double, even for integer models.
        if abs(integer_bound) >= 1 << 53:
            integer_bound = nextafter(integer_bound, -inf)
        bound = max(Fraction(), offset + unit * ceil(integer_bound))
        if bound > exact:
            raise RuntimeError("CP-SAT lower bound exceeds the exact M5 incumbent")
    optimal = bound == exact
    status = "OPTIMAL" if optimal else "FEASIBLE"
    gap = (exact - bound) / max(1, abs(exact))
    return UnifiedMIPResult(True, optimal, status, exact, _bound_float(bound, lower=not optimal),
                            float(gap), dag, report, perf_counter() - start)
