"""Exact CP-SAT optimization of supported, culminating mastery DAGs."""

from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isfinite, lcm
from time import perf_counter

from ._mip_traces import TracePrices, checked_units, exact_integer
from .dag import Budgets
from .optimize import CanonicalKey, ObjectiveWeights, _indices, _mask, _objective, _subsets, _weighted_mean
from .progressive import ScopedDAG, _culmination_ids
from .unified import UnifiedEffort, UnifiedValidationReport, validate_unified_dag

_TABLE_WIDTH_LIMIT = 12
_TRIPLE_LIMIT = 20_000


@dataclass(frozen=True)
class UnifiedMIPResult:
    feasible: bool
    proven_optimal: bool
    proven_full_key: bool
    status: str
    objective: Fraction | None
    best_bound: Fraction | None
    optimality_gap: Fraction | None
    dag: ScopedDAG | None
    report: UnifiedValidationReport | None
    key: CanonicalKey | None
    incumbent_source: str | None
    build_seconds: float
    search_seconds: float
    validation_seconds: float
    solve_seconds: float
    deterministic_time: float
    variable_count: int
    constraint_count: int
    missing_path_cuts: int
    redundant_arc_cuts: int
    spurious_ancestry_cuts: int
    marginal_cuts: int
    hinge_count: int


def _scaled_expression(terms):
    """Use the coarsest exact integer unit for a nonnegative rational sum."""
    weights = Counter()
    variables = {}
    for var, weight in terms:
        if weight:
            index = var.Index()
            variables[index] = var
            weights[index] += weight
    terms = [(variables[index], weight) for index, weight in weights.items() if weight]
    denominator = lcm(*(weight.denominator for _, weight in terms))
    scaled = [exact_integer(weight * denominator) for _, weight in terms]
    divisor = gcd(*scaled) or 1
    coefficients = [checked_units(value // divisor) for value in scaled]
    bounds = [sorted(checked_units(coef * end) for end in (var.Proto().domain[0], var.Proto().domain[-1]))
              for (var, _), coef in zip(terms, coefficients)]
    for ends in zip(*bounds):
        checked_units(sum(ends))
    return (sum(coef * var for (var, _), coef in zip(terms, coefficients)),
            Fraction(divisor, denominator))


def _table(model, bits, rows, name):
    if not rows:
        model.AddBoolOr([])
        return []
    shift = min(price for _, price in rows)
    denominator = lcm(*((price - shift).denominator for _, price in rows))
    scaled = [exact_integer((price - shift) * denominator) for _, price in rows]
    divisor = gcd(*scaled) or 1
    domain = max(scaled) // divisor
    if domain:
        price = model.NewIntVar(0, checked_units(domain), name)
        model.AddAllowedAssignments(
            [*bits, price], [(*row, value // divisor) for (row, _), value in zip(rows, scaled)],
        )
        return [(price, Fraction(divisor, denominator))]
    if bits:
        model.AddAllowedAssignments(bits, [row for row, _ in rows])
    return []


def _projected_prices(model, effort, budgets, weights, selected, covers, ancestry, support, required):
    learning, tasks = [], []
    task_offset = Fraction()

    for s, mask in enumerate(support):
        bits = tuple(_indices(mask))
        ancestor_bits = [ancestry[u, s] for u in bits]
        supported = [model.NewBoolVar(f"supported_{u}_{s}") for u in bits]
        for u, eligible in zip(bits, supported):
            model.Add(covers[u, s] <= eligible)
        rows = [((0,) * (1 + 2 * len(bits)), Fraction())]
        for active in _subsets(required[s], mask):
            price = effort.learning(s, active)
            if price > budgets.learn_budget:
                continue
            pattern = tuple(int(bool(active & (1 << u))) for u in bits)
            eligible = tuple(int(bool(active & (1 << u)) and
                                 effort.learning(s, active ^ (1 << u)) > price) for u in bits)
            rows.append(((1, *pattern, *eligible), effort.charge(s, price)))
        learning.extend(_table(model, [selected[s], *ancestor_bits, *supported], rows, f"learn_{s}"))

    bounds = budgets.bounds_for(effort.observed)
    alphas = weights.weights_for(effort.observed)
    # Under culmination, a proper stage changes no terminal price once
    # its full label is selected. Project terminal tables onto full labels.
    full = _mask(effort.dictionary.index[s] for s in effort.dictionary.full.values())
    for q, (request, support) in enumerate(zip(effort.requests, effort.supports)):
        mask = support & full
        bits = tuple(_indices(mask))
        rows = [
            (tuple(int(bool(active & (1 << u))) for u in bits), _weighted_mean(mean, alphas[request]))
            for active in _subsets(0, mask)
            for worst, mean in (effort.task(q, active),)
            if worst <= bounds[request]
        ]
        task_offset += min((value for _, value in rows), default=Fraction())
        tasks.extend(_table(model, [selected[u] for u in bits], rows, f"task_{q}"))
    return learning, tasks, Fraction(), task_offset


def _exclude_marginal(model, cover, bits, pattern):
    model.Add(cover <= sum(1 - bit if present else bit for bit, present in zip(bits, pattern)))


def _reachable(support):
    """Bitset transitive closure, indexed by head."""
    reach = list(support)
    for u in range(len(support)):
        for s, before in enumerate(reach):
            if before & (1 << u):
                reach[s] |= reach[u]
    return tuple(before & ~(1 << s) for s, before in enumerate(reach))


def _positions(model, covers, reach):
    remaining = (1 << len(reach)) - 1
    while remaining:
        u = (remaining & -remaining).bit_length() - 1
        group = (u, *(i for i in _indices(reach[u]) if reach[i] & (1 << u)))
        remaining &= ~sum(1 << i for i in group)
        k = len(group)
        if k == 1:
            continue
        position = {i: model.NewIntVar(0, k - 1, f"position_{i}") for i in group}
        for s in group:
            for i in group:
                if (i, s) in covers:
                    model.Add(position[i] + 1 <= position[s] + k * (1 - covers[i, s]))


def _closure_equations(model, covers, ancestry, support):
    for (i, s), ancestor in ancestry.items():
        paths = []
        for u in _indices(support[s]):
            if (i, u) not in ancestry:
                continue
            z = model.NewBoolVar("")
            prefix, last = ancestry[i, u], covers[u, s]
            model.Add(z <= prefix)
            model.Add(z <= last)
            model.Add(z >= prefix + last - 1)
            paths.append(z)
        longer = 0
        if paths:
            longer = model.NewBoolVar("")
            for z in paths:
                model.Add(longer >= z)
            model.Add(longer <= sum(paths))
        model.Add(ancestor == covers.get((i, s), 0) + longer)


def _paths(outgoing, start, skip=None):
    """Breadth-first predecessors pick shortest paths with ID ties."""
    previous = {start: None}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for s in outgoing[u]:
            if s not in previous and (u, s) != skip:
                previous[s] = u
                queue.append(s)
    return previous


def _path_edges(previous, s):
    while previous[s] is not None:
        u = previous[s]
        yield u, s
        s = u


def _separate_closure(model, covers, ancestry, chosen_covers, chosen_ancestry, count):
    outgoing = [[] for _ in range(count)]
    for u, s in sorted(chosen_covers):
        outgoing[u].append(s)
    paths = [_paths(outgoing, i) for i in range(count)]
    missing = redundant = spurious = 0
    for pair, ancestor in ancestry.items():
        i, s = pair
        previous = paths[i]
        if s not in previous:
            if pair in chosen_ancestry:
                model.Add(ancestor <= sum(c for (u, v), c in covers.items()
                                          if u in previous and v not in previous))
                spurious += 1
        elif pair not in chosen_ancestry:
            model.Add(ancestor >= 1 - sum(1 - covers[a] for a in _path_edges(previous, s)))
            missing += 1
        if pair in chosen_covers:
            alternate = _paths(outgoing, i, skip=pair)
            if s in alternate:
                model.Add(covers[pair] <= sum(1 - covers[a] for a in _path_edges(alternate, s)))
                redundant += 1
    return missing, redundant, spurious


def _separate_marginals(model, effort, covers, ancestry, chosen_covers, chosen_ancestry, support):
    masks = [0] * len(support)
    for u, s in chosen_ancestry:
        masks[s] |= 1 << u
    cuts = 0
    for u, s in sorted(chosen_covers):
        mask = masks[s] & support[s]
        if effort.learning(s, mask ^ (1 << u)) <= effort.learning(s, mask):
            indices = tuple(_indices(support[s]))
            _exclude_marginal(model, covers[u, s], [ancestry[j, s] for j in indices],
                              [bool(mask & (1 << j)) for j in indices])
            cuts += 1
    return cuts


def _attainable(effort, budget, order, culmination):
    """Upper bound on every feasible repertoire, even with cyclic offers."""
    allowed = (1 << len(order)) - 1
    while True:
        reached = 0
        while True:
            previous = reached
            for s in order:
                bit = 1 << s
                if allowed & bit and not reached & bit and effort.learning(s, reached) <= budget:
                    reached |= bit
            if previous == reached or not effort.preparation.records:
                break
        for a, f in culmination:
            if not reached & (1 << f):
                reached &= ~(1 << a)
        if reached == allowed:
            return reached
        allowed = reached


def _passing_step(effort, s, mask, budget, entries):
    """Exact budget query, stopping as soon as one entry fails."""
    price = effort._prepared_pricer(effort.candidates[s], effort.selected(mask))
    return all(any(price(trace) <= budget for trace in replays) for replays in entries)


def _tighten_steps(model, effort, budgets, selected, covers, ancestry, support, allowed):
    t = budgets.learn_budget
    required = [0] * len(support)
    for s in _indices(allowed):
        if effort.learning(s, 0) <= t:
            continue
        model.Add(sum(covers[u, s] for u in _indices(support[s])) >= selected[s])
        skill = effort.candidates[s]
        replays = effort.observed.replays[skill.schema]
        costs = effort.certification_costs(skill, effort.selected(support[s]))
        entries = [replays[z] for z in sorted(costs, key=costs.__getitem__, reverse=True)]
        for u in _indices(support[s]):
            if not _passing_step(effort, s, support[s] ^ (1 << u), t, entries):
                model.Add(ancestry[u, s] == selected[s])
                required[s] |= 1 << u
    return required


def _validated_key(effort, budgets, weights, dag):
    report = validate_unified_dag(effort, dag, budgets)
    if not report.admissible or dag.edges != report.covers:
        raise ValueError("CP-SAT graph failed independent budget, H, F or Hasse validation")
    alphas = weights.weights_for(effort.observed)
    D = sum((_weighted_mean(sol.mean, alphas[q]) for q, sol in report.task_solutions.items()), Fraction())
    ids = effort.dictionary.index
    vertices = tuple(sorted(map(ids.__getitem__, dag.vertices)))
    edges = tuple(sorted((ids[u], ids[s]) for u, s in dag.edges))
    n, r, phi = len(vertices), len(dag.transitive_closure), report.Phi
    return (_objective(weights, n, r, phi, D), n, r, phi, D, len(edges), vertices, edges), report


def solve_unified_mip(
    effort: UnifiedEffort,
    budgets: Budgets,
    weights: ObjectiveWeights,
    *,
    time_limit_seconds: float | None = None,
    num_workers: int = 1,
    random_seed: int = 0,
    deterministic_time_limit: float | None = None,
    initial_dag: ScopedDAG | None = None,
    allow_near_optimal: bool = True,
    full_key: bool = False,
    closure: str = "auto",
    pricing: str = "auto",
) -> UnifiedMIPResult:
    """Optimize J, optionally proving the complete canonical key.

    `closure` selects sparse equations or lazy path cuts. `pricing` selects
    projected tables or exact trace circuits with lazy marginal cuts.
    Search limits apply cumulatively across all solves, including tie-breaking.
    A supplied seed is validated and is eligible as an incumbent from the start.
    """
    start = perf_counter()
    for label, limit in (("time_limit_seconds", time_limit_seconds),
                         ("deterministic_time_limit", deterministic_time_limit)):
        if limit is not None and (not isfinite(limit) or limit <= 0):
            raise ValueError(f"{label} must be finite and positive")
    if type(num_workers) is not int or num_workers < 1:
        raise ValueError("num_workers must be a positive integer")
    if closure not in {"auto", "sparse", "lazy"} or pricing not in {"auto", "table", "trace"}:
        raise ValueError("Unknown CP-SAT closure or pricing mode")
    try:
        from ortools.sat.python import cp_model
    except (ImportError, ValueError) as error:
        raise ImportError("solve_unified_mip requires a working OR-Tools CP-SAT installation") from error

    validation_seconds = search_seconds = deterministic_time = 0.0
    incumbent = None
    incumbent_source = None
    if initial_dag is not None:
        started = perf_counter()
        key, report = _validated_key(effort, budgets, weights, initial_dag)
        incumbent = key, initial_dag, report
        incumbent_source = "validated seed"
        validation_seconds += perf_counter() - started

    skills = effort.candidates
    count = len(skills)
    # Materialize the complete-observation references before pruning labels.
    for skill in skills:
        effort.reference_load(skill)
    culmination = _culmination_ids(effort.dictionary)
    order = sorted(range(count), key=lambda i: (skills[i].rho, i))
    allowed = _attainable(effort, budgets.learn_budget, order, culmination)
    support = tuple(mask & allowed if allowed & (1 << s) else 0
                    for s, mask in enumerate(effort.order_support))
    reach = _reachable(support)
    triples = sum(reach[u].bit_count() for mask in support for u in _indices(mask))
    lazy = closure == "lazy" or (closure == "auto" and triples > _TRIPLE_LIMIT)
    direct = pricing == "trace" or (pricing == "auto" and max(
        (m.bit_count() for m in (*support, *effort.supports)), default=0,
    ) > _TABLE_WIDTH_LIMIT)

    model = cp_model.CpModel()
    selected = [model.NewBoolVar(f"x_{s}") for s in range(count)]
    for s in range(count):
        if not allowed & (1 << s):
            model.Add(selected[s] == 0)
    # Terminal outer attempts require a selected covering schema. With F,
    # a surviving proper label cannot cover an attempt its full label cannot.
    full = effort.dictionary.full
    index = effort.dictionary.index
    no_route = any(
        not any(trace.answer is not None and all(
            frame.candidate in full and allowed & (1 << index[full[frame.candidate]])
            for frame in trace.attempts
        ) for trace in traces)
        for q in effort.requests for traces in effort.observed.target_runs[q]
    )
    covers, ancestry = {}, {}
    hinge_count = 0
    L, D = [], []
    L_offset = D_offset = Fraction()
    if no_route:
        model.AddBoolOr([])
    else:
        covers = {(u, s): model.NewBoolVar(f"c_{u}_{s}")
                  for u, s in sorted((u, s) for s, mask in enumerate(support) for u in _indices(mask))}
        ancestry = {(i, s): model.NewBoolVar(f"y_{i}_{s}")
                    for i, s in sorted((i, s) for s, mask in enumerate(reach) for i in _indices(mask))}
        for (i, s), ancestor in ancestry.items():
            model.Add(ancestor <= selected[i])
            model.Add(ancestor <= selected[s])
            if (i, s) in covers:
                model.Add(covers[i, s] <= ancestor)
        for a, f in culmination:
            model.Add(selected[a] <= selected[f])
            model.Add(ancestry.get((a, f), 0) == selected[a])
        if effort.preparation.records:
            _positions(model, covers, reach)
        if not lazy:
            _closure_equations(model, covers, ancestry, support)
        required = _tighten_steps(model, effort, budgets, selected, covers, ancestry, support, allowed)
        if direct:
            prices = TracePrices(model, effort, budgets, weights, selected, allowed)
            L, D = prices.compile(ancestry, support)
            hinge_count = prices.hinge_count
        else:
            L, D, L_offset, D_offset = _projected_prices(
                model, effort, budgets, weights, selected, covers, ancestry, support, required,
            )

    terms = [(v, weights.w_V) for v in selected] + [(v, weights.w_R) for v in ancestry.values()]
    terms.extend((v, weights.w_L * coef) for v, coef in L)
    terms.extend((v, weights.w_D * coef) for v, coef in D)
    primary, unit = _scaled_expression(terms)
    offset = weights.w_L * L_offset + weights.w_D * D_offset
    coordinates = [(primary, offset, unit)]
    if full_key:
        L_expr, L_unit = _scaled_expression(L)
        D_expr, D_unit = _scaled_expression(D)
        coordinates.extend([
            (sum(selected), 0, 1), (sum(ancestry.values()), 0, 1),
            (L_expr, L_offset, L_unit), (D_expr, D_offset, D_unit), (sum(covers.values()), 0, 1),
        ])
        coordinates.extend((-v, 0, -1) for v in (*selected, *covers.values()))

    if incumbent is not None:
        key, dag, _ = incumbent
        for i, var in enumerate(selected):
            model.AddHint(var, int(skills[i] in dag.vertices))
        for pairs, edges in ((covers, dag.edges), (ancestry, dag.transitive_closure)):
            for (u, s), var in pairs.items():
                model.AddHint(var, int((skills[u], skills[s]) in edges))
        model.Add(primary <= checked_units(exact_integer((key[0] - offset) / unit)))

    build_seconds = perf_counter() - start - validation_seconds
    bound = offset
    primary_proof = False
    completed = 0
    infeasible = False
    missing = redundant = spurious = marginals = 0
    validated = incumbent
    for coordinate, (expr, intercept, scale) in enumerate(coordinates):
        model.Minimize(expr)
        while True:
            solver = cp_model.CpSolver()
            solver.parameters.num_search_workers = num_workers
            solver.parameters.random_seed = random_seed
            if time_limit_seconds is not None:
                remaining = time_limit_seconds - search_seconds
                if remaining <= 0:
                    break
                solver.parameters.max_time_in_seconds = remaining
            if deterministic_time_limit is not None:
                # The native limit is polled at deterministic work boundaries.
                # Keep a fixed reserve across re-solves so the last one cannot
                # spend the allowance for OR-Tools' polling granularity.
                reserve = min(0.005, deterministic_time_limit / 100)
                remaining = deterministic_time_limit - reserve - deterministic_time
                if remaining <= 0:
                    break
                solver.parameters.cp_model_probing_level = 0
                solver.parameters.max_deterministic_time = remaining
            started = perf_counter()
            code = solver.Solve(model)
            search_seconds += perf_counter() - started
            response = solver.ResponseProto()
            deterministic_time += response.deterministic_time
            if code == cp_model.MODEL_INVALID:
                error = model.Validate() or response.solution_info
                if "overflow" in error.lower():
                    raise OverflowError(f"Exact CP-SAT model exceeds the integer range: {error}")
                raise RuntimeError(f"Invalid CP-SAT model: {error}")
            if code == cp_model.INFEASIBLE:
                if incumbent is not None:
                    raise RuntimeError("CP-SAT disproved an independently validated incumbent")
                infeasible = True
                break
            if coordinate == 0:
                # This is the solver's exact integer bound, before conversion
                # to the double used by BestObjectiveBound().
                bound = max(bound, offset + unit * response.inner_objective_lower_bound)
            if code == cp_model.UNKNOWN:
                break

            started = perf_counter()
            chosen_covers = {pair for pair, v in covers.items() if solver.BooleanValue(v)}
            chosen_ancestry = {pair for pair, v in ancestry.items() if solver.BooleanValue(v)}
            if lazy:
                a, b, c = _separate_closure(model, covers, ancestry, chosen_covers, chosen_ancestry, count)
                missing, redundant, spurious = missing + a, redundant + b, spurious + c
                if a or b or c:
                    validation_seconds += perf_counter() - started
                    continue
            if direct:
                cuts = _separate_marginals(
                    model, effort, covers, ancestry, chosen_covers, chosen_ancestry, support,
                )
                marginals += cuts
                if cuts:
                    validation_seconds += perf_counter() - started
                    continue
            vertices = tuple(i for i, var in enumerate(selected) if solver.BooleanValue(var))
            edges = tuple(sorted(chosen_covers))
            # Consecutive tie solves often produce the same design. Its
            # independent report still applies under the fixed input and budget.
            if validated is None or validated[0][6:] != (vertices, edges):
                dag = ScopedDAG(effort.dictionary, (skills[i] for i in vertices),
                                ((skills[u], skills[s]) for u, s in edges))
                key, report = _validated_key(effort, budgets, weights, dag)
                validated = key, dag, report
            key, dag, report = validated
            if {(effort.dictionary.index[u], effort.dictionary.index[s])
                for u, s in dag.transitive_closure} != chosen_ancestry:
                raise RuntimeError("CP-SAT ancestry disagrees with independent closure")
            if key[0] != offset + unit * solver.Value(primary):
                raise RuntimeError("CP-SAT price disagrees with independent objective")
            for index, terms, shift in ((3, L, L_offset), (4, D, D_offset)):
                if key[index] != shift + sum(coef * solver.Value(var) for var, coef in terms):
                    raise RuntimeError("CP-SAT effort disagrees with independent pricing")
            if coordinate < 6 and key[coordinate] != intercept + scale * solver.Value(expr):
                raise RuntimeError("CP-SAT coordinate disagrees with independent price")
            if incumbent is None or key < incumbent[0]:
                incumbent = key, dag, report
                incumbent_source = "solver"
            validation_seconds += perf_counter() - started
            if code == cp_model.OPTIMAL or (coordinate == 0 and bound == key[0]):
                if coordinate == 0:
                    primary_proof = True
                    bound = key[0]
                completed += 1
                model.Add(expr == solver.Value(expr))
            break
        if completed != coordinate + 1:
            break

    key, dag, report = incumbent if incumbent is not None else (None, None, None)
    if key is not None:
        if bound > key[0]:
            raise RuntimeError("CP-SAT bound exceeds an independently validated incumbent")
        primary_proof = primary_proof or bound == key[0]
    full_proof = full_key and completed == len(coordinates)
    if not allow_near_optimal and key is not None and not (full_proof if full_key else primary_proof):
        raise TimeoutError("CP-SAT returned an admissible incumbent without the requested proof")
    status = ("INFEASIBLE" if infeasible else "UNKNOWN" if key is None else
              "OPTIMAL" if primary_proof else "FEASIBLE")
    objective = key[0] if key is not None else None
    gap = (objective - bound) / max(1, abs(objective)) if objective is not None else None
    return UnifiedMIPResult(
        key is not None, primary_proof, full_proof, status, objective, None if infeasible else bound,
        gap, dag, report, key, incumbent_source, build_seconds, search_seconds, validation_seconds, perf_counter() - start,
        deterministic_time, len(model.Proto().variables), len(model.Proto().constraints),
        missing, redundant, spurious, marginals, hinge_count,
    )
