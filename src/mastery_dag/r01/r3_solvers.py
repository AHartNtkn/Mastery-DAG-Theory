"""Independent exact optimizers for the finite R3 pricing tables."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm
from typing import Callable, Mapping

Exact = int | Fraction
Arc = tuple[int, int]
Key = tuple[Exact, int, int, Exact, Exact, int, tuple[int, ...], tuple[Arc, ...]]
PreparationIndex = tuple[int, int, int]


@dataclass(frozen=True, slots=True)
class Rows:
    """Compiled prices. Bits index the dictionary in increasing canonical ID order.

    Preparation rows are indexed by (repertoire, head ID, mastered predecessors).
    Demand rows contain unweighted means for repertoires passing every worst bound.
    """

    size: int
    threshold: Exact
    weights: tuple[Exact, Exact, Exact, Exact]
    load: Mapping[PreparationIndex, Exact]
    charge: Mapping[PreparationIndex, Exact]
    demands: Mapping[int, tuple[Exact, ...]]
    task_weights: tuple[Exact, ...]


@dataclass(frozen=True, slots=True)
class Leaf:
    reason: str
    detail: object = None


@dataclass(frozen=True, slots=True)
class Split:
    item: int | Arc
    absent: "Split | Leaf"
    present: "Split | Leaf"


@dataclass(frozen=True, slots=True)
class Certificate:
    rows: Rows
    tree: Split | Leaf
    winner: Key | None


def _ids(mask):
    return tuple(i for i in range(mask.bit_length()) if mask & (1 << i))


def _submasks(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


def _demand(rows, repertoire):
    return sum(weight * price for weight, price in
               zip(rows.task_weights, rows.demands[repertoire]))


def _key(rows, repertoire, predecessors, covers):
    vertices = _ids(repertoire)
    n = len(vertices)
    pairs = sum(predecessors[s].bit_count() for s in vertices)
    load = sum(rows.charge[repertoire, s, predecessors[s]] for s in vertices)
    demand = _demand(rows, repertoire)
    objective = sum(weight * coordinate for weight, coordinate in
                    zip(rows.weights, (n, pairs, load, demand)))
    return objective, n, pairs, load, demand, len(covers), vertices, tuple(sorted(covers))


def _support(rows):
    arcs = set()
    for (repertoire, head, background), cost in rows.load.items():
        for tail in _ids(repertoire & ~(background | (1 << head))):
            if rows.load[repertoire, head, background | (1 << tail)] < cost:
                arcs.add((tail, head))
    return tuple(sorted(arcs))


def _check_prices(rows):
    """Check the table assumptions used by the acquisition lower bound."""
    if type(rows.size) is not int or rows.size < 0:
        raise ValueError("Invalid dictionary size")
    if len(rows.weights) != 4 or not any(rows.weights) or not rows.task_weights:
        raise ValueError("Invalid objective weights")
    if not all(isinstance(weight, (int, Fraction)) and weight >= 0
               for weight in rows.weights):
        raise ValueError("Expected nonnegative rational objective weights")
    if any(not isinstance(weight, (int, Fraction)) or weight <= 0
           for weight in (*rows.task_weights, rows.threshold)):
        raise ValueError("Expected positive rational task weights and threshold")
    for repertoire, demands in rows.demands.items():
        if not 0 <= repertoire < 1 << rows.size or len(demands) != len(rows.task_weights):
            raise ValueError("Invalid terminal row")
        if any(not isinstance(price, (int, Fraction)) or price < 0 for price in demands):
            raise ValueError("Expected nonnegative rational task prices")
    per_head = [[] for _ in range(rows.size)]
    if rows.load.keys() != rows.charge.keys():
        raise ValueError("Readiness and overload rows differ")
    count = 0
    for repertoire in range(1 << rows.size):
        for head in _ids(repertoire):
            others = repertoire ^ (1 << head)
            for background in _submasks(others):
                index = repertoire, head, background
                raw = rows.load[index]
                charge = rows.charge[index]
                if any(not isinstance(price, (int, Fraction)) or price < 0
                       for price in (raw, charge)):
                    raise ValueError("Expected nonnegative rational preparation prices")
                for tail in _ids(others ^ background):
                    if rows.load[repertoire, head, background | (1 << tail)] > raw:
                        raise ValueError("Readiness must be antitone at fixed repertoire")
                per_head[head].append((raw, charge))
                count += 1
    if count != len(rows.load):
        raise ValueError("Unexpected preparation rows")
    for points in per_head:
        ordered = sorted(points)
        for (raw, charge), (next_raw, next_charge) in zip(ordered, ordered[1:]):
            if (raw == next_raw and charge != next_charge) or charge > next_charge:
                raise ValueError("Overload must be a nondecreasing function of readiness per head")


def branch_and_bound(rows: Rows, *, prune=True) -> Certificate:
    """Search repertoire bits, then supported Hasse arcs, recording every decision."""
    _check_prices(rows)
    rows = Rows(rows.size, rows.threshold, rows.weights, dict(rows.load), dict(rows.charge),
                dict(rows.demands), rows.task_weights)
    support = _support(rows)
    passing = sorted(rows.demands)
    incumbent = None

    def arc_leaf(repertoire, covers):
        nonlocal incumbent
        successors = [0] * rows.size
        for tail, head in covers:
            successors[tail] |= 1 << head
        for middle in _ids(repertoire):
            for tail in _ids(repertoire):
                if successors[tail] & (1 << middle):
                    successors[tail] |= successors[middle]
        if any(successors[s] & (1 << s) for s in _ids(repertoire)):
            return Leaf("cycle")
        predecessors = [0] * rows.size
        for tail in _ids(repertoire):
            for head in _ids(successors[tail]):
                predecessors[head] |= 1 << tail
        for tail, head in covers:
            if successors[tail] & predecessors[head]:
                return Leaf("redundant arc", (tail, head))
        for head in _ids(repertoire):
            if rows.load[repertoire, head, predecessors[head]] > rows.threshold:
                return Leaf("not ready", head)
        for tail, head in covers:
            background = predecessors[head]
            if rows.load[repertoire, head, background ^ (1 << tail)] <= rows.load[
                    repertoire, head, background]:
                return Leaf("no genuine help", (tail, head))
        key = _key(rows, repertoire, predecessors, covers)
        if incumbent is None or key < incumbent:
            incumbent = key
        return Leaf("feasible", key)

    def arc_search(repertoire, undecided, covers):
        if not undecided:
            return arc_leaf(repertoire, covers)
        arc, *remaining = undecided
        return Split(arc, arc_search(repertoire, remaining, covers),
                     arc_search(repertoire, remaining, (*covers, arc)))

    def repertoire_search(required, allowed):
        completions = [v for v in passing if v & required == required and v & allowed == v]
        if not completions:
            return Leaf("no passing repertoire")
        minimum_charge = 0
        for head in _ids(required):
            # Mastering every other selected graph can only lower preparation.
            best = min((rows.load[v, head, v ^ (1 << head)],
                        rows.charge[v, head, v ^ (1 << head)]) for v in completions)
            if best[0] > rows.threshold:
                return Leaf("required head not ready", head)
            minimum_charge += best[1]
        wv, _, wl, wd = rows.weights
        lower = (wv * required.bit_count() + wl * minimum_charge
                 + wd * min(_demand(rows, v) for v in completions))
        if prune and incumbent is not None and lower > incumbent[0]:
            return Leaf("strict objective bound", lower)
        undecided = allowed ^ required
        if not undecided:
            arcs = [arc for arc in support if all(required & (1 << s) for s in arc)]
            return arc_search(required, arcs, ())
        bit = undecided & -undecided
        return Split(bit.bit_length() - 1, repertoire_search(required, allowed ^ bit),
                     repertoire_search(required | bit, allowed))

    tree = repertoire_search(0, (1 << rows.size) - 1)
    return Certificate(rows, tree, incumbent)


def _covers(order):
    return tuple(sorted((tail, head) for tail, head in order
                        if not any(start == tail and (middle, head) in order
                                   for start, middle in order)))


def _order_prices(rows, repertoire, order):
    predecessors = [0] * rows.size
    for tail, head in order:
        predecessors[head] += 1 << tail
    covers = _covers(order)
    if any(rows.load[repertoire, head, predecessors[head]] > rows.threshold
           for head in _ids(repertoire)):
        return None
    if any(rows.load[repertoire, head, predecessors[head] - (1 << tail)]
           <= rows.load[repertoire, head, predecessors[head]] for tail, head in covers):
        return None
    return _key(rows, repertoire, predecessors, covers)


def _strict_orders(vertices):
    """Enumerate each strict order via incomparable or oriented unordered pairs."""
    pairs = tuple(combinations(vertices, 2))

    def visit(index, order, incomparable):
        if index == len(pairs):
            yield order
            return
        a, b = pairs[index]
        if (a, b) in order or (b, a) in order:
            yield from visit(index + 1, order, incomparable)
            return
        yield from visit(index + 1, order, incomparable | {(a, b), (b, a)})
        for tail, head in ((a, b), (b, a)):
            # The current order is already transitive. Adding one arc requires
            # exactly the cross product of its tail's past and head's future.
            starts = [tail, *(u for u, v in order if v == tail)]
            ends = [head, *(v for u, v in order if u == head)]
            implied = {(u, v) for u in starts for v in ends}
            if implied.isdisjoint(incomparable):
                yield from visit(index + 1, order | implied, incomparable)

    yield from visit(0, frozenset(), frozenset())


def _oracle_keys(rows):
    for repertoire in sorted(rows.demands):
        for order in _strict_orders(_ids(repertoire)):
            key = _order_prices(rows, repertoire, order)
            if key is not None:
                yield key


def direct_oracle(rows: Rows) -> Key | None:
    """Exhaustive strict-order oracle for small dictionaries."""
    return min(_oracle_keys(rows), default=None)


def verify_certificate(certificate: Certificate, regenerate: Callable[[], Rows]) -> Key | None:
    """Regenerate rows and replay the entire decision tree independently.

    The caller supplies the compiler entry point on the manifest. That entry point
    rebuilds the evidence and checks primitive R0 replays from fresh sources.
    """
    rows = regenerate()
    if rows != certificate.rows:
        raise ValueError("Regenerated rows differ from the certificate")
    _check_prices(rows)
    full = (1 << rows.size) - 1
    supported = sorted({
        (tail, head)
        for (mask, head, background), load in rows.load.items()
        for tail in range(rows.size)
        if tail != head and mask >> tail & 1 and not background >> tail & 1
        and rows.load[mask, head, background + (1 << tail)] < load
    })
    best = None

    def require(condition, explanation):
        if not condition:
            raise ValueError(f"Invalid R3 certificate ({explanation})")

    def check_arcs(node, mask, pending, chosen):
        nonlocal best
        if pending:
            require(isinstance(node, Split) and node.item == pending[0], "arc split")
            check_arcs(node.absent, mask, pending[1:], chosen)
            check_arcs(node.present, mask, pending[1:], chosen | {pending[0]})
            return
        require(isinstance(node, Leaf), "expected complete arc leaf")
        vertices = _ids(mask)
        order = set()
        for start in vertices:
            queue = [end for tail, end in chosen if tail == start]
            reached = set()
            while queue:
                head = queue.pop()
                if head not in reached:
                    reached.add(head)
                    queue.extend(end for tail, end in chosen if tail == head)
            order.update((start, head) for head in reached)
        cyclic = any(a == b for a, b in order)
        if cyclic:
            require(node == Leaf("cycle"), "cycle")
            return
        redundant = chosen.difference(_covers(order))
        if redundant:
            require(node.reason == "redundant arc" and node.detail in redundant,
                    "transitive redundancy")
            return
        parents = {s: sum(1 << u for u, v in order if v == s) for s in vertices}
        if node.reason == "not ready":
            require(node.detail in parents and
                    rows.load[mask, node.detail, parents[node.detail]] > rows.threshold,
                    "readiness")
            return
        if node.reason == "no genuine help":
            require(node.detail in chosen, "help arc")
            tail, head = node.detail
            held = parents[head]
            require(rows.load[mask, head, held - (1 << tail)] <= rows.load[mask, head, held],
                    "genuine help")
            return
        key = _order_prices(rows, mask, order)
        require(key is not None and node == Leaf("feasible", key), "feasible key")
        if best is None or key < best:
            best = key

    def check_repertoires(node, mask, undecided):
        completions = [mask + extra for extra in _submasks(undecided)
                       if mask + extra in rows.demands]
        if isinstance(node, Leaf):
            if node.reason == "no passing repertoire":
                require(node.detail is None and not completions, "terminal feasibility")
                return
            if node.reason == "required head not ready":
                head = node.detail
                require(bool(completions) and head in _ids(mask) and all(
                    rows.load[v, head, v - (1 << head)] > rows.threshold for v in completions),
                    "least possible full-background readiness")
                return
            if node.reason == "strict objective bound":
                require(certificate.winner is not None and best is not None and
                        bool(completions), "bound with no incumbent or passing mask")
                wv, _, wl, wd = rows.weights
                lower = (wv * len(_ids(mask))
                         + wl * sum(min(rows.charge[v, head, v - (1 << head)]
                                        for v in completions) for head in _ids(mask))
                         + wd * min(sum(w * d for w, d in
                                        zip(rows.task_weights, rows.demands[v]))
                                    for v in completions))
                require(node.detail == lower and lower > best[0], "strict objective bound")
                return
        if undecided:
            head = _ids(undecided)[0]
            require(isinstance(node, Split) and node.item == head, "repertoire split")
            remaining = undecided - (1 << head)
            check_repertoires(node.absent, mask, remaining)
            check_repertoires(node.present, mask + (1 << head), remaining)
            return
        require(mask in rows.demands, "terminal rows at arc root")
        pending = [arc for arc in supported if all(mask >> s & 1 for s in arc)]
        check_arcs(node, mask, pending, set())

    check_repertoires(certificate.tree, 0, full)
    require(best == certificate.winner, "winner")
    return best


# Use a symmetric range with headroom for the equalities fixing each optimum.
_CP_LIMIT = (1 << 62) - 1


def _integer(value):
    exact = Fraction(value)
    if exact.denominator != 1:
        raise ValueError("CP-SAT coefficient is off the exact lattice")
    if abs(exact.numerator) > _CP_LIMIT:
        raise OverflowError("Exact CP-SAT price exceeds the integer domain")
    return exact.numerator


def _price_codes(values, priced):
    distinct = sorted(set(values) | {0})
    if priced:
        scale = lcm(*(Fraction(value).denominator for value in distinct))
        return {value: _integer(value * scale) for value in distinct}, scale
    return {value: _integer(i) for i, value in enumerate(distinct)}, 1


def _linear(terms):
    _integer(sum(abs(coefficient) * maximum for coefficient, _, maximum in terms))
    return sum(_integer(coefficient) * variable for coefficient, variable, _ in terms)


def _encode_cp(rows, cp_model, *, priced):
    model = cp_model.CpModel()
    vertices = range(rows.size)
    arcs = tuple((i, j) for i in vertices for j in vertices if i != j)
    supported = set(_support(rows))
    x = tuple(model.NewBoolVar(f"x[{s}]") for s in vertices)
    y = {(i, j): model.NewBoolVar(f"y[{i},{j}]") for i in vertices for j in vertices}
    c = {(i, j): model.NewBoolVar(f"c[{i},{j}]") for i, j in arcs}
    for i in vertices:
        model.Add(y[i, i] == 0)
        for j in vertices:
            model.Add(y[i, j] <= x[i])
            model.Add(y[i, j] <= x[j])
            for k in vertices:
                model.Add(y[i, j] + y[j, k] - 1 <= y[i, k])
    for i, j in arcs:
        indirect = []
        for k in vertices:
            if k == i or k == j:
                continue
            via = model.NewBoolVar(f"via[{i},{k},{j}]")
            model.AddBoolAnd([y[i, k], y[k, j]]).OnlyEnforceIf(via)
            model.AddBoolOr([y[i, k].Not(), y[k, j].Not()]).OnlyEnforceIf(via.Not())
            indirect.append(via)
        model.AddBoolAnd([y[i, j], *(via.Not() for via in indirect)]).OnlyEnforceIf(c[i, j])
        model.AddBoolOr([y[i, j].Not(), *indirect]).OnlyEnforceIf(c[i, j].Not())
        if (i, j) not in supported:
            model.Add(c[i, j] == 0)

    phi_codes, phi_scale = _price_codes(rows.charge.values(), priced)
    phi_maxima = []
    phi_vars = []
    for s in vertices:
        incoming = tuple(i for i in vertices if i != s)
        zero = (0,) * len(incoming)
        table = []
        for mask in sorted(rows.demands):
            membership = tuple((mask >> u) & 1 for u in vertices)
            if not membership[s]:
                table.append((*membership, *zero, *zero, phi_codes[0]))
                continue
            for held in _submasks(mask - (1 << s)):
                load = rows.load[mask, s, held]
                if load > rows.threshold:
                    continue
                parents = tuple((held >> i) & 1 for i in incoming)
                saving = sum(1 << i for i in _ids(held)
                             if rows.load[mask, s, held - (1 << i)] > load)
                for covers in _submasks(saving):
                    table.append((*membership, *parents,
                                  *((covers >> i) & 1 for i in incoming),
                                  phi_codes[rows.charge[mask, s, held]]))
        maximum = max((line[-1] for line in table), default=0)
        phi = model.NewIntVar(0, maximum, f"phi[{s}]")
        model.AddAllowedAssignments([*x, *(y[i, s] for i in incoming),
                                     *(c[i, s] for i in incoming), phi], table)
        phi_vars.append(phi)
        phi_maxima.append(maximum)

    demand_vars = []
    demand_maxima = []
    demand_scales = []
    for q in range(len(rows.task_weights)):
        codes, scale = _price_codes((means[q] for means in rows.demands.values()), priced)
        maximum = max(codes.values())
        demand = model.NewIntVar(0, maximum, f"D[{q}]")
        model.AddAllowedAssignments([*x, demand], [
            (*((mask >> s) & 1 for s in vertices), codes[means[q]])
            for mask, means in sorted(rows.demands.items())
        ])
        demand_vars.append(demand)
        demand_maxima.append(maximum)
        demand_scales.append(scale)

    objectives = ()
    scales = ()
    if priced:
        booleans = len(model.Proto().variables) - len(phi_vars) - len(demand_vars)
        _integer(booleans + sum(phi_maxima) + sum(demand_maxima))
        demand_coeffs = [Fraction(w, scale)
                         for w, scale in zip(rows.task_weights, demand_scales)]
        demand_scale = lcm(*(coefficient.denominator for coefficient in demand_coeffs))
        n = sum(x)
        r = sum(y[arc] for arc in arcs)
        edges = sum(c.values())
        phi = _linear([(1, v, m) for v, m in zip(phi_vars, phi_maxima)])
        demand = _linear([(w * demand_scale, v, m) for w, v, m in
                          zip(demand_coeffs, demand_vars, demand_maxima)])
        demand_max = sum(w * demand_scale * m
                         for w, m in zip(demand_coeffs, demand_maxima))
        wv, wr, wl, wd = rows.weights
        obj_coeffs = (Fraction(wv), Fraction(wr), Fraction(wl, phi_scale),
                      Fraction(wd, demand_scale))
        obj_scale = lcm(*(coefficient.denominator for coefficient in obj_coeffs))
        objective = _linear([(w * obj_scale, variable, maximum)
                             for w, variable, maximum in
                             zip(obj_coeffs, (n, r, phi, demand),
                                 (rows.size, len(arcs), sum(phi_maxima), demand_max))])
        objectives = (objective, n, r, phi, demand, edges)
        scales = (obj_scale, 1, 1, phi_scale, demand_scale, 1)

    message = model.Validate()
    if message:
        raise RuntimeError(f"Invalid R3 CP-SAT model: {message}")
    return model, x, y, c, objectives, scales


def _decode_cp(rows, x, y, c, value):
    mask = sum(1 << s for s, var in enumerate(x) if value(var))
    predecessors = [0] * rows.size
    for (tail, head), var in y.items():
        if value(var):
            predecessors[head] |= 1 << tail
    covers = [arc for arc, var in c.items() if value(var)]
    return _key(rows, mask, predecessors, covers)


def _cp_enumerate(rows, cp_model, record):
    model, x, y, c, _, _ = _encode_cp(rows, cp_model, priced=False)

    class Solutions(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            record(_decode_cp(rows, x, y, c, self.Value))

    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1
    status = solver.Solve(model, Solutions())
    if status not in (cp_model.OPTIMAL, cp_model.INFEASIBLE):
        raise RuntimeError(f"CP-SAT did not enumerate all R3 solutions: {solver.StatusName(status)}")


def cp_sat(rows: Rows) -> Key | None:
    """Optimize each numeric coordinate exactly, then vertices and covers by ID."""
    from ortools.sat.python import cp_model

    try:
        model, x, y, c, objectives, scales = _encode_cp(rows, cp_model, priced=True)
    except OverflowError:
        winner = None

        def record(key):
            nonlocal winner
            if winner is None or key < winner:
                winner = key

        # Preserve the same Boolean and table model with symbolic price codes,
        # and enumerate its assignments with exact Python rational comparisons.
        _cp_enumerate(rows, cp_model, record)
        return winner

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    optimized = []
    for coordinate in (*objectives, *x, *(c[arc] for arc in sorted(c))):
        if len(optimized) < len(objectives):
            model.Minimize(coordinate)
        else:
            model.Maximize(coordinate)
        status = solver.Solve(model)
        if status == cp_model.INFEASIBLE and not optimized:
            return None
        if status != cp_model.OPTIMAL:
            raise RuntimeError(f"CP-SAT did not prove the R3 optimum: {solver.StatusName(status)}")
        optimum = solver.Value(coordinate)
        model.Add(coordinate == optimum)
        optimized.append(optimum)
    key = _decode_cp(rows, x, y, c, solver.Value)
    if tuple(Fraction(value, scale) for value, scale in zip(optimized, scales)) != key[:6]:
        raise RuntimeError("CP-SAT numeric coordinates differ from the decoded R3 key")
    return key


def compare_feasible_families(rows: Rows) -> frozenset[Key]:
    """Compare complete solution sets before any incumbent pruning."""
    from ortools.sat.python import cp_model

    cover_family = set()
    pending = [branch_and_bound(rows, prune=False).tree]
    while pending:
        node = pending.pop()
        if isinstance(node, Split):
            pending.extend((node.absent, node.present))
        elif node.reason == "feasible":
            cover_family.add(node.detail)
    sat_family = set()
    _cp_enumerate(rows, cp_model, sat_family.add)
    order_family = frozenset(_oracle_keys(rows))
    if cover_family != order_family or sat_family != order_family:
        raise ValueError("Feasible families differ between B&B, CP-SAT, and the strict-order oracle")
    return order_family
