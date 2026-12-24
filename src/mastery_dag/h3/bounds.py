"""Relaxation rows and exact proof checks, with HiGHS as a price proposer."""

from collections import defaultdict
from fractions import Fraction
from math import isfinite

from ..h1.syntax import require
from .exact import encode_sum, rational, type_exact_equal
from .graph import allowed, earlier, small_search
from .pricing import FULL, ordered, vertex_order


def fraction(pair):
    require(type(pair) is tuple and len(pair) == 2 and
            all(type(x) is int for x in pair) and pair[1] > 0, "invalid rational pair")
    result = Fraction(*pair)
    require(rational(result) == pair, "unreduced rational pair")
    return result


def dual_order(record):
    tag, v, args = record[:3]
    if tag in ("progression-edge", "progression-selection"):
        args = (vertex_order(args[0]),)
    if tag in ("ceiling-exclusion", "hinge-exclusion"):
        args = (tuple(map(vertex_order, args[0])), *args[1:])
    return tag, vertex_order(v), args


class Relaxation:
    def __init__(self, image, component):
        self.image = image
        self.a, self.p = image.a, image.p
        self.component = component
        self.keys = {v: v for v in component}
        self.u = {v: allowed(component, v) for v in component}
        self.cold = {}
        self.low = {}
        self.beta = {}
        self.fees = {(column, v): fee for v in component for column, fee in
                     (("y", self.p.w_stage), ("z", self.p.w_edge), ("h", self.p.gamma))}

    def valid_vertex(self, v):
        return v in self.keys and type_exact_equal(v, self.keys[v])

    def measure(self, v):
        if v not in self.low:
            self.cold[v] = self.image.load(v)[0]
            self.low[v] = self.image.load(v, self.u[v])[0]
            self.beta[v] = self.a.excess(self.low[v], self.p.c)

    def overload(self, load):
        return self.a.cmp(load, self.a(self.p.H)) > 0

    def exclusion(self, v, removed):
        return self.image.load(v, self.u[v] - frozenset(removed))[0]

    def delta(self, v, t):
        return self.a.sub(self.a.excess(t, self.p.c), self.beta[v])

    def row(self, tag, v, args):
        """Check the rule conditions and reconstruct one exact inequality."""
        require(self.valid_vertex(v) and type(args) is tuple, "invalid dual target or arguments")
        self.measure(v)
        y, z, h = ("y", v), ("z", v), ("h", v)
        if tag == "obligation":
            require(not args and self.image.lessons[v].required, "invalid obligation row")
            return {y: 1}, 1
        if tag == "upper":
            require(not args, "invalid upper row")
            return {y: -1}, -1
        if tag == "infeasible":
            require(not args and self.overload(self.low[v]), "invalid infeasible row")
            return {y: -1}, 0
        if tag == "cold-edge":
            require(not args and self.overload(self.cold[v]), "invalid cold-edge row")
            return {z: 1, y: -1}, 0
        if tag in ("progression-selection", "progression-edge"):
            require(len(args) == 1 and self.valid_vertex(args[0]) and earlier(args[0], v),
                    "invalid progression row")
            u = "y", args[0]
            if tag == "progression-selection":
                require(v[1] == FULL, "progression selection must target full")
                return {y: 1, u: -1}, 0
            return {z: 1, y: -1, u: -1}, -1
        if tag in ("ceiling-exclusion", "hinge-exclusion"):
            require(len(args) == (1 if tag == "ceiling-exclusion" else 3),
                    "invalid exclusion arguments")
            removed = args[0]
            require(type(removed) is tuple and removed == ordered(set(removed)) and
                    all(self.valid_vertex(u) and u in self.u[v] for u in removed), "invalid excluded set")
            t = self.exclusion(v, removed)
            if tag == "ceiling-exclusion":
                require(self.overload(t), "exclusion does not violate H")
                return {y: -1, **{("y", u): 1 for u in removed}}, 0
        else:
            require(tag in ("optimistic-hinge", "cold-hinge") and
                    len(args) == (1 if tag == "optimistic-hinge" else 2), "invalid hinge row")
            t = self.cold[v]
        beta = fraction(args[-1] if tag == "optimistic-hinge" else args[-2])
        require(beta >= 0 and self.a.cmp(self.a(beta), self.beta[v]) <= 0,
                "invalid beta floor")
        if tag == "optimistic-hinge":
            return {h: 1, y: -beta}, 0
        delta = fraction(args[-1])
        require(delta >= 0 and self.a.cmp(self.a(delta), self.delta(v, t)) <= 0,
                "invalid delta floor")
        coefficients = {h: 1, y: -(beta + delta)}
        if tag == "cold-hinge":
            coefficients[z] = delta
        else:
            coefficients.update((("y", u), delta) for u in removed)
        return coefficients, 0

    def check_dual(self, records, exclude=False):
        require(type(records) is tuple and records == tuple(sorted(records, key=dual_order))
                and len({rec[:3] for rec in records}) == len(records), "invalid dual ordering")
        totals = defaultdict(Fraction)
        bound = Fraction()
        for tag, v, args, raw_multiplier in records:
            self.image.check()
            multiplier = fraction(raw_multiplier)
            require(multiplier > 0, "nonpositive dual multiplier")
            coefficients, rhs = self.row(tag, v, args)
            bound += multiplier * rhs
            for column, value in coefficients.items():
                totals[column] += multiplier * value
        require(all(totals[column] <= (0 if exclude else fee) for column, fee in self.fees.items()),
                "dual exceeds a column budget")
        require(not exclude or bound > 0, "dual does not prove infeasibility")
        return self.a(bound)

    def forced_floor(self, evidence):
        image, a, p = self.image, self.a, self.p
        forced = {v for v in self.component if image.lessons[v].required}
        for pair in evidence:
            require(type(pair) is tuple and len(pair) == 2, "invalid forced-stage pair")
            target, excluded = pair
            require(self.valid_vertex(target) and self.valid_vertex(excluded) and
                    target in forced and excluded in self.u[target] and excluded not in forced
                    and self.overload(self.exclusion(target, (excluded,))), "invalid forced stage")
            forced.add(excluded)
        hinges = []
        edges = 0
        for v in ordered(forced):
            self.measure(v)
            edges += self.overload(self.cold[v]) or any(earlier(u, v) for u in forced)
            hinges.append(self.beta[v])
        return a.add(a(p.w_stage * len(forced) + p.w_edge * edges),
                     a.scale(a.add(*hinges), p.gamma))

    def seed(self):
        rows = set()
        forced = {v for v in self.component if self.image.lessons[v].required}
        singleton = defaultdict(list)
        for v in self.component:
            self.image.check()
            self.measure(v)
            rows.add(("upper", v, ()))
            if v in forced:
                rows.add(("obligation", v, ()))
            if self.overload(self.low[v]):
                rows.add(("infeasible", v, ()))
            if self.overload(self.cold[v]):
                rows.add(("cold-edge", v, ()))
            for u in ordered(self.u[v]):
                if earlier(u, v):
                    rows.add(("progression-edge", v, (u,)))
                    if v[1] == FULL:
                        rows.add(("progression-selection", v, (u,)))
            beta = rational(self.a.floor(self.beta[v]))
            delta = rational(self.a.floor(self.delta(v, self.cold[v])))
            rows.add(("optimistic-hinge", v, (beta,)))
            rows.add(("cold-hinge", v, (beta, delta)))
            for u in ordered(self.image.offers[v] & self.u[v]):
                rows.update(self.separate(v, (u,)))
                if ("ceiling-exclusion", v, ((u,),)) in rows:
                    singleton[v].append(u)
        evidence = []
        pending = list(ordered(forced))
        for v in pending:
            for u in singleton[v]:
                if u not in forced:
                    evidence.append((v, u))
                    forced.add(u)
                    pending.append(u)
        return rows, tuple(evidence)

    def separate(self, v, removed):
        self.image.check()
        t = self.exclusion(v, removed)
        if self.overload(t):
            yield "ceiling-exclusion", v, (removed,)
        delta = self.a.floor(self.delta(v, t))
        if delta:
            yield "hinge-exclusion", v, (removed, rational(self.a.floor(self.beta[v])),
                                         rational(delta))

    def repair_prices(self, rows, prices, *, exclude):
        multipliers = [max(Fraction(), Fraction(float(price))) for price in prices]
        columns = defaultdict(list)
        for i, (coefficients, _) in enumerate(rows):
            for column, value in coefficients.items():
                if value:
                    columns[column].append((i, value))
        upper = {next(iter(coefs)): i for i, (coefs, rhs) in enumerate(rows)
                 if rhs == -1 and len(coefs) == 1 and next(iter(coefs.values())) == -1}
        for column, fee in sorted(self.fees.items(), key=lambda pair: pair[0][0] == "y"):
            # Reducing h or z prices can raise usage in y columns.
            fee = 0 if exclude else fee
            used = sum(multipliers[i] * value for i, value in columns[column])
            if used > fee:
                if column[0] == "y":
                    multipliers[upper[column]] += used - fee
                else:
                    for i, _ in columns[column]:
                        multipliers[i] *= fee / used
        return multipliers

    def lp(self, rules, seconds):
        if seconds <= 0:
            return None, None
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix, vstack

        rules = tuple(sorted(rules, key=dual_order))
        rows = [self.row(*rule) for rule in rules]
        indices = {column: i for i, column in enumerate(self.fees)}
        row_ids, col_ids, data = [], [], []
        for i, (coefficients, _) in enumerate(rows):
            for column, coefficient in coefficients.items():
                row_ids.append(i)
                col_ids.append(indices[column])
                data.append(float(coefficient))
        matrix = csr_matrix((data, (row_ids, col_ids)), shape=(len(rows), len(indices)))
        rhs = [rhs for _, rhs in rows]
        opts = {"time_limit": float(seconds)}
        result = linprog(list(map(float, self.fees.values())), A_ub=-matrix,
                         b_ub=[-b for b in rhs], method="highs-ds", options=opts)
        self.image.check()
        exclude = result.status == 2
        if exclude:
            alternative = linprog([-b for b in rhs],
                                  A_ub=vstack((matrix.T, csr_matrix([[1.] * len(rows)]))),
                                  b_ub=[0] * len(indices) + [1], method="highs-ds", options=opts)
            self.image.check()
            if not alternative.success or alternative.x is None:
                return None, None
            prices = alternative.x
        else:
            if (not result.success or result.ineqlin is None or result.ineqlin.marginals is None
                    or result.x is None or not all(isfinite(float(x)) for x in result.x)):
                return None, None
            prices = -result.ineqlin.marginals
        if not all(isfinite(float(price)) for price in prices):
            return None, None
        prices = self.repair_prices(rows, prices, exclude=exclude)
        records = tuple((*rule, rational(price)) for rule, price in zip(rules, prices) if price)
        if exclude and sum(price * rhs for price, (_, rhs) in zip(prices, rows)) <= 0:
            return None, None
        value = self.check_dual(records, exclude)
        proof = ("exclude-dual" if exclude else "dual", records, value)
        primal = None if exclude else {column: Fraction(float(result.x[i]))
                                      for column, i in indices.items()}
        return proof, primal

    def additions(self, rules, primal):
        def add(v, removed):
            for rule in self.separate(v, ordered(removed)):
                coefficients, rhs = self.row(*rule)
                if sum(value * primal[column] for column, value in coefficients.items()) < rhs:
                    rules.add(rule)

        for v in self.component:
            candidates = sorted(self.image.offers[v] & self.u[v],
                                key=lambda u: (primal["y", u], vertex_order(u)))
            removed = {u for u in candidates if primal["y", u] <= 0}
            for u in (*[u for u in candidates if u not in removed], None):
                add(v, removed)
                if u is not None:
                    removed.add(u)
            removed = set(candidates)
            for u in reversed(candidates):
                smaller = removed - {u}
                if self.overload(self.exclusion(v, smaller)):
                    removed = smaller
            add(v, removed)

    def verify(self, kind, data, encoded):
        require(type(data) is tuple, "invalid proof data")
        if kind == "zero":
            require(not data, "unexpected zero proof data")
            value = ()
        elif kind == "floor":
            value = self.forced_floor(data)
        elif kind in ("small", "exclude-small"):
            require(not data and len(self.component) <= 12, "invalid small proof")
            graph = small_search(self.image, self.component)
            if kind == "exclude-small":
                require(graph is None and encoded == "infinity", "false small exclusion")
                return None
            require(graph is not None, "small proof has no feasible graph")
            value = graph.cost
        elif kind in ("dual", "exclude-dual"):
            value = self.check_dual(data, kind == "exclude-dual")
            if kind == "exclude-dual":
                require(encoded == "infinity", "invalid exclusion value")
                return None
        else:
            raise ValueError("unknown H3 bound proof kind")
        require(type_exact_equal(encoded, encode_sum(value)), "incorrect bound value")
        return value
