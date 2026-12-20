"""Compile exact prompted and open replay prices in integer effort units."""

from collections import Counter
from fractions import Fraction
from math import floor, gcd, lcm

from .optimize import _indices


def exact_integer(value):
    if value.denominator != 1:
        raise ValueError("CP-SAT price is not integral on the selected lattice")
    return int(value)


def checked_units(value):
    # Leave headroom for CP-SAT linear constraints and signed domain arithmetic.
    if abs(value) > (1 << 62) - 1:
        raise OverflowError("Exact CP-SAT price exceeds the integer range after scaling")
    return value


class TracePrices:
    def __init__(self, model, effort, budgets, weights, selected, allowed):
        self.model = model
        self.effort = effort
        self.budgets = budgets
        self.weights = weights
        self.selected = selected
        self.allowed = allowed
        self.hinge_count = 0
        self.eta = effort.params.procedural_residual
        params = effort.params
        base = (params.f, params.p, params.r, params.i, params.w, params.d_W,
                params.d_R, params.k, params.c, params.s, params.lam)
        prices = (*base, *(r.credit for r in effort.preparation.records), *(
            share * price for price in base[:5] for share in (self.eta, 1 - self.eta)
        ))
        denominator = lcm(*(price.denominator for price in prices))
        self.scale = Fraction(denominator, gcd(*(exact_integer(price * denominator) for price in prices)))
        self.units = {price: checked_units(exact_integer(price * self.scale)) for price in prices}
        self.parts = {
            price: (self.units[price], self.units[(1 - self.eta) * price], self.units[self.eta * price])
            for price in base[:5]
        }
        self.covers = {}
        self.masks = {}
        self.any_cache = {}
        self.peak_cache = {}
        self.index = {
            schema: tuple(effort.dictionary.index[s] for s in skills)
            for schema, skills in effort.dictionary.by_schema.items()
        }

    def _units(self, price):
        return checked_units(exact_integer(price * self.scale))

    def _any(self, bits):
        if any(isinstance(bit, int) and bit for bit in bits):
            return 1
        key = tuple(sorted({bit.Index() for bit in bits if not isinstance(bit, int)}))
        if not key:
            return 0
        if len(key) == 1:
            return self.model.GetBoolVarFromProtoIndex(key[0])
        if key not in self.any_cache:
            active = self.model.NewBoolVar("")
            self.model.AddMaxEquality(active, [self.model.GetBoolVarFromProtoIndex(i) for i in key])
            self.any_cache[key] = active
        return self.any_cache[key]

    def _covering(self, frame):
        key = frame.candidate, frame.context, frame.outcome
        if key not in self.covers:
            dictionary = self.effort.dictionary
            self.covers[key] = tuple(
                i for i in self.index.get(frame.candidate, ())
                if (frame.context in dictionary.skills[i].contexts if frame.succeeded else
                    frame.outcome == "miss" and dictionary.full[frame.candidate] == dictionary.skills[i])
            )
        return self.covers[key]

    def _practice(self, frame, key, covered, active):
        cache_key = frame.candidate, covered, key
        if cache_key not in self.masks:
            skills = self.effort.dictionary.skills
            transfer = self.effort._scoped.transfer_keys
            self.masks[cache_key] = tuple(
                i for i in self.index[frame.candidate] if i in covered or key in transfer[skills[i]]
            )
        return self._any([active[i] for i in self.masks[cache_key] if i in active])

    def _term(self, frame, key, covered, c, active, price):
        if isinstance(c, int) and c:
            return 0, ()
        units, practice, coverage = self.parts[price]
        b = (self._practice(frame, key, covered, active)
             if practice and key is not None and frame.succeeded else c)
        # The two discounts can refer to the same OR. Aggregate both coefficients.
        discounts = []
        for bit, coefficient in ((b, practice), (c, coverage)):
            if isinstance(bit, int):
                units -= coefficient * bit
            elif coefficient:
                discounts.append((bit.Index(), coefficient))
        return units, discounts

    def _affine(self, constant, discounts):
        checked_units(constant)
        checked_units(constant - sum(coef for _, coef in discounts))
        for _, coef in discounts:
            checked_units(coef)
        return constant - sum(coef * self.model.GetBoolVarFromProtoIndex(i) for i, coef in discounts)

    def _extreme(self, values, upper, *, maximum):
        if len(values) == 1:
            return values[0]
        if all(isinstance(value, int) for value in values):
            return (max if maximum else min)(values)
        result = self.model.NewIntVar(0, checked_units(upper), "")
        add = self.model.AddMaxEquality if maximum else self.model.AddMinEquality
        add(result, values)
        return result

    def _work(self, trace, active, focal=None):
        stats = self.effort._scoped._trace(trace)
        constant = self._units(stats.overhead)
        discounts = Counter()
        holdings = {}
        width = self.effort.params.w
        for i, (frame, direct, live) in enumerate(zip(stats.frames, stats.direct, stats.holdings)):
            eligible = focal if i == 0 and focal is not None else active
            covered = self._covering(frame)
            c = self._any([eligible[j] for j in covered if j in eligible])
            for price, key in direct:
                offset, coefficients = self._term(frame, key, covered, c, eligible, price)
                constant += offset
                for bit, coefficient in coefficients:
                    discounts[bit] += coefficient
            for ident, key in live:
                holdings[ident] = self._term(frame, key, covered, c, eligible, width)

        shared_width = self.units[width]
        loads = set()
        for shared, live in stats.loads:
            load = shared_width * shared
            coefficients = Counter()
            for ident in live:
                offset, terms = holdings[ident]
                load += offset
                for bit, coefficient in terms:
                    coefficients[bit] += coefficient
            loads.add((checked_units(load), tuple(sorted(coefficients.items()))))
        floor_load = max((load for load, terms in loads if not terms), default=0)
        relevant = tuple(sorted((load, terms) for load, terms in loads if terms and load > floor_load))
        upper = max(load for load, _ in loads)
        peak = floor_load
        if relevant:
            key = floor_load, relevant
            if key not in self.peak_cache:
                peak = self.model.NewIntVar(floor_load, upper, "")
                self.model.AddMaxEquality(peak, [floor_load, *(
                    self._affine(load, terms) for load, terms in relevant
                )])
                self.peak_cache[key] = peak
            peak = self.peak_cache[key]

        upper_price = checked_units(constant + upper)
        return self._affine(constant, sorted(discounts.items())) + peak, upper_price

    def _credit(self, skill, active):
        offers = [0]
        largest = 0
        for record in self.effort.preparation.by_target[skill]:
            indices = tuple(_indices(self.effort.mask(record.background)))
            if any(i not in active for i in indices):
                continue
            credit = self._units(record.credit)
            bits = [active[i] for i in indices]
            triggered = bits[0]
            if len(bits) > 1:
                triggered = self.model.NewBoolVar("")
                for bit in bits:
                    self.model.Add(triggered <= bit)
                self.model.Add(triggered >= sum(bits) - len(bits) + 1)
            offers.append(credit * triggered)
            largest = max(credit, largest)
        return self._extreme(offers, largest, maximum=True)

    def _learning(self, ancestry, support):
        limit = floor(self.budgets.learn_budget * self.scale)
        params = self.effort.params
        routine, slope = params.routine_share, params.overload_slope
        comfort = self.scale * params.comfort_load
        m, d = comfort.numerator, comfort.denominator
        terms = []
        for s in _indices(self.allowed):
            skill = self.effort.candidates[s]
            reference = self.effort.reference_load(skill)
            r = self._units(reference)
            cap = min(limit, self._units(self.effort.learning(s, 0)))
            selected = self.selected[s]
            if cap < r:
                self.model.Add(selected == 0)
                continue
            active = {u: ancestry[u, s] for u in _indices(support[s])}
            focal = {u: v for u, v in active.items() if (
                self.effort.candidates[u].schema == skill.schema and self.effort.candidates[u].contexts < skill.contexts
            )}
            credit = self._credit(skill, active)
            entries = []
            upper = 0
            for context, traces in self.effort.observed.replays[skill.schema].items():
                if context not in skill.contexts:
                    continue
                prices, ceilings = [], []
                for trace in traces:
                    price, ceiling = self._work(trace, active, focal)
                    # Without triggered offers, adding the root certificate
                    # dominates the prompted credits on the same replay.
                    if not isinstance(credit, int) or credit:
                        automatic, automatic_ceiling = self._work(trace, {**active, s: 1})
                        ceiling = max(ceiling, automatic_ceiling)
                        price = self._extreme([automatic, price - credit], ceiling, maximum=True)
                    prices.append(price)
                    ceilings.append(ceiling)
                entry_upper = min(ceilings)
                entries.append(self._extreme(prices, entry_upper, maximum=False))
                upper = max(upper, entry_upper)
            prepared = self._extreme(entries, upper, maximum=True)
            upper = min(cap, upper)
            if upper < r:
                self.model.Add(selected == 0)
                continue
            if routine == 1 and not slope:
                cost = self.model.NewIntVar(0, upper, f"learn_{s}")
                self.model.Add(cost == prepared).OnlyEnforceIf(selected)
                self.model.Add(cost == 0).OnlyEnforceIf(selected.Not())
                terms.append((cost, 1 / self.scale))
                continue

            excess_cap = upper - r
            if routine:
                terms.append((selected, routine * reference))
            if not excess_cap:
                self.model.Add(prepared == r).OnlyEnforceIf(selected)
                continue
            excess = self.model.NewIntVar(0, excess_cap, f"learn_{s}")
            self.model.Add(excess + r == prepared).OnlyEnforceIf(selected)
            self.model.Add(excess == 0).OnlyEnforceIf(selected.Not())
            terms.append((excess, 1 / self.scale))
            if not slope or upper <= comfort:
                continue
            b = max(0, m - d * r)
            if b == 0:
                terms.append((excess, slope / self.scale))
                continue
            checked_units(d)
            checked_units(b)
            product = checked_units(d * excess_cap)
            hinge = self.model.NewIntVar(0, product - b, f"overload_{s}")
            self.model.AddMaxEquality(hinge, [0, d * excess - b])
            self.hinge_count += 1
            terms.append((hinge, slope / (self.scale * d)))
        return terms

    def _fan(self, trace, active):
        frames = Counter(frame.candidate for frame in trace.frames())
        cues = Counter()
        for schema, count in frames.items():
            cues[schema.cue] += count
        terms = [
            (self._units(self.effort.params.lam * (cues[schema.cue] - frames[schema])), bit)
            for schema, bit in active.items() if cues[schema.cue] > frames[schema]
        ]
        return sum(coef * bit for coef, bit in terms), checked_units(sum(coef for coef, _ in terms))

    def _tasks(self):
        bounds = self.budgets.bounds_for(self.effort.observed)
        weights = self.weights.weights_for(self.effort.observed)
        dictionary = self.effort.dictionary
        # Culmination includes full selection. Full credit subsumes every
        # proper scope of the same schema in open execution.
        active = {i: self.selected[i] for i in _indices(self.allowed)
                  if dictionary.full[dictionary.skills[i].schema] == dictionary.skills[i]}
        schema_bits = {dictionary.skills[i].schema: bit for i, bit in active.items()}
        terms = []
        for request in self.effort.requests:
            limit = floor(bounds[request] * self.scale)
            for mass, traces in zip(request.masses, self.effort.observed.target_runs[request]):
                routes = []
                for trace in traces:
                    if trace.answer is None:
                        continue
                    covers = [[active[i] for i in self._covering(frame) if i in active]
                              for frame in trace.attempts]
                    if not all(covers):
                        continue
                    work, work_upper = self._work(trace, active)
                    fan, fan_upper = self._fan(trace, schema_bits)
                    routes.append((covers, work + fan, checked_units(work_upper + fan_upper)))
                if not routes:
                    self.model.AddBoolOr([])
                    continue

                # All illegal routes take a sentinel strictly above every
                # legal price. With no legal route the task is infeasible.
                upper = max(route[2] for route in routes)
                sentinel = checked_units(upper + 1)
                prices = []
                legal_routes = []
                for covers, expr, ceiling in routes:
                    literals = [self._any(bits) for bits in covers]
                    legal = self.model.NewBoolVar("")
                    for literal in literals:
                        self.model.Add(legal <= literal)
                    self.model.Add(legal >= sum(literals) - len(literals) + 1)
                    legal_routes.append(legal)
                    price = self.model.NewIntVar(0, sentinel, "")
                    self.model.Add(price == expr).OnlyEnforceIf(legal)
                    self.model.Add(price <= ceiling).OnlyEnforceIf(legal)
                    self.model.Add(price == sentinel).OnlyEnforceIf(legal.Not())
                    prices.append(price)
                self.model.AddBoolOr(legal_routes)
                cost = self._extreme(prices, sentinel, maximum=False)
                self.model.Add(cost <= min(limit, upper))
                terms.append((cost, weights[request] * mass / self.scale))
        return terms

    def compile(self, ancestry, support):
        return self._learning(ancestry, support), self._tasks()
