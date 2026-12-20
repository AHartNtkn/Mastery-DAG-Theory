"""Compile exact prompted and open replay prices in integer effort units."""

from collections import Counter
from fractions import Fraction
from math import floor, gcd, lcm

from .optimize import _indices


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
        prices = [*vars(effort.params).values(), *(r.credit for r in effort.preparation.records)]
        denominator = lcm(*(price.denominator for price in prices))
        self.scale = Fraction(denominator, gcd(*(int(price * denominator) for price in prices)))
        self.covers = {}
        self.masks = {}
        self.any_cache = {}
        self.peak_cache = {}
        self.index = {
            schema: tuple(effort.dictionary.index[s] for s in skills)
            for schema, skills in effort.dictionary.by_schema.items()
        }

    def _units(self, price):
        return checked_units(int(price * self.scale))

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

    def _discount(self, frame, key, active):
        covered = self._covering(frame)
        if key is None or not frame.succeeded:
            return self._any([active[i] for i in covered if i in active])
        cache_key = frame.candidate, covered, key
        if cache_key not in self.masks:
            skills = self.effort.dictionary.skills
            transfer = self.effort._scoped.transfer_keys
            self.masks[cache_key] = tuple(
                i for i in self.index[frame.candidate] if i in covered or key in transfer[skills[i]]
            )
        return self._any([active[i] for i in self.masks[cache_key] if i in active])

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
        cleared = set()
        for i, (frame, direct, live) in enumerate(zip(stats.frames, stats.direct, stats.holdings)):
            eligible = focal if i == 0 and focal is not None else active
            for price, key in direct:
                units = self._units(price)
                bit = self._discount(frame, key, eligible)
                if isinstance(bit, int):
                    constant += units * (1 - bit)
                else:
                    constant += units
                    discounts[bit.Index()] += units
            for ident, key in live:
                bit = self._discount(frame, key, eligible)
                if not isinstance(bit, int):
                    holdings[ident] = bit.Index()
                elif bit:
                    cleared.add(ident)

        # Identical discount multisets need only the largest starting load.
        loads = {}
        for shared, live in stats.loads:
            load = shared + len(live - cleared)
            bits = tuple(sorted(holdings[i] for i in live if i in holdings))
            loads[bits] = max(load, loads.get(bits, 0))
        floor_load = loads.get((), 0)
        relevant = tuple(sorted((bits, load) for bits, load in loads.items() if bits and load > floor_load))
        upper = max(loads.values())
        peak = floor_load
        if relevant:
            key = floor_load, relevant
            if key not in self.peak_cache:
                peak = self.model.NewIntVar(floor_load, upper, "")
                self.model.AddMaxEquality(peak, [floor_load, *(
                    load - sum(self.model.GetBoolVarFromProtoIndex(i) for i in bits)
                    for bits, load in relevant
                )])
                self.peak_cache[key] = peak
            peak = self.peak_cache[key]

        width = self._units(self.effort.params.w)
        upper_price = checked_units(constant + width * upper)
        return (constant - sum(coef * self.model.GetBoolVarFromProtoIndex(i) for i, coef in discounts.items())
                + width * peak, upper_price)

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
        terms = []
        for s in _indices(self.allowed):
            skill = self.effort.candidates[s]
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
            cost = self.model.NewIntVar(0, min(limit, upper), f"learn_{s}")
            self.model.Add(cost == prepared).OnlyEnforceIf(self.selected[s])
            self.model.Add(cost == 0).OnlyEnforceIf(self.selected[s].Not())
            terms.append((cost, 1 / self.scale))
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
