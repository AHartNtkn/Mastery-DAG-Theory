"""Compile replay prices directly when projected subset tables are too wide."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import floor, gcd, lcm

from .optimize import _indices


def supports_trace_pricing(effort):
    # With no offers, the automatic floor is dominated by the prepared replay:
    # crediting the full focal invocation can only remove more actions and slots.
    return not effort.preparation.records


class TracePrices:
    """Encode certification and open execution in exact integer effort units."""

    def __init__(self, model, effort, budgets, weights, selected):
        self.model = model
        self.effort = effort
        self.budgets = budgets
        self.weights = weights
        self.selected = selected
        self.scale = lcm(*(v.denominator for v in vars(effort.params).values()))
        self.covers = {}
        self.masks = {}
        self.any_cache = {}
        self.terms = []
        self.index = {
            schema: tuple(effort.dictionary.index[s] for s in skills)
            for schema, skills in effort.dictionary.by_schema.items()
        }

    def _any(self, bits):
        key = tuple(sorted({bit.Index() for bit in bits}))
        if not key:
            return 0
        if len(key) == 1:
            return bits[0]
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
                i for i in self.index[frame.candidate]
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

    def _work(self, trace, active):
        stats = self.effort._scoped._trace(trace)
        constant = int(stats.overhead * self.scale)
        discounts = Counter()
        holdings = {}
        for frame, direct, live in zip(stats.frames, stats.direct, stats.holdings):
            for price, key in direct:
                units = int(price * self.scale)
                constant += units
                bit = self._discount(frame, key, active)
                if not isinstance(bit, int):
                    discounts[bit.Index()] += units
            for ident, key in live:
                bit = self._discount(frame, key, active)
                if not isinstance(bit, int):
                    holdings[ident] = bit.Index()

        # With the same set of discount terms, only the largest uncredited
        # load can attain the peak.
        loads = {}
        for shared, live in stats.loads:
            load = shared + len(live)
            bits = tuple(sorted(holdings[i] for i in live if i in holdings))
            loads[bits] = max(load, loads.get(bits, 0))
        floor_load = loads.get((), 0)
        relevant = [(bits, load) for bits, load in loads.items() if bits and load > floor_load]
        peak = floor_load
        if relevant:
            peak = self.model.NewIntVar(floor_load, max(load for _, load in relevant), "")
            for bits, load in relevant:
                self.model.Add(peak >= load - sum(self.model.GetBoolVarFromProtoIndex(i) for i in bits))

        return (constant - sum(coef * self.model.GetBoolVarFromProtoIndex(i) for i, coef in discounts.items())
                + int(self.effort.params.w * self.scale) * peak)

    def _fan(self, trace):
        frames = Counter(frame.candidate for frame in trace.frames())
        cues = Counter()
        for schema, count in frames.items():
            cues[schema.cue] += count
        return int(self.effort.params.lam * self.scale) * sum(
            (cues[schema.cue] - frames[schema]) * self._any([self.selected[i] for i in indices])
            for schema, indices in self.index.items() if cues[schema.cue] > frames[schema]
        )

    def _learning(self, same):
        limit = floor(self.budgets.learn_budget * self.scale)
        observed = self.effort.observed
        for s, (skill, neighbors) in enumerate(zip(self.effort.candidates, self.effort._backgrounds)):
            minimum = int(self.effort._background_cost(s, neighbors) * self.scale)
            if minimum > limit:
                self.model.Add(self.selected[s] == 0)
                continue
            active = {u: same[min(s, u), max(s, u)] for u in _indices(neighbors)}
            cost = self.model.NewIntVar(0, limit, "")
            self.model.Add(cost <= limit * self.selected[s])
            self.model.Add(cost >= minimum * self.selected[s])
            self.terms.append((cost, self.weights.w_L / self.scale))
            for context, traces in observed.replays[skill.schema].items():
                if context not in skill.contexts:
                    continue
                if len(traces) == 1:
                    self.model.Add(cost >= self._work(traces[0], active)).OnlyEnforceIf(self.selected[s])
                else:
                    routes = [self.model.NewBoolVar("") for _ in traces]
                    self.model.Add(sum(routes) == self.selected[s])
                    for route, trace in zip(routes, traces):
                        self.model.Add(cost >= self._work(trace, active)).OnlyEnforceIf(route)

    def _tasks(self):
        bounds = self.budgets.bounds_for(self.effort.observed)
        weights = self.weights.weights_for(self.effort.observed)
        for request in self.effort.requests:
            limit = floor(bounds[request] * self.scale)
            for mass, traces in zip(request.masses, self.effort.observed.target_runs[request]):
                active = dict(enumerate(self.selected))
                cost = self.model.NewIntVar(0, limit, "")
                self.terms.append((cost, self.weights.w_D * weights[request] * mass / self.scale))
                routes = []
                floors = []
                for trace in traces:
                    if trace.answer is None:
                        continue
                    covers = [self._covering(frame) for frame in trace.attempts]
                    if not all(covers):
                        continue
                    route = self.model.NewBoolVar("")
                    routes.append(route)
                    stats = self.effort._scoped._trace(trace)
                    minimum = stats.overhead + self.effort.params.w * max(shared for shared, _ in stats.loads)
                    floors.append(int(minimum * self.scale) * route)
                    for covering in covers:
                        self.model.AddBoolOr([self.selected[i] for i in covering]).OnlyEnforceIf(route)
                    self.model.Add(cost >= self._work(trace, active) + self._fan(trace)).OnlyEnforceIf(route)
                self.model.AddExactlyOne(routes)
                self.model.Add(cost >= sum(floors))

    def minimize(self, same, linear):
        self._learning(same)
        self._tasks()
        terms = [(var, weight) for var, weight in (*linear, *self.terms) if weight]
        scale = lcm(*(weight.denominator for _, weight in terms))
        integers = [int(weight * scale) for _, weight in terms]
        divisor = gcd(*integers) or 1
        coefficients = [value // divisor for value in integers]
        magnitude = sum(abs(coef) * var.Proto().domain[-1] for (var, _), coef in zip(terms, coefficients))
        if magnitude > (1 << 62) - 1:
            raise OverflowError("Exact M5 objective exceeds the CP-SAT integer range after scaling")
        objective = sum(var * coef for (var, _), coef in zip(terms, coefficients))
        self.model.Minimize(objective)
        return objective, Fraction(), Fraction(divisor, scale)
