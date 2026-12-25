"""Demand-driven repair and local moves on cover graphs."""

from functools import cmp_to_key
from itertools import combinations

from .graph import ancestors, better, edge_order, inspect, progression, reduction
from .pricing import FULL, ordered, vertex_order


class Incumbents:
    def __init__(self, image, component):
        self.image, self.component = image, component
        self.a, self.p = image.a, image.p
        self.required = frozenset(v for v in component if image.lessons[v].required)
        self.pool = frozenset(component)

    def graph(self, selected, arcs):
        return ancestors(selected, arcs | progression(selected))

    def feasible(self, selected, covers):
        try:
            return inspect(self.image, self.component, ordered(selected),
                           tuple(sorted(covers, key=edge_order)))
        except ValueError:
            return None

    def excesses(self, v, prepared):
        return self.a.add(*(self.a.excess(load, self.p.H)
                            for load, _ in self.image.loads(v, prepared)))

    def normalize_trials(self, selected, closure):
        a, image = self.a, self.image
        pending = [(selected, closure)]
        seen = set()
        incumbent = None
        for _ in range(2 * len(self.component) + 1):
            image.check()
            if not pending:
                break
            selected, closure = pending.pop()
            keep = self.required.union(*(closure[v] for v in self.required))
            closure = {v: closure[v] & keep for v in keep}
            covers = reduction(closure)
            if (keep, covers) in seen:
                continue
            seen.add((keep, covers))
            yield
            graph = self.feasible(keep, covers)
            if graph is not None:
                if better(image, graph, incumbent):
                    incumbent = graph
                continue
            for u, v in sorted(covers, key=edge_order):
                yield
                baseline = image.load(v, closure[v])[0]
                if a.cmp(image.load(v, closure[v] - {u})[0], baseline) > 0:
                    continue
                if (u, v) in progression(keep):
                    continue
                # Both deletions strictly reduce reachability.
                pending.append((keep, self.graph(keep, covers - {(u, v)})))
                relation = {(start, end) for end in closure for start in closure[end]} - {(u, v)}
                pending.append((keep, self.graph(keep, relation)))
                break
        return incumbent

    def repair_trials(self, selected=None, arcs=frozenset(), barred=frozenset(), start=0,
               preferred=frozenset()):
        selected = self.required if selected is None else frozenset(selected)
        selected |= {(v[0], FULL) for v in selected}
        if selected & barred:
            return None
        try:
            closure = self.graph(selected, arcs)
        except ValueError:
            return None
        beam = [(selected, closure)]
        seen = set()
        for _ in range(2 * len(self.component) + 1):
            next_beam = []
            incumbent = None
            for selected, closure in beam:
                self.image.check()
                yield
                target = self.worst(selected, closure)
                if target is None:
                    graph = yield from self.normalize_trials(selected, closure)
                    if graph is not None and better(self.image, graph, incumbent):
                        incumbent = graph
                    continue
                proposals = yield from self.proposal_trials(target, selected, closure, barred, preferred, start)
                if not start:
                    next_beam.extend(proposals[:1])
                else:
                    for candidate in proposals:
                        vertices, ancestors_at = candidate
                        key = vertices, reduction(ancestors_at)
                        if key not in seen:
                            seen.add(key)
                            next_beam.append(candidate)
            if incumbent is not None or not next_beam:
                return incumbent
            if start:
                next_beam.sort(key=cmp_to_key(self.compare_states))
            beam = next_beam[:8]
        return None

    def worst(self, selected, closure):
        target, worst = None, ()
        for v in ordered(selected):
            excess = self.a.excess(self.image.load(v, closure[v])[0], self.p.H)
            if self.a.cmp(excess, worst) > 0:
                target, worst = v, excess
        return target

    def compare_states(self, left, right):
        a, p, image = self.a, self.p, self.image

        def key(state):
            selected, closure = state
            covers = tuple(sorted(reduction(closure), key=edge_order))
            loads = [image.load(v, closure[v])[0] for v in ordered(selected)]
            violations = [a.excess(load, p.H) for load in loads]
            worst = max(violations, key=cmp_to_key(a.cmp))
            cost = a.add(a(p.w_stage * len(selected) + p.w_edge * len(covers)),
                         a.scale(a.add(*(a.excess(load, p.c) for load in loads)), p.gamma))
            return ((worst, a.add(*violations), cost),
                    (len(selected), len(covers), tuple(map(vertex_order, ordered(selected))),
                     tuple(map(edge_order, covers))))

        x, tie_x = key(left)
        y, tie_y = key(right)
        return (next((order for u, v in zip(x, y) if (order := a.cmp(u, v))), 0) or
                (tie_x > tie_y) - (tie_x < tie_y))

    def proposal_trials(self, target, selected, closure, barred, preferred, start):
        a, p, image = self.a, self.p, self.image
        covers = reduction(closure)
        candidates = ordered((image.offers[target] & self.pool) - barred - closure[target] -
                             {v for v in selected if target in closure[v]} - {target})
        before = image.load(target, closure[target])[0]
        total = None

        def attempt(grantors):
            nonlocal total
            image.check()
            union = selected | set(grantors) | {(v[0], FULL) for v in grantors}
            if union & barred:
                return None
            try:
                after = self.graph(union, covers | {(u, target) for u in grantors})
            except ValueError:
                return None
            if after[target] == closure[target]:
                return None
            gain = a.sub(before, image.load(target, after[target])[0])
            primary = a.sign(gain) > 0
            if not primary:
                if total is None:
                    total = self.excesses(target, closure[target])
                gain = a.sub(total, self.excesses(target, after[target]))
                if a.sign(gain) <= 0:
                    return None
            fee = p.w_stage * len(union - selected) + p.w_edge * len(reduction(after) - covers)
            return primary, gain, fee, union, after, bool(set(grantors) & preferred)

        def compare(left, right):
            primary, gain, fee, _, _, favored = left
            other_primary, other_gain, other_fee, _, _, other_favored = right
            if primary != other_primary:
                return -1 if primary else 1
            if bool(fee) != bool(other_fee):
                return 1 if fee else -1
            result = a.cmp(a.scale(other_gain, fee or 1), a.scale(gain, other_fee or 1))
            return result or int(other_favored) - int(favored)

        offset = max(0, start - 1)
        candidates = candidates[offset:] + candidates[:offset]
        proposals = []
        for grantors in ((u,) for u in candidates):
            yield
            candidate = attempt(grantors)
            if candidate is not None:
                proposals.append(candidate)
        if not proposals:
            for grantors in combinations(candidates, 2):
                yield
                candidate = attempt(grantors)
                if candidate is not None:
                    proposals.append(candidate)
        proposals.sort(key=cmp_to_key(compare))
        return [(vertices, closure) for _, _, _, vertices, closure, _ in proposals[:8]]

    def moves(self, graph):
        vertices, covers = frozenset(graph.vertices), frozenset(graph.covers)
        closure = ancestors(vertices, covers)
        for u in ordered(vertices - self.required):
            dropped = {u} | ({v for v in vertices if v[0] == u[0]} if u[1] == FULL else set())
            yield vertices - dropped, frozenset(e for e in covers if not dropped.intersection(e)), dropped
        for u, v in graph.covers:
            remaining = covers - {(u, v)}
            yield vertices, remaining, frozenset()
            yield vertices, remaining | {(v, u)}, frozenset()
            for replacement in ordered(self.image.offers[v] & self.pool - {u, v}):
                yield vertices | {replacement}, remaining | {(replacement, v)}, frozenset()
        predecessors = set()
        for v in sorted(graph.vertices, key=lambda v: (len(closure[v]), vertex_order(v))):
            parents = ordered((self.image.offers[v] & self.pool) - closure[v] - {v} -
                              {u for u in vertices if v in closure[u]})
            for u in parents:
                yield vertices | {u}, covers | {(u, v)}, frozenset()
            alternative = ordered(self.image.offers[v] & predecessors)
            predecessors.add(v)
            if len(alternative) <= 5:
                for size in range(len(alternative) + 1):
                    for subset in combinations(alternative, size):
                        if any(u in closure[w] for u in subset for w in subset):
                            continue
                        yield vertices, (frozenset(e for e in covers if e[1] != v) |
                                         {(u, v) for u in subset}), frozenset()
        for u, v in combinations(graph.vertices, 2):
            if u not in closure[v] and v not in closure[u] and not (
                self.image.offers[u] or self.image.offers[v]
            ):
                continue
            rename = {u: v, v: u}
            yield vertices, frozenset((rename.get(x, x), rename.get(y, y)) for x, y in covers), frozenset()

    def polish_trials(self, graph):
        """Yield one trial at a time, restarting on a better graph."""
        while True:
            for move in self.moves(graph):
                self.image.check()
                yield None
                proposed = yield from self.repair_trials(*move)
                if proposed is not None and better(self.image, proposed, graph):
                    graph = proposed
                    yield graph
                    break
            else:
                return
