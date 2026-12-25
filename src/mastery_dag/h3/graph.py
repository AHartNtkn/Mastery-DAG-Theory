"""Partial orders, feasibility checks and exact bounded-component search."""

from dataclasses import dataclass
from itertools import combinations

from ..h1.syntax import require
from .exact import phase, type_exact_equal
from .pricing import FULL, ordered, vertex_order


def edge_order(edge):
    return tuple(map(vertex_order, edge))


def ancestors(vertices, arcs):
    """Compute closure by least-ready Kahn traversal with integer bitsets."""
    vertices = ordered(vertices)
    indices = {v: i for i, v in enumerate(vertices)}
    parents = [0] * len(vertices)
    for u, v in arcs:
        require(u in indices and v in indices and u != v, "invalid graph arc")
        parents[indices[v]] |= 1 << indices[u]
    closure = [0] * len(vertices)
    pending = (1 << len(vertices)) - 1
    while pending:
        for i, incoming in enumerate(parents):
            bit = 1 << i
            if pending & bit and not incoming & pending:
                pending ^= bit
                while incoming:
                    parent = incoming & -incoming
                    incoming ^= parent
                    closure[i] |= parent | closure[parent.bit_length() - 1]
                break
        else:
            raise ValueError("cyclic lesson order")
    return {v: frozenset(u for j, u in enumerate(vertices) if closure[i] & (1 << j))
            for i, v in enumerate(vertices)}


def reduction(closure):
    return frozenset((u, v) for v, before in closure.items() for u in before
                     if not any(u in closure[w] for w in before))


def earlier(u, v):
    return u[0] == v[0] and vertex_order(u) < vertex_order(v)


def progression(vertices):
    return {(u, v) for u in vertices for v in vertices if earlier(u, v)}


def allowed(component, vertex):
    return frozenset(u for u in component if u != vertex and not earlier(vertex, u))


@dataclass(frozen=True)
class Graph:
    vertices: tuple
    covers: tuple
    lessons: tuple
    stage: object
    edge: object
    hinge: tuple
    cost: tuple

    @property
    def tie(self):
        return (len(self.vertices), len(self.covers), tuple(map(vertex_order, self.vertices)),
                tuple(map(edge_order, self.covers)))


def inspect(image, component, vertices, covers):
    a, p = image.a, image.p
    keys = {v: v for v in component}
    require(type(vertices) is tuple and vertices == ordered(set(vertices)) and
            all(v in keys and type_exact_equal(v, keys[v]) for v in vertices),
            "invalid graph vertices")
    require(all(v in vertices for v in component if image.lessons[v].required),
            "missing obligation")
    require(type(covers) is tuple and covers == tuple(sorted(set(covers), key=edge_order)) and
            all(type(e) is tuple and len(e) == 2 and all(
                v in keys and type_exact_equal(v, keys[v]) for v in e) for e in covers),
            "invalid cover ordering")
    closure = ancestors(vertices, covers)
    require(set(covers) == reduction(closure), "covers are not the transitive reduction")
    for v in vertices:
        if v[1] != FULL:
            require((v[0], FULL) in vertices, "selected cut lacks full lesson")
        if not image.lessons[v].required:
            require(any(v in closure[u] for u in vertices if image.lessons[u].required),
                    "optional lesson does not reach an obligation")
    require(all(u in closure[v] for u, v in progression(vertices)), "invalid progression")
    lessons, hinges = [], []
    for v in vertices:
        load, witness = image.load(v, closure[v])
        require(a.cmp(load, a(p.H)) <= 0, "lesson exceeds H")
        omissions = []
        for u, target in covers:
            if target == v:
                with phase(image.check, "omission loads"):
                    omission, example = image.load(v, closure[v] - {u})
                require(a.cmp(omission, load) > 0, "non-strict cover")
                omissions.append((u, omission, example))
        lessons.append((v, ordered(closure[v]), load, witness, tuple(omissions)))
        hinges.append(a.excess(load, p.c))
    stage = p.w_stage * len(vertices)
    edge = p.w_edge * len(covers)
    hinge = a.scale(a.add(*hinges), p.gamma)
    return Graph(vertices, covers, tuple(lessons), stage, edge, hinge,
                 a.add(a(stage + edge), hinge))


def better(image, proposal, incumbent):
    if incumbent is None:
        return True
    comparison = image.a.cmp(proposal.cost, incumbent.cost)
    return comparison < 0 or comparison == 0 and proposal.tie < incumbent.tie


def small_batches(image, component, incumbent=None):
    """Enumerate selected subsets and their unique least-ready Kahn prefixes."""
    a, p = image.a, image.p
    required = frozenset(v for v in component if image.lessons[v].required)
    optional = tuple(v for v in component if v not in required)
    work = 0

    def checkpoint():
        nonlocal work
        image.check()
        work += 1
        return work % 128 == 0

    for size in range(len(optional) + 1):
        for extra in combinations(optional, size):
            if checkpoint():
                yield incumbent
            selected = required | frozenset(extra)
            if any(v[1] != FULL and (v[0], FULL) not in selected for v in selected):
                continue
            if incumbent is not None and a.cmp(a(p.w_stage * len(selected)), incumbent.cost) > 0:
                continue
            possible = {v: allowed(selected, v) for v in selected}
            optimistic = {v: image.load(v, possible[v])[0] for v in selected}
            if any(a.cmp(load, a(p.H)) > 0 for load in optimistic.values()):
                continue
            fixed = a(p.w_stage * len(selected))
            prerequisites = {v: frozenset(u for u in selected if earlier(u, v))
                             for v in selected}

            def search(prefix, closure, covers, remaining, cost):
                nonlocal incumbent
                if checkpoint():
                    yield incumbent
                suffix = []
                for v in remaining:
                    cold = image.load(v)[0]
                    cold_fails = a.cmp(cold, a(p.H)) > 0
                    incoming = int(cold_fails or bool(prerequisites[v]))
                    if cold_fails and p.w_edge:
                        for parent in image.offers[v] & possible[v]:
                            expanded = (closure[parent] if parent in closure else
                                        selected - {parent, v})
                            if a.cmp(image.load(v, expanded | {parent})[0], a(p.H)) <= 0:
                                break
                        else:
                            incoming = 2
                    optimistic_hinge = a.scale(a.excess(optimistic[v], p.c), p.gamma)
                    if incoming:
                        suffix.append(a.add(a(p.w_edge * incoming), optimistic_hinge))
                    else:
                        no_edge = a.scale(a.excess(cold, p.c), p.gamma)
                        one_edge = a.add(a(p.w_edge), optimistic_hinge)
                        suffix.append(no_edge if a.cmp(no_edge, one_edge) <= 0 else one_edge)
                if incumbent is not None and a.cmp(a.add(cost, *suffix), incumbent.cost) > 0:
                    return
                if not remaining:
                    if any(not any(v in closure[u] for u in required) for v in extra):
                        return
                    graph = inspect(image, component, ordered(selected),
                                    tuple(sorted(covers, key=edge_order)))
                    if better(image, graph, incumbent):
                        incumbent = graph
                    return
                for v in ordered(remaining):
                    if not prerequisites[v] <= closure.keys() or any(earlier(v, u) for u in prefix):
                        continue
                    candidates = ordered(image.offers[v] & closure.keys())
                    last_larger = max((i for i, u in enumerate(prefix)
                                       if vertex_order(u) > vertex_order(v)), default=-1)
                    late = frozenset(prefix[last_larger:]) if last_larger >= 0 else frozenset()

                    def parents(chosen, before, available):
                        if checkpoint():
                            yield incumbent
                        if ((not late or late.intersection(chosen)) and prerequisites[v] <= before):
                            load = image.load(v, before)[0]
                            if a.cmp(load, a(p.H)) <= 0 and all(
                                a.cmp(image.load(v, before - {u})[0], load) > 0 for u in chosen
                            ):
                                closure[v] = before
                                price = a.add(a(p.w_edge * len(chosen)),
                                              a.scale(a.excess(load, p.c), p.gamma))
                                yield from search((*prefix, v), closure, covers + tuple((u, v) for u in chosen),
                                       remaining - {v}, a.add(cost, price))
                                del closure[v]
                        if not available:
                            return
                        expanded = before.union(available, *(closure[u] for u in available))
                        if a.cmp(image.load(v, expanded)[0], a(p.H)) > 0:
                            return
                        for i, u in enumerate(available):
                            yield from parents((*chosen, u), before | closure[u] | {u},
                                    tuple(w for w in available[i + 1:]
                                          if w not in closure[u] and u not in closure[w]))

                    yield from parents((), frozenset(), candidates)

            yield from search((), {}, (), selected, fixed)
    return incumbent


def small_search(image, component):
    batches = small_batches(image, component)
    while True:
        try:
            next(batches)
        except StopIteration as completed:
            return completed.value
