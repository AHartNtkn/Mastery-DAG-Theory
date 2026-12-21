"""R1a Revision 5. Align, mine, lift and reprice checked R0 derivations."""

from collections import Counter, defaultdict
from dataclasses import dataclass, fields, is_dataclass, replace
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import combinations
from time import monotonic
import tracemalloc

from .model import Atom, Term, definition, eq, instantiate, resources
from .primitive import Action, Edge, Handle, InvalidAction, ProbeCache, Read, Vertex, Wire, require
from .replay import Certificate, Renaming, replay_vertex, start, verify
from .skills import Skill, Substitution, Trial, apply_step, expansion, port_resource, receipts, trials


@dataclass(frozen=True, order=True, slots=True)
class Site:
    run: int
    indices: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Prices:
    execution: Fraction = Fraction(1)
    preparation: Fraction = Fraction(1)
    header: Fraction = Fraction(1)
    retrieval: Fraction = Fraction(3, 2)
    parameter: Fraction = Fraction(1, 16)
    guard: Fraction = Fraction(1, 16)
    success: Fraction = Fraction(1, 16)


@dataclass(frozen=True, slots=True)
class Instruction:
    """Aligned primitive IDs and, for calls, the focus, import wires and arguments."""

    vertices: tuple[int, ...]
    callee: int | None = None
    binding: tuple = ()


@dataclass(frozen=True, slots=True)
class Plan:
    library: tuple[Skill, ...]
    runs: tuple[tuple[Instruction, ...], ...]


@dataclass(frozen=True, slots=True)
class Price:
    setup: Fraction
    replay: Fraction
    unfolded: int
    reserves: dict
    definitions: tuple[Fraction, ...]
    occurrences: tuple

    @property
    def key(self):
        return self.setup + self.replay, self.unfolded


@dataclass(frozen=True, slots=True)
class Sample:
    presentation: object
    request: object
    raw: tuple
    kernel: object
    certificate: Certificate
    sinks: tuple[Wire, ...] = ()


@dataclass(slots=True)
class OpenCut:
    skill: Skill
    ports: tuple
    imports: tuple
    forward: Renaming


@dataclass(slots=True)
class Sleep:
    plan: Plan
    raw_j: int | Fraction
    j: int | Fraction
    setup: int | Fraction
    replay: int | Fraction
    sites: tuple
    counts: dict
    seconds: float
    peak_bytes: int
    completed: bool
    price: Price
    rounds: tuple
    aligned: tuple[Sample, ...]
    certificates: tuple[Certificate, ...]
    sinks: tuple

    @property
    def library(self):
        return self.plan.library

    @property
    def edges(self):
        return tuple((child, parent) for parent, s in enumerate(self.library)
                     for child in s.prerequisites)


def serial(obj):
    if isinstance(obj, tuple):
        return "tuple", tuple(map(serial, obj))
    if is_dataclass(obj):
        return type(obj).__name__, tuple(serial(getattr(obj, f.name))
                                          for f in fields(obj) if f.compare)
    return type(obj).__name__, obj


class CutRefused(ValueError):
    """A site or lift fails the structural or literal R1a checks."""


class SharedRenaming(Renaming):
    def __init__(self):
        super().__init__()
        self.terms = {}

    def map(self, value):
        if not isinstance(value, Term):
            return super().map(value)
        if value not in self.terms:
            self.terms[value] = super().map(value)
        return self.terms[value]


def kahn(inputs, keys):
    users = [[] for _ in inputs]
    indegree = list(map(len, inputs))
    for i, predecessors in enumerate(inputs):
        for predecessor in predecessors:
            users[predecessor].append(i)
    ready = [(keys[i], i) for i, degree in enumerate(indegree) if degree == 0]
    heapify(ready)
    ordered = []
    while ready:
        _, i = heappop(ready)
        ordered.append(i)
        for j in users[i]:
            indegree[j] -= 1
            if indegree[j] == 0:
                heappush(ready, (keys[j], j))
    return tuple(ordered) if len(ordered) == len(inputs) else None


def dependencies(kernel, vertices):
    result = []
    for i, vertex in enumerate(vertices):
        wires = dict.fromkeys(vertex.inputs)
        # A repeated observation can return an already allocated occurrence.
        for obj in vertex.outputs:
            if isinstance(obj, Handle) and kernel.producer[obj].event != i:
                wires[kernel.producer[obj]] = None
        result.append(tuple(wires))
    return tuple(result)


def cited(value):
    if isinstance(value, Wire):
        yield value
    elif isinstance(value, tuple):
        for item in value:
            yield from cited(item)


def fresh_order(sample, order, vertices=None):
    kernel = start(sample.presentation, sample.request, sample.raw)
    rename = SharedRenaming()
    for i, obj in enumerate(sample.kernel.sources):
        rename.bind(obj, kernel.sources[i])
        rename.wires[Wire(-1, i)] = Wire(-1, i)
    for index in order:
        if vertices is None:
            replay_vertex(kernel, rename, index, sample.kernel.vertices[index])
            continue
        # Alignment changes the transitivity depth of private joins.
        vertex = vertices[index]
        new = kernel.apply(rename.map(vertex.action))
        require(len(new.outputs) == len(vertex.outputs), "aligned result arity changed")
        for before, after in zip(vertex.outputs, new.outputs):
            if isinstance(before, (Handle, Term)):
                rename.bind(before, after)
        for i, (before, after) in enumerate(zip(vertex.outputs, new.outputs)):
            rename.bind(before, after)
            rename.wires[Wire(index, i)] = Wire(len(kernel.vertices) - 1, i)
        require(new.inputs == rename.map(vertex.inputs), "aligned wiring changed")
    require(len(set(rename.handles.values())) == len(rename.handles), "handle partition changed")
    require(len(set(rename.names.values())) == len(rename.names), "name partition changed")
    cert = sample.certificate
    certificate = Certificate(tuple(enumerate(kernel.vertices)), kernel.sources,
                              rename.map(cert.answers), rename.map(cert.goals),
                              rename.map(cert.observations))
    return kernel, certificate, rename.map(sample.sinks), rename


def align_sample(presentation, request, raw, certificate, sinks=()):
    kernel, rename = verify(presentation, request, raw, certificate)
    certificate = Certificate(tuple(enumerate(kernel.vertices)), kernel.sources,
                              rename.map(certificate.answers), rename.map(certificate.goals),
                              rename.map(certificate.observations))
    sinks = rename.map(tuple(sinks))
    sample = Sample(presentation, request, raw, kernel, certificate, sinks)
    vertices = kernel.vertices.copy()
    uses = Counter(sinks + certificate.goals + certificate.observations
                   + tuple(kernel.producer[h] for h in certificate.answers))
    for vertex in vertices:
        explicit = tuple(cited(vertex.action.args))
        uses.update(explicit)
        uses.update(w for w in vertex.inputs if w not in explicit)

    covered = set()
    for root in reversed(range(len(vertices))):
        if root in covered or vertices[root].action.op != "trans":
            continue
        joins, leaves = [root], []
        pending = list(reversed(vertices[root].action.args))
        while pending:
            wire = pending.pop()
            if (wire.event >= 0 and uses[wire] == 1
                    and vertices[wire.event].action.op == "trans"):
                joins.append(wire.event)
                pending.extend(reversed(vertices[wire.event].action.args))
            else:
                leaves.append(wire)
        covered.update(joins)
        indices = iter(sorted(joins))

        def join(left, right):
            i = next(indices)
            a = kernel.sources[left.output] if left.event < 0 else vertices[left.event].outputs[left.output]
            b = kernel.sources[right.output] if right.event < 0 else vertices[right.event].outputs[right.output]
            require(a.args[1] == b.args[0], "unaligned transitivity operands")
            vertices[i] = Vertex(Action("trans", (left, right)), (eq(a.args[0], b.args[1]),),
                                 tuple(dict.fromkeys((left, right))), 0)
            return Wire(i)

        groups = []
        previous = None
        for leaf in leaves:
            support = resources(kernel.literal(leaf).args[0]) | resources(kernel.literal(leaf).args[1])
            if groups and previous == support:
                groups[-1].append(leaf)
            else:
                groups.append([leaf])
            previous = support
        current = None
        for group in groups:
            folded = group[0]
            for leaf in group[1:]:
                folded = join(folded, leaf)
            current = folded if current is None else join(current, folded)
        require(current == Wire(root), "alignment moved a public root")
    deps = dependencies(kernel, vertices)
    order = kahn(tuple(tuple(dict.fromkeys(w.event for w in ws if w.event >= 0)) for ws in deps),
                 range(len(vertices)))
    require(order is not None, "alignment produced a cycle")
    aligned, cert, sinks, _ = fresh_order(sample, order, vertices)
    verify(presentation, request, raw, cert)
    return Sample(presentation, request, raw, aligned, cert, sinks)


def color(kernel, vertex):
    op, args = vertex.action.op, vertex.action.args
    if op in ("law", "form"):
        return op, args[0]
    if op in ("read", "define"):
        obs = vertex.outputs[0] if op == "read" else kernel.literal(args[0])
        return op, obs.kind, obs.label if obs.kind == "node" else obs.handle.type
    if op in ("follow", "subst"):
        return op, args[1]
    if op == "cong":
        changes = (args[1:],) if len(args) == 3 else args[1]
        return op, tuple(i for i, _ in changes)
    return (op,)


def open_cut(kernel, indices):
    positions = {old: new for new, old in enumerate(indices)}
    ports, imports, imported = [], [], []
    forward = SharedRenaming()
    skeletons, external = {}, set()
    probes, steps = [], []
    internal_ids = Counter()
    interned = {}

    def resource(obj):
        is_handle = isinstance(obj, Handle)
        mapping = forward.handles if is_handle else forward.names
        key = obj.id if is_handle else obj.symbol
        if key not in mapping:
            if kernel.producer[obj].event in positions:
                i = internal_ids[is_handle]
                internal_ids[is_handle] += 1
            else:
                i = -1 - len(ports)
                ports.append(obj)
                if is_handle:
                    external.add(i)
            mapping[key] = Handle(i, obj.type) if is_handle else Term("name", i, obj.sort)
        return mapping[key]

    def normalize(value):
        if isinstance(value, Handle):
            return resource(value)
        if isinstance(value, Wire):
            if value not in forward.wires:
                if value.event in positions:
                    forward.wires[value] = Wire(positions[value.event], value.output)
                else:
                    forward.wires[value] = Wire(-1, len(imports))
                    imported.append(value)
                    imports.append(None)
                    imports[forward.wires[value].output] = normalize(kernel.literal(value))
            return forward.wires[value]
        if isinstance(value, Term):
            if value not in interned:
                if value.kind == "name":
                    result = resource(value)
                else:
                    symbol = resource(kernel.handles[value.symbol]).id if value.kind == "ptr" else value.symbol
                    result = Term(value.kind, symbol, value.sort, normalize(value.args))
                interned[value] = result
            return interned[value]
        if isinstance(value, Atom):
            return Atom(value.predicate, normalize(value.args))
        if isinstance(value, Read):
            handle = resource(value.handle)
            label = (resource(Term("name", value.label, value.handle.type)).symbol
                     if value.kind == "name" else value.label)
            return Read(handle, value.kind, label)
        if isinstance(value, Edge):
            return Edge(resource(value.parent), value.index, resource(value.child))
        if isinstance(value, Action):
            return Action(value.op, normalize(value.args))
        if isinstance(value, tuple):
            return tuple(map(normalize, value))
        return value

    for i, index in enumerate(indices):
        vertex = kernel.vertices[index]
        action = normalize(vertex.action)
        out = normalize(vertex.outputs)
        for j in range(len(out)):
            forward.wires[Wire(index, j)] = Wire(i, j)
        if action.op == "form":
            skeletons[out[0].id] = tuple(skeletons.get(h.id) for h in action.args[1])
        elif action.op == "emit":
            skeletons[out[0].id] = ()
        elif action.op == "follow":
            edge = out[0]
            if edge.parent.id in external:
                probes.append(i)
                external.add(edge.child.id)
            elif skeletons.get(edge.parent.id) is not None:
                skeletons[edge.child.id] = skeletons[edge.parent.id][edge.index]
            else:
                raise CutRefused("follow through opaque local construction")
        elif action.op == "read":
            handle = out[0].handle.id
            if handle in external:
                probes.append(i)
            elif skeletons.get(handle) is None:
                raise CutRefused("read through opaque local construction")
        steps.append((action, out))
    types = tuple(("ptr", p.type) if isinstance(p, Handle) else ("name", p.sort) for p in ports)
    # The two resource classes have independent first-use orders.
    order = sorted(range(len(ports)), key=lambda i: not isinstance(ports[i], Handle))
    if order != list(range(len(ports))):
        rename = SharedRenaming()
        rename.handles = {h.id: h for h in forward.handles.values()}
        rename.names = {t.symbol: t for t in forward.names.values()}
        rename.wires = {w: w for w in forward.wires.values()}
        new_types = tuple(types[i] for i in order)
        for i, old in enumerate(order):
            obj = port_resource(i, new_types)
            if isinstance(obj, Handle):
                rename.handles[-1 - old] = obj
            else:
                rename.names[-1 - old] = obj
        imports, steps = rename.map((tuple(imports), tuple(steps)))
        forward.handles = {i: rename.map(h) for i, h in forward.handles.items()}
        forward.names = {i: rename.map(t) for i, t in forward.names.items()}
        ports, types = [ports[i] for i in order], new_types
    return OpenCut(Skill(types, tuple(imports), tuple(steps), tuple(probes)),
                   tuple(ports), tuple(imported), forward)


def mapped_child(child, cut, parent, offset):
    mapping = SharedRenaming()
    mapping.handles = {obj.id: parent.forward.handles[i] for i, obj in cut.forward.handles.items()}
    mapping.names = {obj.symbol: parent.forward.names[i] for i, obj in cut.forward.names.items()}
    mapping.wires = {w: parent.forward.wires[old] for old, w in cut.forward.wires.items()}
    ports = tuple(mapping.map(port_resource(i, child.ports)) for i in range(len(child.ports)))
    imports = tuple(mapping.wires[Wire(-1, i)] for i in range(len(child.imports)))
    return (offset, imports, mapping.map(child.imports), mapping.map(child.steps)), ports


def literal(skill, wire):
    return skill.imports[wire.output] if wire.event < 0 else skill.steps[wire.event][1][wire.output]


def bind_terms(pattern, concrete, expected_support, actual_slots=()):
    bindings = {}
    matched = set()
    supports = {}

    def symbolic_support(term):
        if term not in supports:
            supports[term] = (frozenset(actual_slots[term.symbol][1]) if term.kind == "slot" else
                              resources(term).union(*(symbolic_support(arg) for arg in term.args)))
        return supports[term]

    def match(a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, Term):
            if a.kind == "slot":
                return a.sort == b.sort and bindings.setdefault(a.symbol, b) == b
            pair = a, b
            if pair not in matched:
                if (a.kind, a.symbol, a.sort) != (b.kind, b.symbol, b.sort) or not match(a.args, b.args):
                    return False
                matched.add(pair)
            return True
        if isinstance(a, Atom):
            return a.predicate == b.predicate and match(a.args, b.args)
        if isinstance(a, Action):
            return a.op == b.op and match(a.args, b.args)
        if isinstance(a, tuple):
            return len(a) == len(b) and all(match(x, y) for x, y in zip(a, b))
        return a == b

    if (not match(pattern, concrete) or len(bindings) != len(expected_support)
            or any(frozenset(support) != symbolic_support(bindings[i])
                   for i, support in enumerate(expected_support))):
        raise CutRefused("literal expansion or slot support differs")
    return tuple(bindings[i] for i in range(len(bindings)))


def cut_terms(skill, cut):
    if (skill.ports, skill.probes) != (cut.skill.ports, cut.skill.probes):
        raise CutRefused("resource or probe partition differs")
    return bind_terms((skill.imports, skill.steps), (cut.skill.imports, cut.skill.steps),
                      tuple(support for _, support in skill.slots))


def child_reference(skill, child, callee, context, ports):
    offset, wires, imports, steps = context
    resources_by_id = {-1 - i: obj for i, obj in enumerate(ports)}
    support = tuple(tuple((kind, (resources_by_id[index].id if kind == "ptr"
                                 else resources_by_id[index].symbol), sort)
                          for kind, index, sort in items) for _, items in child.slots)
    terms = bind_terms((imports, steps),
                       (tuple(literal(skill, wire) for wire in wires),
                        skill.steps[offset:offset + len(steps)]), support, skill.slots)
    return offset, callee, ports, wires, terms


def crossing(deps, vertices):
    inside = set(vertices)
    return tuple(dict.fromkeys(w for v in vertices for w in deps[v] if w.event not in inside))


def quotient(instructions, deps, packs):
    """Contract disjoint packs. Return members in the new Kahn order."""
    groups = list(packs)
    assigned = {v for members in packs for v in members}
    groups.extend((i,) for i in range(len(instructions)) if i not in assigned)
    ids = {v: i for i, members in enumerate(groups) for v in members}
    inputs = tuple(tuple(dict.fromkeys(ids[u] for v in members for u in deps[v]
                                      if ids[u] != i))
                   for i, members in enumerate(groups))
    keys = [min(min(instructions[v].vertices) for v in members) for members in groups]
    order = kahn(inputs, keys)
    return None if order is None else tuple(groups[i] for i in order)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@dataclass(slots=True)
class Graph:
    instructions: tuple[Instruction, ...]
    inputs: tuple
    colors: tuple
    local_handle_sources: tuple[frozenset[int], ...]

    def acyclic_pack(self, sites):
        if len(sites) == 1:
            return True
        return quotient(self.instructions, self.inputs, tuple(s.indices for s in sites)) is not None

    def sites(self, run):
        ancestors = []
        inference = []
        seen = set()

        def propose(order):
            if len(order) >= 2 and order not in seen:
                seen.add(order)
                yield Site(run, order)

        for v, parents in enumerate(self.inputs):
            cone = 1 << v
            infer = 1 << v if self.colors[v][0] in ("law", "refl", "sym", "trans", "cong", "subst") else 0
            for u in parents:
                cone |= ancestors[u]
                if infer:
                    infer |= inference[u]
            ancestors.append(cone)
            inference.append(infer)
            masks = (cone, *(cone & ~ancestors[u] for u in bits(cone ^ (1 << v))), infer)
            for mask in dict.fromkeys(masks):
                if mask.bit_count() < 2:
                    continue
                # A cycle exists exactly when a crossing predecessor has a selected ancestor.
                if any(ancestors[u] & mask for i in bits(mask)
                       for u in self.inputs[i] if not mask & (1 << u)):
                    continue
                order, visited = [], set()
                pending = [(v, False)]
                while pending:
                    i, post = pending.pop()
                    if post:
                        order.append(i)
                    elif i not in visited:
                        visited.add(i)
                        pending.append((i, True))
                        pending.extend((u, False) for u in reversed(self.inputs[i]) if mask & (1 << u))
                yield from propose(tuple(order))
            yield from propose(tuple(range(v + 1)))


def local_handle_sources(kernel):
    """Find producers of nonprompt handles mentioned by each primitive step."""
    prompt = set(kernel.roots)
    for vertex in kernel.vertices:
        if vertex.action.op == "follow":
            edge = vertex.outputs[0]
            if edge.parent in prompt:
                prompt.add(edge.child)
    local = {h: wire.event for h, wire in kernel.producer.items()
             if isinstance(h, Handle) and h not in prompt}

    def handles(value):
        if isinstance(value, Handle):
            yield value
        elif isinstance(value, Term):
            yield from (kernel.handles[i] for kind, i, _ in resources(value) if kind == "ptr")
        elif isinstance(value, Atom):
            yield from handles(value.args)
        elif isinstance(value, Read):
            yield value.handle
        elif isinstance(value, Edge):
            yield value.parent
            yield value.child
        elif isinstance(value, Wire):
            yield from handles(kernel.literal(value))
        elif isinstance(value, tuple):
            for item in value:
                yield from handles(item)

    return tuple(frozenset(local[h] for h in handles((v.action.args, v.outputs)) if h in local)
                 for v in kernel.vertices)


def graph_for(sample, instructions, deps, local_sources):
    owner = {v: i for i, instruction in enumerate(instructions) for v in instruction.vertices}
    inputs = tuple(tuple(dict.fromkeys(owner[w.event] for w in crossing(deps, node.vertices)
                                      if w.event >= 0)) for node in instructions)
    colors = tuple(("call", node.callee) if node.callee is not None
                   else color(sample.kernel, sample.kernel.vertices[node.vertices[0]])
                   for node in instructions)
    # Each current instruction owns its entire primitive expansion, including calls.
    local_owners = tuple(frozenset(owner[w] for v in node.vertices for w in local_sources[v])
                         for node in instructions)
    return Graph(instructions, inputs, colors, local_owners)


def mine(graphs, checkpoint, counts):
    buckets = defaultdict(list)
    for run, graph in enumerate(graphs):
        for site in graph.sites(run):
            selected = set(site.indices)
            if any(not graph.local_handle_sources[i] <= selected for i in site.indices):
                continue
            buckets[tuple(graph.colors[i] for i in site.indices)].append(site)
            counts["sites"] += 1

    def feasible(kept, candidate):
        same_run = [s for s in kept if s.run == candidate.run]
        return (all(not set(s.indices).intersection(candidate.indices) for s in same_run)
                and graphs[candidate.run].acyclic_pack((*same_run, candidate)))

    packs = []
    for bucket in buckets.values():
        checkpoint()
        if len(bucket) < 2:
            continue
        bucket.sort()
        keep = []
        for site in bucket:
            if feasible(keep, site):
                keep.append(site)
        proposals = [tuple(keep)] if len(keep) > 2 else []
        for a, b in combinations(bucket, 2):
            checkpoint()
            if feasible((a,), b):
                proposals.append((a, b))
        m = sum(len(graphs[bucket[0].run].instructions[i].vertices) for i in bucket[0].indices)
        packs.extend((-(len(pack) - 1) * (m - 1), -len({s.run for s in pack}), -m, pack)
                     for pack in proposals)
    packs.sort()
    counts["packs"] += len(packs)
    return [p[-1] for p in packs]


def site_vertices(graphs, site):
    return tuple(v for i in site.indices for v in graphs[site.run].instructions[i].vertices)


def contract(plan, graphs, pack, definition, cuts):
    runs = list(plan.runs)
    callee = len(plan.library)
    bindings = {site: concrete_binding(definition, cut) for site, cut in zip(pack, cuts, strict=True)}
    for run in sorted({s.run for s in pack}):
        graph = graphs[run]
        sites = {s.indices for s in pack if s.run == run}
        order = quotient(graph.instructions, graph.inputs, tuple(sorted(sites)))
        if order is None:
            raise CutRefused("simultaneous quotient is cyclic")
        runs[run] = tuple(Instruction(site_vertices(graphs, Site(run, group)), callee,
                                     bindings[Site(run, group)])
                          if group in sites else graph.instructions[group[0]] for group in order)
    return Plan((*plan.library, definition), tuple(runs))


class LiftEquations:
    """Sorted first-order equations linking every explicit field to its producer."""

    def __init__(self, cuts, presentation):
        self.concrete = tuple(cut.skill for cut in cuts)
        self.presentation = presentation
        self.next_id = 0
        self.solutions = {}
        self.observed = {}
        self.imports = [None] * len(self.concrete[0].imports)

    def unknown(self, sort):
        term = Term("meta", self.next_id, sort)
        self.next_id += 1
        return term

    def dereference(self, term):
        while term in self.solutions:
            term = self.solutions[term]
        return term

    def occurs(self, variable, term):
        pending, seen = [term], set()
        while pending:
            current = self.dereference(pending.pop())
            if current == variable:
                return True
            if current not in seen:
                seen.add(current)
                pending.extend(current.args)
        return False

    def unify(self, left, right):
        pending = [(left, right)]
        seen = set()
        while pending:
            left, right = (self.dereference(t) for t in pending.pop())
            if left == right or (left, right) in seen:
                continue
            seen.add((left, right))
            if left.sort != right.sort:
                raise CutRefused
            if right.kind == "meta" and left.kind != "meta":
                left, right = right, left
            if left.kind == "meta":
                if self.occurs(left, right):
                    raise CutRefused
                self.solutions[left] = right
            elif self.head(left) == self.head(right):
                pending.extend(zip(left.args, right.args))
            else:
                raise CutRefused

    @staticmethod
    def head(term):
        return term.kind, term.symbol, term.sort, len(term.args)

    def common_head(self, vector):
        first = vector[0]
        if any(self.head(t) != self.head(first) for t in vector[1:]):
            raise CutRefused
        return first

    def inspect(self, term, vector):
        first = self.common_head(vector)
        skeleton = Term(first.kind, first.symbol, first.sort,
                        tuple(self.unknown(t.sort) for t in first.args))
        self.unify(term, skeleton)
        return skeleton

    def zip_field(self, vector):
        first = vector[0]
        if any(type(v) is not type(first) for v in vector[1:]):
            raise CutRefused
        if isinstance(first, Term):
            if any(t.sort != first.sort for t in vector[1:]):
                raise CutRefused
            unknown = self.unknown(first.sort)
            self.observed[unknown] = vector
            return unknown
        if isinstance(first, Atom):
            if any(a.predicate != first.predicate for a in vector[1:]):
                raise CutRefused
            return Atom(first.predicate, self.zip_field(tuple(a.args for a in vector)))
        if isinstance(first, Action):
            if any(a.op != first.op for a in vector[1:]):
                raise CutRefused
            if first.op == "emit":
                if any(a != first for a in vector[1:]):
                    raise CutRefused
                return first
            return Action(first.op, self.zip_field(tuple(a.args for a in vector)))
        if isinstance(first, tuple):
            if any(len(v) != len(first) for v in vector[1:]):
                raise CutRefused
            return tuple(self.zip_field(column) for column in zip(*vector))
        if any(v != first for v in vector[1:]):
            raise CutRefused
        if isinstance(first, Wire) and first.event == -1 and self.imports[first.output] is None:
            self.imports[first.output] = self.zip_field(
                tuple(skill.imports[first.output] for skill in self.concrete))
        return first

    @staticmethod
    def literal(wire, imports, steps):
        return imports[wire.output] if wire.event == -1 else steps[wire.event][1][wire.output]

    def constrain(self, pattern, target):
        if type(pattern) is not type(target):
            raise CutRefused
        if isinstance(pattern, Term):
            self.unify(pattern, target)
        elif isinstance(pattern, (Atom, Action)):
            identity = "predicate" if isinstance(pattern, Atom) else "op"
            if getattr(pattern, identity) != getattr(target, identity):
                raise CutRefused
            self.constrain(pattern.args, target.args)
        elif isinstance(pattern, tuple):
            if len(pattern) != len(target):
                raise CutRefused
            for left, right in zip(pattern, target):
                self.constrain(left, right)
        elif pattern != target:
            raise CutRefused

    def zip_steps(self):
        steps = []
        for instructions in zip(*(skill.steps for skill in self.concrete)):
            action = self.zip_field(tuple(a for a, _ in instructions))
            if any(len(out) != len(instructions[0][1]) for _, out in instructions):
                raise CutRefused
            outputs = []
            for column in zip(*(out for _, out in instructions)):
                first = column[0]
                if isinstance(first, Term) and first.kind == "name":
                    if any(t != first for t in column[1:]):
                        raise CutRefused
                    outputs.append(first)
                else:
                    outputs.append(self.zip_field(column))
            steps.append((action, tuple(outputs)))
        for i, value in enumerate(self.imports):
            if value is None:
                self.imports[i] = self.zip_field(tuple(s.imports[i] for s in self.concrete))
        return tuple(steps)

    def add_rules(self, steps):
        def literal(wire):
            return self.literal(wire, self.imports, steps)

        def concrete_literals(wire):
            return tuple(self.literal(wire, s.imports, s.steps) for s in self.concrete)

        for index, (action, outputs) in enumerate(steps):
            op, args = action.op, action.args
            if op == "define":
                read, edges, argument = args
                observation = literal(read)
                handle = observation.handle
                representation = self.presentation.representation
                type_ = representation.types[handle.type]
                left = Term("ptr", handle.id, type_.value,
                            () if argument is None else (argument,))
                if observation.kind == "name":
                    right = Term("name", observation.label, type_.value)
                else:
                    ctor = representation.constructors[observation.label]
                    children = tuple(literal(e).child for e in edges)
                    right = definition(ctor.body, tuple(
                        (h.id, representation.types[h.type].value) for h in children), argument)
                self.constrain(outputs, (eq(left, right),))
            elif op == "law":
                law_id, terms, premises = args
                law = self.presentation.theory.laws[law_id]
                binding = {v.symbol: t for v, t in zip(law.universals, terms)}
                self.constrain(tuple(literal(w) for w in premises),
                               tuple(instantiate(atom, binding) for atom in law.premises))
                count = len(law.witnesses)
                binding.update((v.symbol, t) for v, t in zip(law.witnesses, outputs[:count]))
                self.constrain(outputs[count:], tuple(instantiate(a, binding) for a in law.head))
            elif op == "refl":
                (term,) = args
                self.constrain(outputs, (eq(term, term),))
            elif op == "sym":
                left, right = literal(args[0]).args
                self.constrain(outputs, (eq(right, left),))
            elif op == "trans":
                left, middle = literal(args[0]).args
                other, right = literal(args[1]).args
                self.unify(middle, other)
                self.constrain(outputs, (eq(left, right),))
            elif op == "cong":
                changes = (args[1:],) if len(args) == 3 else args[1]
                source = self.inspect(args[0], tuple(s.steps[index][0].args[0]
                                                    for s in self.concrete))
                result = list(source.args)
                for position, wire in changes:
                    left, right = literal(wire).args
                    self.unify(source.args[position], left)
                    result[position] = right
                self.constrain(outputs, (eq(source, Term(source.kind, source.symbol,
                                                         source.sort, tuple(result))),))
            elif op == "subst":
                source, path, wire = args
                left, right = literal(wire).args
                before = literal(source)
                observed = concrete_literals(source)

                def rewrite(term, vector, tail):
                    if not tail:
                        self.unify(term, left)
                        return right
                    constructor = self.inspect(term, vector)
                    position = tail[0]
                    result = list(constructor.args)
                    result[position] = rewrite(result[position],
                                               tuple(t.args[position] for t in vector), tail[1:])
                    return Term(constructor.kind, constructor.symbol, constructor.sort,
                                tuple(result))

                position = path[0]
                result = list(before.args)
                result[position] = rewrite(result[position],
                                           tuple(a.args[position] for a in observed), path[1:])
                self.constrain(outputs, (Atom(before.predicate, tuple(result)),))

    def add_child(self, steps, offset, wires, imports, child_steps):
        terms = {}

        def fresh(value):
            if isinstance(value, Term):
                if value not in terms:
                    terms[value] = (self.unknown(value.sort) if value.kind == "slot" else
                                    Term(value.kind, value.symbol, value.sort, fresh(value.args)))
                return terms[value]
            if isinstance(value, Atom):
                return Atom(value.predicate, fresh(value.args))
            if isinstance(value, Action):
                return Action(value.op, fresh(value.args))
            if isinstance(value, tuple):
                return tuple(map(fresh, value))
            return value

        for wire, pattern in zip(wires, imports):
            self.constrain(self.literal(wire, self.imports, steps), fresh(pattern))
        self.constrain(steps[offset:offset + len(child_steps)], fresh(child_steps))

    def vectors(self):
        vectors = {}
        checked = set()
        pending = list(reversed(tuple(self.observed.items())))
        while pending:
            term, column = pending.pop()
            term = self.dereference(term)
            if term.kind == "meta":
                if vectors.setdefault(term, column) != column:
                    raise CutRefused
            else:
                first = self.common_head(column)
                if self.head(first) != self.head(term):
                    raise CutRefused
                key = term, column
                if key not in checked:
                    checked.add(key)
                    pending.extend(zip(term.args, zip(*(t.args for t in column))))
        return vectors

    def abstract(self, steps, outer_first):
        vectors = self.vectors()
        slots, slot_vectors = [], []
        generalized, solved, interned, imports = {}, {}, {}, {}

        def intern(kind, symbol, sort, args):
            key = kind, symbol, sort, args
            if key not in interned:
                interned[key] = Term(kind, symbol, sort, args)
            return interned[key]

        def generalize(vector):
            if vector not in generalized:
                generalized[vector] = abstract_vector(vector)
            return generalized[vector]

        def abstract_vector(vector):
            first = vector[0]
            if all(t == first for t in vector[1:]):
                return first
            head_agrees = all(self.head(t) == self.head(first) for t in vector[1:])
            support = resources(first)
            can_abstract = (all(resources(t) == support and t.sort == first.sort
                                for t in vector[1:]) and not any(i >= 0 for _, i, _ in support))
            if can_abstract and (outer_first or not head_agrees):
                slot = Term("slot", len(slots), first.sort)
                slots.append((first.sort, tuple(sorted(support))))
                slot_vectors.append(vector)
                return slot
            if not head_agrees:
                raise CutRefused
            return intern(first.kind, first.symbol, first.sort,
                          tuple(generalize(column) for column in zip(*(t.args for t in vector))))

        def resolve(value):
            if isinstance(value, Term):
                term = self.dereference(value)
                if term not in solved:
                    solved[term] = (generalize(vectors[term]) if term.kind == "meta" else
                                    intern(term.kind, term.symbol, term.sort, resolve(term.args)))
                return solved[term]
            if isinstance(value, Wire) and value.event == -1:
                if value.output not in imports:
                    imports[value.output] = resolve(self.imports[value.output])
            if isinstance(value, Atom):
                return Atom(value.predicate, resolve(value.args))
            if isinstance(value, Action):
                return Action(value.op, resolve(value.args))
            if isinstance(value, tuple):
                return tuple(map(resolve, value))
            return value

        result = resolve(steps)
        for i, literal in enumerate(self.imports):
            if i not in imports:
                imports[i] = resolve(literal)
        bindings = tuple({i: vector[site] for i, vector in enumerate(slot_vectors)}
                         for site in range(len(self.concrete)))
        return tuple(imports[i] for i in range(len(imports))), result, tuple(slots), bindings


def lift(cuts, presentation, outer_first, children=()):
    """Lift one whole pack under one of the two term abstraction policies."""
    first = cuts[0].skill
    if any((cut.skill.ports, cut.skill.probes, len(cut.skill.imports), len(cut.skill.steps))
           != (first.ports, first.probes, len(first.imports), len(first.steps)) for cut in cuts[1:]):
        raise CutRefused
    equations = LiftEquations(cuts, presentation)
    steps = equations.zip_steps()
    equations.add_rules(steps)
    for child in children:
        equations.add_child(steps, *child)
    imports, steps, slots, bindings = equations.abstract(steps, outer_first)
    return Skill(first.ports, imports, steps, first.probes, slots), bindings


def concrete_binding(skill, cut):
    terms = cut_terms(skill, cut)
    ports = tuple((port_resource(i, skill.ports), obj) for i, obj in enumerate(cut.ports))
    mapping = Substitution(ports)
    return cut.ports, cut.imports, tuple(map(mapping.map, terms))


def actual_trial(skill, binding):
    focus, imports, terms = binding
    ports = tuple((port_resource(i, skill.ports), obj) for i, obj in enumerate(focus))
    return Trial(ports, imports, dict(enumerate(terms)), ProbeCache())


def actual_guard(skill, prefix, trial):
    mapping = trial.mapping()
    require(len(set(trial.imports)) == len(trial.imports), "import receipt partition merged")
    for pattern, wire in zip(skill.imports, trial.imports):
        require(wire.event < len(prefix.vertices) and prefix.literal(wire) == mapping.map(pattern),
                "chosen import is unavailable or differs")
    if skill.probes:
        private = prefix.fork(trial.probe_cache)
        for i in skill.probes:
            apply_step(private, mapping, i, skill.steps[i])


def rigid_replay(skill, prefix, trial):
    symbolic = prefix.fork()
    rigid = {i: Term("fun", ("R1a slot", i), sort)
             for i, (sort, _) in enumerate(skill.slots)}
    if rigid:
        symbolic.theory = replace(symbolic.theory, functions=symbolic.theory.functions |
                                  {t.symbol: ((), t.sort) for t in rigid.values()})
        sm = trial.mapping(rigid)
        for obj, wire in zip(skill.imports, trial.imports):
            value = sm.map(obj)
            if wire.event < 0:
                sources = list(symbolic.sources)
                sources[wire.output] = value
                symbolic.sources = tuple(sources)
            else:
                vertex = symbolic.vertices[wire.event]
                outputs = list(vertex.outputs)
                outputs[wire.output] = value
                symbolic.vertices[wire.event] = replace(vertex, outputs=tuple(outputs))
    expansion(skill, symbolic, trial, rigid)


def written_runs(plan):
    return tuple(tuple((i, node.callee) for i, node in enumerate(run) if node.callee is not None)
                 for run in plan.runs)


def expanded_mapping(kernel, cut, trial):
    mapping = trial.mapping()
    mapping.handles.update((h.id, kernel.handles[old]) for old, h in cut.forward.handles.items())
    names = {name.symbol: name for name in kernel.producer if isinstance(name, Term)}
    mapping.names.update((name.symbol, names[old]) for old, name in cut.forward.names.items())
    mapping.wires.update((w, old) for old, w in cut.forward.wires.items())
    return mapping


def raw_body_size(skill, library):
    return len(skill.steps) - sum(len(library[child].steps) for _, child, _, _, _ in skill.calls)


def reprice(samples, plan, prices=Prices(), weights=None, checkpoint=lambda: None, rigid=None,
            *, observe=None):
    """Charge every unfolding at the concrete primitive prefix.

    Run owners are numbered -1, -2, etc. Definition references are keyed by
    expanded offset, and run references by written instruction index.
    """
    if weights is None:
        weights = (1,) * len(samples)
    reserves = {}
    occurrences = []
    buckets = defaultdict(list)
    for i, skill in enumerate(plan.library):
        buckets[skill.bucket].append((i, skill))

    for run, (sample, nodes) in enumerate(zip(samples, plan.runs, strict=True)):
        checkpoint()
        order = tuple(v for node in nodes for v in node.vertices)
        if order == tuple(range(len(sample.kernel.vertices))):
            kernel = sample.kernel
            rename = None
        else:
            kernel, _, _, rename = fresh_order(sample, order)
        entries = defaultdict(list)
        position = 0
        for index, node in enumerate(nodes):
            if node.callee is not None:
                binding = rename.map(node.binding) if rename is not None else node.binding
                entries[position].append((((-1 - run, index),), node.callee, binding))
            position += len(node.vertices)
        if not entries:
            continue
        prefix = start(sample.presentation, sample.request, sample.raw)
        staged_probes = {}
        for position, vertex in enumerate(kernel.vertices):
            if position in entries:
                observed = None
                pending = entries.pop(position)
                for path, callee, binding in pending:
                    reference = path[-1]
                    checkpoint()
                    skill = plan.library[callee]
                    cut = open_cut(kernel, tuple(range(position, position + len(skill.steps))))
                    inferred = concrete_binding(skill, cut)
                    require(binding == inferred, "written call wiring differs")
                    trial = actual_trial(skill, inferred)
                    actual_guard(skill, prefix, trial)
                    if callee == rigid or observe is not None:
                        rigid_replay(skill, prefix, trial)
                    price = prices.retrieval + prices.success
                    passing = [callee]
                    for other, competitor in buckets[skill.bucket]:
                        price += prices.parameter * competitor.p + prices.guard * competitor.g
                        if other == callee:
                            continue
                        if observed is None:
                            observed = receipts(prefix)
                        if next(trials(competitor, prefix, cut.ports, observed, checkpoint), None) is not None:
                            price += prices.success
                            passing.append(other)
                    if observe is not None:
                        observe(run, position, path, callee,
                                tuple(i for i, _ in buckets[skill.bucket]), tuple(sorted(passing)))
                    reserves[reference] = max(reserves.get(reference, price), price)
                    occurrences.append((run, position, reference, callee, price))
                    for probe in skill.probes:
                        staged_probes.setdefault(position + probe, trial.probe_cache)
                    if skill.calls:
                        mapping = expanded_mapping(kernel, cut, trial)
                        for offset, child, ports, wires, terms in skill.calls:
                            entry = (path + ((callee, offset),), child, mapping.map((ports, wires, terms)))
                            (pending if offset == 0 else entries[position + offset]).append(entry)
            if position in staged_probes:
                prefix = prefix.fork(staged_probes.pop(position))
                prefix.apply(vertex.action)
                prefix.clear_probe_cache()
                continue
            prefix.apply(vertex.action)

    definitions = tuple(prices.header + prices.preparation * raw_body_size(skill, plan.library)
                        + sum(reserves[i, offset] for offset, _, _, _, _ in skill.calls)
                        for i, skill in enumerate(plan.library))
    replay = sum(weight * (prices.execution * sum(v.callee is None for v in nodes)
                           + sum(reserves[-1 - run, i] for i, v in enumerate(nodes)
                                 if v.callee is not None))
                 for run, (nodes, weight) in enumerate(zip(plan.runs, weights, strict=True)))
    return Price(sum(definitions, Fraction()), replay, len(occurrences),
                 reserves, definitions, tuple(occurrences))


def definition_invariants(skill):
    class OpenLiterals:
        @staticmethod
        def literal(wire):
            return literal(skill, wire)
    colors = Counter(color(OpenLiterals(), Vertex(action, out, (), 0))
                     for action, out in skill.steps)
    return frozenset(colors.items()), skill.p, skill.g, skill.bucket


def lift_pack(samples, plan, graphs, pack, cache):
    cuts, children = [], []
    for site in pack:
        kernel = samples[site.run].kernel
        try:
            if site not in cache:
                cache[site] = open_cut(kernel, site_vertices(graphs, site))
        except CutRefused:
            cache[site] = None
        parent = cache[site]
        if parent is None:
            raise CutRefused("site cannot be opened")
        cuts.append(parent)
        calls, offset = [], 0
        for i in site.indices:
            node = graphs[site.run].instructions[i]
            if node.callee is not None:
                child = plan.library[node.callee]
                cut = open_cut(kernel, node.vertices)
                context, ports = mapped_child(child, cut, parent, offset)
                calls.append((node.callee, context, ports))
            offset += len(node.vertices)
        children.append(calls)
    return tuple(cuts), children


def add_body(skill, library, children):
    body = None
    for child_site in children:
        calls = tuple(child_reference(skill, library[callee], callee, context, ports)
                      for callee, context, ports in child_site)
        if body is not None and body != calls:
            raise CutRefused("nested wiring differs between sites")
        body = calls
    return replace(skill, calls=body)


def inline(plan, owner, index, samples):
    """Replace one written reference by the callee's written instructions."""
    library, runs = list(plan.library), list(plan.runs)
    if owner < 0:
        run = runs[-1 - owner]
        node = run[index]
        child = library[node.callee]
        kernel = samples[-1 - owner].kernel
        cut = open_cut(kernel, node.vertices)
        trial = actual_trial(child, node.binding)
        mapping = expanded_mapping(kernel, cut, trial)
        children = {offset: (callee, mapping.map((ports, wires, terms)))
                    for offset, callee, ports, wires, terms in child.calls}
        exposed, offset = [], 0
        while offset < len(node.vertices):
            callee, binding = children.get(offset, (None, ()))
            length = 1 if callee is None else len(library[callee].steps)
            exposed.append(Instruction(node.vertices[offset:offset + length], callee, binding))
            offset += length
        runs[-1 - owner] = run[:index] + tuple(exposed) + run[index + 1:]
    else:
        parent = library[owner]
        offset, callee, ports, wires, terms = parent.calls[index]
        child = library[callee]
        mapping = Substitution(tuple((port_resource(i, child.ports), obj)
                                     for i, obj in enumerate(ports)), dict(enumerate(terms)))
        mapping.wires.update((Wire(-1, i), w) for i, w in enumerate(wires))
        for i, (_, outputs) in enumerate(child.steps):
            for j, obj in enumerate(outputs):
                if isinstance(obj, Handle) or isinstance(obj, Term) and obj.kind == "name":
                    mapping.bind(obj, parent.steps[offset + i][1][j])
                mapping.wires[Wire(i, j)] = Wire(offset + i, j)
        exposed = tuple((offset + i, nested, mapping.map(p), mapping.map(w), mapping.map(t))
                        for i, nested, p, w, t in child.calls)
        library[owner] = replace(parent, calls=parent.calls[:index] + exposed + parent.calls[index + 1:])

    reachable = {node.callee for run in runs for node in run if node.callee is not None}
    for callee in reversed(range(len(library))):
        if callee in reachable:
            reachable.update(library[callee].prerequisites)
    kept = sorted(reachable)
    ids = {old: i for i, old in enumerate(kept)}
    return Plan(tuple(replace(library[i], calls=tuple((o, ids[c], p, w, t)
                                                     for o, c, p, w, t in library[i].calls))
                      for i in kept),
                tuple(tuple(node if node.callee is None else replace(node, callee=ids[node.callee])
                            for node in run) for run in runs))


def inline_locations(plan):
    for run, refs in enumerate(written_runs(plan)):
        for index, _ in refs:
            yield -1 - run, index
    for owner, skill in enumerate(plan.library):
        for index in range(len(skill.calls)):
            yield owner, index


def sleep(corpus, seconds=120, memory=False, *, prices=Prices(), weights=None,
          canonical_ties=False):
    """Refactor checked certificates for one theory and representation.

    A corpus row may include a fifth item of additional answer receipt wires
    in certificate coordinates. They count as uses and follow the replay
    renaming, just like the certificate's goal and observation receipts.
    R3 resolves equal-price lifts by canonical graph serialization.
    """
    if memory:
        tracemalloc.start()
    if canonical_ties:
        from .graph_id import graph_key, typed

        def lift_key(skill, presentation):
            return graph_key(skill, presentation.theory), typed(skill.calls), typed(skill.steps)

    begin = monotonic()
    counts = Counter()
    rounds = []
    completed = False

    def checkpoint():
        if seconds is not None and monotonic() >= begin + seconds:
            raise TimeoutError("R1a Sleep deadline reached")

    try:
        samples = tuple(align_sample(*row) for row in corpus)
        if weights is None:
            weights = (1,) * len(samples)
        weights = tuple(map(Fraction, weights))
        prices = Prices(*(Fraction(getattr(prices, f.name)) for f in fields(prices)))
        if (len(weights) != len(samples) or any(w <= 0 for w in weights)
                or any(getattr(prices, f.name) <= 0 for f in fields(prices))
                or prices.preparation < prices.execution):
            raise ValueError("R1a requires positive prices/weights and preparation >= execution")
        deps = tuple(dependencies(s.kernel, s.kernel.vertices) for s in samples)
        local_sources = tuple(local_handle_sources(s.kernel) for s in samples)
        plan = Plan((), tuple(tuple(Instruction((i,)) for i in range(len(s.kernel.vertices)))
                              for s in samples))
        score = reprice(samples, plan, prices, weights)
        raw = score.key[0]
        try:
            while True:
                graphs = tuple(graph_for(s, r, d, local)
                               for s, r, d, local in zip(samples, plan.runs, deps, local_sources))
                known = {definition_invariants(s) for s in plan.library}
                cache = {}
                for pack in mine(graphs, checkpoint, counts):
                    checkpoint()
                    try:
                        cuts, children = lift_pack(samples, plan, graphs, pack, cache)
                    except CutRefused:
                        continue
                    winner = None
                    checked = set()
                    for outer in (True, False):
                        counts["lifts_tried"] += 1
                        try:
                            skill, _ = lift(cuts, samples[pack[0].run].presentation, outer,
                                            tuple(context for _, context, _ in children[0]))
                            skill = add_body(skill, plan.library, children)
                            if skill in checked or definition_invariants(skill) in known:
                                continue
                            checked.add(skill)
                            candidate = contract(plan, graphs, pack, skill, cuts)
                            counts["plans_checked"] += 1
                            trial = reprice(samples, candidate, prices, weights, checkpoint,
                                            rigid=len(plan.library))
                        except (CutRefused, InvalidAction):
                            counts["lifts_rejected"] += 1
                            continue
                        tied = (canonical_ties and winner is not None and trial.key == winner[1].key
                                and lift_key(skill, samples[pack[0].run].presentation)
                                < lift_key(winner[0].library[-1], samples[pack[0].run].presentation))
                        if trial.key[0] < score.key[0] and (
                                winner is None or trial.key < winner[1].key or tied):
                            winner = candidate, trial, outer
                    if winner is not None:
                        plan, score, outer = winner
                        skill = plan.library[-1]
                        rounds.append((pack, len(skill.steps), skill.p, skill.g, outer, score.key[0]))
                        counts["accepted_packs"] += 1
                        break
                else:
                    break
            while True:
                best, selected = score, None
                for owner, index in inline_locations(plan):
                    checkpoint()
                    candidate = inline(plan, owner, index, samples)
                    trial = reprice(samples, candidate, prices, weights, checkpoint)
                    if trial.key < best.key:
                        best, selected = trial, candidate
                if selected is None:
                    break
                plan, score = selected, best
                counts["inlined_calls"] += 1
            completed = True
        except TimeoutError:
            pass
        certificates, sinks = [], []
        for sample, run in zip(samples, plan.runs):
            _, cert, extra, _ = fresh_order(sample, tuple(v for node in run for v in node.vertices))
            verify(sample.presentation, sample.request, sample.raw, cert)
            certificates.append(cert)
            sinks.append(extra)
        peak = tracemalloc.get_traced_memory()[1] if memory else 0
        sites = tuple(Site(run, node.vertices) for run, nodes in enumerate(plan.runs)
                      for node in nodes if node.callee is not None)

        def ticks(value):
            value *= 16
            return int(value) if value.denominator == 1 else value

        return Sleep(plan, ticks(raw), ticks(score.key[0]), ticks(score.setup), ticks(score.replay),
                     sites, dict(counts), monotonic() - begin, peak, completed, score, tuple(rounds),
                     samples, tuple(certificates), tuple(sinks))
    finally:
        if memory:
            tracemalloc.stop()
