"""Fresh-store certificate checker. It imports neither Wake nor Sleep."""

from dataclasses import dataclass

from .model import Atom, Term, Tree, instantiate
from .primitive import Action, Edge, Handle, Kernel, Read, Wire, require


@dataclass(frozen=True, slots=True)
class Certificate:
    vertices: tuple
    sources: tuple
    answers: tuple[Handle, ...]
    goals: tuple[Wire, ...]
    observations: tuple[Wire, ...]


def start(presentation, request, raw):
    def givens(names, roots):
        binding = {v.symbol: t for v, t in zip(request.names, names)}
        for (symbol, fmt), h in zip(request.inputs, roots):
            type_ = presentation.representation.types[fmt.type]
            binding[symbol] = Term("ptr", h.id, type_.value)
        return tuple(instantiate(a, binding) for a in request.givens)

    require(len(raw) == len(request.inputs), "wrong input count")
    return Kernel(presentation.theory, presentation.representation, request.names,
                  tuple((fmt.type, tree) for (_, fmt), tree in zip(request.inputs, raw)), givens)


class Renaming:
    def __init__(self):
        self.handles = {}
        self.names = {}
        self.wires = {}

    def bind(self, old, new):
        require(type(old) is type(new), "result kind changed")
        if isinstance(old, Handle):
            require(old.type == new.type, "handle type changed")
            require(self.handles.setdefault(old.id, new) == new, "handle identity changed")
        elif isinstance(old, Term) and old.kind == "name":
            require(old.sort == new.sort and new.kind == "name", "name type changed")
            require(self.names.setdefault(old.symbol, new) == new, "name identity changed")
        else:
            require(self.map(old) == new, "literal result changed")

    def map(self, value):
        if isinstance(value, Term):
            if value.kind == "name":
                return self.names[value.symbol]
            symbol = self.handles[value.symbol].id if value.kind == "ptr" else value.symbol
            return Term(value.kind, symbol, value.sort, tuple(self.map(t) for t in value.args))
        if isinstance(value, Atom):
            return Atom(value.predicate, self.map(value.args))
        if isinstance(value, Handle):
            return self.handles[value.id]
        if isinstance(value, Read):
            label = self.names[value.label].symbol if value.kind == "name" else value.label
            return Read(self.map(value.handle), value.kind, label)
        if isinstance(value, Edge):
            return Edge(self.map(value.parent), value.index, self.map(value.child))
        if isinstance(value, tuple):
            return tuple(self.map(v) for v in value)
        if isinstance(value, Wire):
            return self.wires[value]
        if isinstance(value, Action):
            return Action(value.op, self.map(value.args))
        return value


def replay_vertex(kernel, renaming, index, vertex):
    new = kernel.apply(renaming.map(vertex.action))
    require(len(new.outputs) == len(vertex.outputs), "head arity changed")
    # An edge and a joint head can mention resources introduced at this vertex.
    for before, after in zip(vertex.outputs, new.outputs):
        if isinstance(before, (Handle, Term)):
            renaming.bind(before, after)
    for i, (before, after) in enumerate(zip(vertex.outputs, new.outputs)):
        renaming.bind(before, after)
        renaming.wires[Wire(index, i)] = Wire(len(kernel.vertices) - 1, i)
    require(new.inputs == renaming.map(vertex.inputs) and new.depth == vertex.depth,
            "proof wiring or witness depth changed")
    return new


def slice_run(kernel, answers, goals, observations):
    pending = list(goals) + list(observations) + [kernel.producer[h] for h in answers]
    kept = set()
    while pending:
        w = pending.pop()
        if w.event >= 0 and w.event not in kept:
            kept.add(w.event)
            pending.extend(kernel.vertices[w.event].inputs)
    return Certificate(tuple((i, kernel.vertices[i]) for i in sorted(kept)),
                       kernel.sources, tuple(answers), tuple(goals), tuple(observations))


def verify(presentation, request, raw, certificate):
    require(not request.requirements and not request.goal_witnesses
            and not any(fmt.consequences for _, fmt in request.inputs + request.outputs),
            "certificate requires Revision 4 structural formats and unquantified goals")
    kernel = start(presentation, request, raw)
    rename = Renaming()
    require(len(kernel.sources) == len(certificate.sources), "different source count")
    for i, (old, new) in enumerate(zip(certificate.sources, kernel.sources)):
        rename.bind(old, new)
        rename.wires[Wire(-1, i)] = Wire(-1, i)
    previous = -1
    for index, vertex in certificate.vertices:
        require(index > previous, "certificate order is not increasing")
        replay_vertex(kernel, rename, index, vertex)
        previous = index
    require(len(set(rename.handles.values())) == len(rename.handles), "handle partition merged")
    require(len(set(rename.names.values())) == len(rename.names), "name partition merged")
    require(len(set(rename.wires.values())) == len(rename.wires), "receipt partition merged")

    reads, edges = {}, {}
    for w in certificate.observations:
        value = kernel.literal(rename.map(w))
        if isinstance(value, Read):
            reads[value.handle] = value
        elif isinstance(value, Edge):
            edges[value.parent, value.index] = value.child
        else:
            raise ValueError("format evidence must be read/follow evidence")

    def check_format(handle, fmt):
        require(handle.type == fmt.type, "field type mismatch")
        if not fmt.forbidden:
            return

        def inspect(h, root):
            read = reads[h]
            children = () if read.kind == "name" else presentation.representation.constructors[
                read.label].children
            tree = Tree(read.kind, read.label, tuple(inspect(edges[h, i], False)
                                                     for i in range(len(children))))
            require(fmt.permits(tree, root), "forbidden neighborhood")
            return tree

        inspect(handle, True)

    require(len(certificate.answers) == len(request.outputs), "wrong answer count")
    binding = {v.symbol: t for v, t in zip(request.names, kernel.names)}
    for (symbol, fmt), h in zip(request.inputs + request.outputs,
                                kernel.roots + rename.map(certificate.answers)):
        check_format(h, fmt)
        binding[symbol] = kernel.ptr(h)
    receipts = tuple(kernel.literal(rename.map(w)) for w in certificate.goals)
    require(receipts == tuple(instantiate(a, binding) for a in request.goals),
            "goals do not match the literal receipts")
    return kernel, rename
