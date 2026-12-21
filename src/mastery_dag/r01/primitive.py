"""Checked literal R0 actions. The kernel has no formats, requirements or goals."""

from dataclasses import dataclass

from .model import Atom, Term, Tree, definition, eq, instantiate


class InvalidAction(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidAction(message)


@dataclass(frozen=True, order=True, slots=True)
class Wire:
    event: int
    output: int = 0


@dataclass(frozen=True, order=True, slots=True)
class Handle:
    id: int
    type: str


@dataclass(frozen=True, order=True, slots=True)
class Read:
    handle: Handle
    kind: str
    label: str | int


@dataclass(frozen=True, order=True, slots=True)
class Edge:
    parent: Handle
    index: int
    child: Handle


@dataclass(frozen=True, slots=True)
class Action:
    op: str
    args: tuple


@dataclass(frozen=True, slots=True)
class Vertex:
    action: Action
    outputs: tuple
    inputs: tuple[Wire, ...]
    depth: int


class ProbeCache:
    """Private occurrence observations keyed by a store-internal location."""

    def __init__(self):
        self.__observations = {}

    def _lookup(self, key, observe):
        if key not in self.__observations:
            self.__observations[key] = observe()
        return self.__observations[key]

    def fork(self):
        other = ProbeCache()
        other.__observations = self.__observations.copy()
        return other


def at(atom, path):
    term = atom.args[path[0]]
    for index in path[1:]:
        term = term.args[index]
    return term


def update(atom, path, replacement):
    def update_term(term, tail):
        if not tail:
            return replacement
        children = list(term.args)
        children[tail[0]] = update_term(children[tail[0]], tail[1:])
        return Term(term.kind, term.symbol, term.sort, tuple(children))

    args = list(atom.args)
    args[path[0]] = update_term(args[path[0]], path[1:])
    return Atom(atom.predicate, tuple(args))


class Occurrences:
    """Occurrences identify paths. Internal tree sharing never shares handles."""

    __slots__ = ("__nodes", "__edges", "__types", "__constructors", "__probes")

    def __init__(self, representation):
        self.__nodes = []
        self.__edges = {}
        self.__types = representation.types
        self.__constructors = representation.constructors
        self.__probes = None

    def fork(self, probes=None):
        other = object.__new__(Occurrences)
        other.__nodes = self.__nodes.copy()
        other.__edges = self.__edges.copy()
        other.__types = self.__types
        other.__constructors = self.__constructors
        other.__probes = probes
        return other

    def _allocate(self, tree, type_, location=None):
        h = Handle(len(self.__nodes), type_)
        self.__nodes.append((h, tree, (object(), ()) if location is None else location))
        return h

    def _entry(self, handle):
        actual, tree, location = self.__nodes[handle.id]
        require(actual == handle, "handle type mismatch")
        return tree, location

    def read(self, handle):
        tree, location = self._entry(handle)
        kind, label = ((tree.kind, tree.label) if self.__probes is None else
                       self.__probes._lookup(("read", location), lambda: (tree.kind, tree.label)))
        return Read(handle, kind, label)

    def follow(self, observed, index):
        require(observed.kind == "node", "variable has no children")
        ctor = self.__constructors[observed.label]
        require(0 <= index < len(ctor.children), "child index out of bounds")
        key = observed.handle, index
        if key not in self.__edges:
            tree, (origin, path) = self._entry(observed.handle)
            location = origin, path + (index,)
            child = (tree.children[index] if self.__probes is None else
                     self.__probes._lookup(("follow", location), lambda: tree.children[index]))
            self.__edges[key] = self._allocate(child, ctor.children[index], location)
        return Edge(observed.handle, index, self.__edges[key])

    def form(self, label, children):
        ctor = self.__constructors[label]
        require(tuple(h.type for h in children) == ctor.children, "bad formation children")
        return self._allocate(Tree("node", label, tuple(self._entry(h)[0] for h in children)),
                              ctor.result)

    def emit(self, name):
        return self._allocate(Tree("name", name.symbol), name.sort)


class Kernel:
    """All facts and observations are obtained here via one checked action."""

    operations = frozenset({"read", "follow", "form", "emit", "define", "law",
                            "refl", "sym", "trans", "cong", "subst"})

    def __init__(self, theory, representation, names, fields, givens):
        self.theory = theory
        self.representation = representation
        self._store = Occurrences(representation)
        self.names = tuple(Term("name", i, t.sort) for i, t in enumerate(names))
        self.roots = tuple(self._store._allocate(tree, type_) for type_, tree in fields)
        self.sources = self.names + self.roots + tuple(givens(self.names, self.roots))
        self.vertices = []
        self.producer = {}
        self.handles = {h.id: h for h in self.roots}
        self.next_name = len(self.names)
        for i, obj in enumerate(self.sources):
            if isinstance(obj, (Term, Handle)):
                self.producer[obj] = Wire(-1, i)

    def fork(self, probes=None):
        other = object.__new__(Kernel)
        other.__dict__ = self.__dict__.copy()
        other._store = self._store.fork(probes)
        other.vertices = self.vertices.copy()
        other.producer = self.producer.copy()
        other.handles = self.handles.copy()
        return other

    def clear_probe_cache(self):
        self._store = self._store.fork()

    def literal(self, w):
        return self.sources[w.output] if w.event == -1 else self.vertices[w.event].outputs[w.output]

    def depth(self, w):
        return 0 if w.event == -1 else self.vertices[w.event].depth

    def ptr(self, handle, *args):
        return Term("ptr", handle.id, self.representation.types[handle.type].value, args)

    def apply(self, action):
        try:
            return self._apply(action)
        except InvalidAction:
            raise
        except (IndexError, KeyError, TypeError, AttributeError, ValueError) as error:
            raise InvalidAction(f"invalid {action.op} operands") from error

    def _apply(self, action):
        op, args = action.op, action.args
        inputs = []

        def receipt(w, type_):
            require(isinstance(w, Wire) and -1 <= w.event < len(self.vertices) and w.output >= 0,
                    "receipt must refer to a preceding result")
            value = self.literal(w)
            require(isinstance(value, type_), "wrong receipt type")
            inputs.append(w)
            return value

        def known(value):
            inputs.append(self.producer[value])
            return value

        def term(t):
            visited = set()
            pending = [t]
            while pending:
                u = pending.pop()
                if u in visited:
                    continue
                visited.add(u)
                pending.extend(reversed(u.args))
                signature = tuple(a.sort for a in u.args), u.sort
                if u.kind == "fun":
                    require(self.theory.functions[u.symbol] == signature, "bad function signature")
                elif u.kind == "name":
                    known(u)
                    require(not u.args, "name has arguments")
                elif u.kind == "ptr":
                    h = known(self.handles[u.symbol])
                    type_ = self.representation.types[h.type]
                    require(signature == ((type_.hole,) if type_.hole else (), type_.value),
                            "bad pointer signature")
                else:
                    raise InvalidAction("term contains a nonliteral symbol")
            return t

        def equality(w):
            atom = receipt(w, Atom)
            require(atom.predicate == "=", "expected equality")
            return atom.args

        fresh = ()
        if op == "read":
            (handle,) = args
            results = (self._store.read(known(handle)),)
        elif op == "follow":
            read, index = args
            result = self._store.follow(receipt(read, Read), index)
            results = (result, result.child)
        elif op == "form":
            label, children = args
            results = (self._store.form(label, tuple(known(h) for h in children)),)
        elif op == "emit":
            (name,) = args
            require(name.kind == "name", "emission requires a name token")
            results = (self._store.emit(known(name)),)
        elif op == "define":
            read, edges, argument = args
            observation = receipt(read, Read)
            handle = observation.handle
            type_ = self.representation.types[handle.type]
            require((argument.sort if argument is not None else None) == type_.hole,
                    "definition hole mismatch")
            if argument is not None:
                term(argument)
            if observation.kind == "name":
                require(not edges and type_.hole is None, "bad variable definition")
                body = term(Term("name", observation.label, type_.value))
            else:
                ctor = self.representation.constructors[observation.label]
                children = tuple(receipt(edge, Edge) for edge in edges)
                require(len(children) == len(ctor.children) and
                        all(e.parent == handle and e.index == i for i, e in enumerate(children)),
                        "definition needs each obtained edge")
                body = definition(ctor.body, tuple(
                    (e.child.id, self.representation.types[e.child.type].value) for e in children),
                    argument)
            results = (eq(self.ptr(handle, *((argument,) if argument is not None else ())), body),)
        elif op == "law":
            index, terms, premises = args
            require(0 <= index < len(self.theory.laws), "unknown law")
            law = self.theory.laws[index]
            require(len(terms) == len(law.universals), "missing law arguments")
            require(all(term(t).sort == v.sort for t, v in zip(terms, law.universals)),
                    "law argument sort mismatch")
            binding = {v.symbol: t for v, t in zip(law.universals, terms)}
            require(tuple(receipt(w, Atom) for w in premises) ==
                    tuple(instantiate(a, binding) for a in law.premises), "premises differ literally")
            fresh = tuple(Term("name", self.next_name + i, v.sort)
                          for i, v in enumerate(law.witnesses))
            binding.update((v.symbol, t) for v, t in zip(law.witnesses, fresh))
            results = fresh + tuple(instantiate(a, binding) for a in law.head)
        elif op == "refl":
            (t,) = args
            results = (eq(term(t), t),)
        elif op == "sym":
            (w,) = args
            left, right = equality(w)
            results = (eq(right, left),)
        elif op == "trans":
            first, second = args
            left, middle = equality(first)
            other, right = equality(second)
            require(middle == other, "transitivity middle differs literally")
            results = (eq(left, right),)
        elif op == "cong":
            source = args[0]
            changes = (args[1:],) if len(args) == 3 else args[1]
            operands = tuple((index, equality(w)) for index, w in changes)
            term(source)
            result = list(source.args)
            seen = set()
            for index, (left, right) in operands:
                require(0 <= index < len(source.args) and index not in seen
                        and source.args[index] == left, "congruence operand differs literally")
                seen.add(index)
                result[index] = right
            require(bool(seen), "congruence needs a cited operand equality")
            results = (eq(source, Term(source.kind, source.symbol, source.sort, tuple(result))),)
        elif op == "subst":
            source, path, w = args
            atom = receipt(source, Atom)
            left, right = equality(w)
            require(path and all(i >= 0 for i in path) and at(atom, path) == left,
                    "substitution occurrence differs literally")
            results = (update(atom, path, right),)
        else:
            raise InvalidAction(f"unknown action {op}")
        deps = tuple(dict.fromkeys(inputs))
        depth = max((self.depth(w) for w in deps), default=0) + bool(fresh)
        index = len(self.vertices)
        vertex = Vertex(action, results, deps, depth)
        self.vertices.append(vertex)
        self.next_name += len(fresh)
        for i, obj in enumerate(results):
            if isinstance(obj, (Handle, Term)):
                self.producer.setdefault(obj, Wire(index, i))
            if isinstance(obj, Handle):
                self.handles.setdefault(obj.id, obj)
        return vertex
