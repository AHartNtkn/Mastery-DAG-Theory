"""Finite R0 declarations and literal syntax. These objects carry no semantics."""

from dataclasses import dataclass, field
from itertools import permutations


@dataclass(frozen=True, order=True, slots=True)
class Term:
    kind: str
    symbol: str | int
    sort: str
    args: tuple["Term", ...] = ()
    _hash: int = field(init=False, repr=False, compare=False)
    support: frozenset = field(init=False, repr=False, compare=False)
    size: int = field(init=False, repr=False, compare=False)
    pointers: int = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        object.__setattr__(self, "_hash", hash((self.kind, self.symbol, self.sort, self.args)))
        own = {(self.kind, self.symbol, self.sort)} if self.kind in ("ptr", "name") else ()
        object.__setattr__(self, "support", frozenset(own).union(*(t.support for t in self.args)))
        object.__setattr__(self, "size", 1 + sum(t.size for t in self.args))
        object.__setattr__(self, "pointers", (self.kind == "ptr") + sum(t.pointers for t in self.args))

    def __hash__(self):
        return self._hash


def fun(symbol, sort, *args):
    return Term("fun", symbol, sort, args)


def var(symbol, sort):
    return Term("var", symbol, sort)


def replace(term, binding):
    if term.kind == "var":
        return binding.get(term.symbol, term)
    if not term.args:
        return term
    return Term(term.kind, term.symbol, term.sort, tuple(replace(t, binding) for t in term.args))


def subterms(term):
    yield term
    for child in term.args:
        yield from subterms(child)


@dataclass(frozen=True, order=True, slots=True)
class Atom:
    predicate: str
    args: tuple[Term, ...]


def eq(left, right):
    return Atom("=", (left, right))


def instantiate(atom, binding):
    return Atom(atom.predicate, tuple(replace(t, binding) for t in atom.args))


@dataclass(frozen=True, slots=True)
class Law:
    label: str
    universals: tuple[Term, ...]
    premises: tuple[Atom, ...]
    witnesses: tuple[Term, ...]
    head: tuple[Atom, ...]

    def canonical(self):
        def atom_key(atom, binding):
            atom = instantiate(atom, binding)
            return eq(*sorted(atom.args)) if atom.predicate == "=" else atom

        candidates = []
        for order in permutations(self.universals):
            for witnesses in permutations(self.witnesses):
                binding = {t.symbol: var(i, t.sort) for i, t in enumerate(order + witnesses)}
                premise_keys = tuple(atom_key(a, binding) for a in self.premises)
                head_keys = tuple(atom_key(a, binding) for a in self.head)
                key = (tuple(t.sort for t in order), tuple(t.sort for t in witnesses),
                       tuple(sorted(premise_keys)), tuple(sorted(head_keys)))
                candidates.append((key, tuple(t.symbol for t in order), premise_keys, head_keys))
        return min(candidates)


@dataclass(frozen=True, slots=True)
class Theory:
    sorts: tuple[str, ...]
    functions: dict[str, tuple[tuple[str, ...], str]]
    predicates: dict[str, tuple[str, ...]]
    laws: tuple[Law, ...]


@dataclass(frozen=True, slots=True)
class PublicType:
    value: str
    hole: str | None = None


@dataclass(frozen=True, slots=True)
class Constructor:
    label: str
    result: str
    children: tuple[str, ...]
    body: Term


@dataclass(frozen=True, order=True, slots=True)
class Tree:
    kind: str
    label: str | int
    children: tuple["Tree", ...] = ()


@dataclass(frozen=True, slots=True)
class Test:
    """A structural Boolean formula at fixed downward paths."""

    op: str
    path: tuple[int, ...] = ()
    label: str | None = None
    children: tuple["Test", ...] = ()

    def holds(self, node, root):
        def inspect(path):
            current = node
            for i in path:
                if i >= len(current.children):
                    return None, None, False
                current = current.children[i]
            return current.kind, current.label, True

        return self.evaluate(inspect, root)

    def evaluate(self, inspect, root):
        """Evaluate against a known or partially observed neighborhood."""
        if self.op == "and":
            values = tuple(t.evaluate(inspect, root) for t in self.children)
            return False if False in values else None if None in values else True
        if self.op == "or":
            values = tuple(t.evaluate(inspect, root) for t in self.children)
            return True if True in values else None if None in values else False
        if self.op == "not":
            value = self.children[0].evaluate(inspect, root)
            return None if value is None else not value
        if self.op == "root":
            return root
        kind, label, exists = inspect(self.path)
        if self.op == "exists":
            return exists
        if exists is False:
            return False
        if kind is None:
            return None
        if self.op == "variable":
            return kind == "name"
        if self.op == "label":
            return kind == "node" and label == self.label
        raise ValueError(self.op)

    def radius(self):
        return max((len(self.path), *(t.radius() for t in self.children)))


@dataclass(frozen=True, slots=True)
class Format:
    type: str
    forbidden: tuple[Test, ...] = ()
    consequences: tuple["NeighborhoodConsequence", ...] = ()

    def permits(self, tree, root):
        return not any(test.holds(tree, root) for test in self.forbidden)


@dataclass(frozen=True, slots=True)
class Representation:
    types: dict[str, PublicType]
    constructors: dict[str, Constructor]


@dataclass(frozen=True, slots=True)
class Request:
    names: tuple[Term, ...]
    inputs: tuple[tuple[str, Format], ...]
    outputs: tuple[tuple[str, Format], ...]
    givens: tuple[Atom, ...]
    goals: tuple[Atom, ...]
    requirements: tuple["TheoryTest", ...] = ()
    goal_witnesses: tuple[Term, ...] = ()


@dataclass(frozen=True, slots=True)
class TheoryTest:
    witnesses: tuple[Term, ...]
    atoms: tuple[Atom, ...]


@dataclass(frozen=True, slots=True)
class NeighborhoodConsequence:
    when: Test
    fields: tuple[tuple[Term, tuple[int, ...]], ...]
    test: TheoryTest


@dataclass(frozen=True, slots=True)
class Presentation:
    theory: Theory
    representation: Representation
    requests: tuple[Request, ...]


def definition(body, children, hole):
    """Expand immediate placeholders only; arguments remain explicit terms."""
    if body.kind == "hole":
        return hole
    args = tuple(definition(t, children, hole) for t in body.args)
    if body.kind == "child":
        handle, sort = children[body.symbol]
        return Term("ptr", handle, sort, args)
    return Term(body.kind, body.symbol, body.sort, args)


def resources(term):
    return term.support


def conjunction(*tests):
    return Test("and", children=tests)
