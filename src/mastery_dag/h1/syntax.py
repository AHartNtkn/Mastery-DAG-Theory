"""The ordinal H1 grammar and its formation judgements."""

from dataclasses import dataclass
from enum import IntEnum
from graphlib import CycleError, TopologicalSorter

REF, LABEL, BOOL = range(3)
LIBRARY_BITS = 32768


class Op(IntEnum):
    EQUAL = 0
    LITERAL = 1
    CONSTRUCTOR = 2
    LABEL = 3
    LINK = 4
    IDENTITY = 5
    TABLE = 6
    CALL = 7
    SPLIT = 8


class GuardKind(IntEnum):
    TRUE = 0
    TAG = 1
    ATOM = 2
    SAME = 3
    DIFFERENT = 4
    ELSE = 5


@dataclass(frozen=True, slots=True)
class EnumDecl:
    cardinality: int


@dataclass(frozen=True, slots=True)
class Variant:
    sorts: tuple[int, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "sorts", tuple(self.sorts))


@dataclass(frozen=True, slots=True)
class TreeDecl:
    variants: tuple[Variant, ...]

    def __post_init__(self):
        object.__setattr__(self, "variants", tuple(self.variants))


@dataclass(frozen=True, slots=True)
class Table:
    sorts: tuple[int, ...]
    rows: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        object.__setattr__(self, "sorts", tuple(self.sorts))
        object.__setattr__(self, "rows", tuple(map(tuple, self.rows)))


@dataclass(frozen=True, slots=True)
class Guard:
    kind: GuardKind = GuardKind.TRUE
    wires: tuple[int, ...] = ()
    auxiliary: int = 0

    def __post_init__(self):
        object.__setattr__(self, "wires", tuple(self.wires))


@dataclass(frozen=True, slots=True)
class Box:
    op: Op
    wires: tuple[int, ...]
    auxiliary: int = 0

    def __post_init__(self):
        object.__setattr__(self, "wires", tuple(self.wires))


@dataclass(frozen=True, slots=True)
class Clause:
    guard: Guard = Guard()
    boxes: tuple[Box, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "boxes", tuple(self.boxes))


@dataclass(frozen=True, slots=True)
class Def:
    sorts: tuple[int, ...]
    clauses: tuple[Clause, ...]

    def __post_init__(self):
        object.__setattr__(self, "sorts", tuple(self.sorts))
        object.__setattr__(self, "clauses", tuple(self.clauses))


@dataclass(frozen=True, slots=True)
class Library:
    sorts: tuple[EnumDecl | TreeDecl, ...]
    tables: tuple[Table, ...]
    definitions: tuple[Def, ...]
    entry: int

    def __post_init__(self):
        object.__setattr__(self, "sorts", tuple(self.sorts))
        object.__setattr__(self, "tables", tuple(self.tables))
        object.__setattr__(self, "definitions", tuple(self.definitions))


@dataclass(frozen=True, slots=True)
class PublicSignature:
    """Fixed entry sorts, public label symbols and link names in slot order.

    A flat Label holds one opaque public symbol. Literal and guard operands
    can name symbols whose fixed public codes fit in one byte.
    """

    entries: tuple[int, ...] = ()
    labels: frozenset[int] = frozenset({0})
    slots: tuple[str, ...] = ()
    absence_label: int = 0
    answer: int | None = None

    def __post_init__(self):
        object.__setattr__(self, "entries", tuple(self.entries))
        object.__setattr__(self, "labels", frozenset(self.labels))
        object.__setattr__(self, "slots", tuple(self.slots))
        require(self.labels and all(type(a) is int and a >= 0 for a in self.labels)
                and ordinal(self.absence_label, None) and self.absence_label in self.labels,
                "invalid public labels")
        require(len(self.slots) <= 6 and all(isinstance(s, str) for s in self.slots)
                and len(set(self.slots)) == len(self.slots), "invalid public slots")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ordinal(value, limit):
    return type(value) is int and value >= 0 and (limit is None or value < limit)


def constructors(library):
    return tuple((sort, variant.sorts)
                 for sort, decl in enumerate(library.sorts, 3) if isinstance(decl, TreeDecl)
                 for variant in decl.variants)


def enum_size(library, sort):
    if sort == BOOL:
        return 2
    if sort >= 3 and isinstance(decl := library.sorts[sort - 3], EnumDecl):
        return decl.cardinality
    return 0


def box_types(op, aux, tags, tables, heads):
    """Return the port types encoded by an opcode, or unanchored positions."""
    require(isinstance(op, Op) and ordinal(aux, 256), "invalid box opcode or auxiliary")
    if op in (Op.EQUAL, Op.LABEL, Op.IDENTITY):
        require(aux == 0, "unused box auxiliary")
    if op == Op.EQUAL:
        return (None, None)
    if op == Op.LITERAL:
        return (None,)
    if op == Op.CONSTRUCTOR:
        require(aux < len(tags), "invalid constructor index")
        root, fields = tags[aux]
        return (root, *fields)
    if op == Op.LABEL:
        return (REF, LABEL)
    if op == Op.LINK:
        require(aux < 6, "invalid slot index")
        return (REF, REF)
    if op == Op.IDENTITY:
        return (REF, REF, BOOL)
    if op == Op.TABLE:
        require(aux < len(tables), "invalid table index")
        return tables[aux]
    require(aux < len(heads), "invalid definition index")
    return heads[aux] if op == Op.CALL else (*heads[aux][:-1], BOOL)


def wire_numbers(formals, boxes):
    numbers = {wire: wire for wire in range(formals)}
    for box in boxes:
        for wire in box.wires:
            numbers.setdefault(wire, len(numbers))
    return numbers


def _atoms(library, sort, signature):
    if sort == LABEL:
        return None if signature is None else signature.labels
    return range(enum_size(library, sort))


def _guard_operands(definition):
    return definition.clauses[0].guard.wires


def _guards(library, definition, tags, signature):
    guards = tuple(clause.guard for clause in definition.clauses)
    first = guards[0]
    for guard in guards:
        require(isinstance(guard.kind, GuardKind) and ordinal(guard.auxiliary, 256)
                and all(ordinal(w, len(definition.sorts)) for w in guard.wires),
                "invalid guard payload")
        if guard.kind not in (GuardKind.ATOM, GuardKind.TAG):
            require(guard.auxiliary == 0, "unused guard auxiliary")

    if first.kind == GuardKind.TRUE:
        require(len(guards) == 1 and not first.wires, "invalid unconditional partition")
        return
    if first.kind in (GuardKind.SAME, GuardKind.DIFFERENT):
        require(len(guards) == 2 and {g.kind for g in guards} ==
                {GuardKind.SAME, GuardKind.DIFFERENT} and len(first.wires) == 2 and
                all(g.wires == first.wires for g in guards) and
                all(definition.sorts[w] == REF for w in first.wires),
                "invalid reference partition")
        return
    require(first.kind in (GuardKind.ATOM, GuardKind.TAG) and len(first.wires) == 1,
            "invalid case discriminant")
    sort = definition.sorts[first.wires[0]]
    cases = range(0)
    if first.kind == GuardKind.ATOM:
        cases = _atoms(library, sort, signature)
    else:
        cases = {index for index, (root, _) in enumerate(tags) if root == sort}
    has_else = guards[-1].kind == GuardKind.ELSE
    explicit = guards[:-1] if has_else else guards
    seen = {g.auxiliary for g in explicit}
    require(all(g.kind == first.kind and g.wires == first.wires for g in explicit)
            and len(seen) == len(explicit) and (not has_else or not guards[-1].wires),
            "invalid case arm or duplicate guard")
    if cases is not None:
        require(all(a in cases for a in seen) and
                (len(seen) < len(cases) if has_else else len(seen) == len(cases)),
                "guards do not partition the sort")


def _clause_types(library, head, clause, tags, tables, heads, signature):
    require(len(clause.boxes) <= 16, "too many boxes")
    anchors = dict(enumerate(head))
    parents = dict(enumerate(range(len(head))))

    def root(wire):
        while wire != parents[wire]:
            wire = parents[wire]
        return wire

    for box in clause.boxes:
        sorts = box_types(box.op, box.auxiliary, tags, tables, heads)
        require(len(box.wires) == len(sorts) <= 8 and
                all(ordinal(w, None) for w in box.wires), "invalid box ports")
        for wire, sort in zip(box.wires, sorts):
            parents.setdefault(wire, wire)
            if sort is not None:
                require(anchors.setdefault(wire, sort) == sort, "inconsistent wire sort")
        if box.op == Op.EQUAL:
            left, right = box.wires
            parents[root(right)] = root(left)
        elif box.op == Op.LINK and signature is not None:
            require(box.auxiliary < len(signature.slots), "undeclared link slot")
        elif box.op == Op.SPLIT:
            target = heads[box.auxiliary]
            require(target and enum_size(library, target[-1]), "split requires an enum arm")

    require(len(parents) <= 32, "too many clause wires")
    inferred = {}
    for wire, sort in anchors.items():
        representative = root(wire)
        require(inferred.setdefault(representative, sort) == sort, "ill-typed equality")
    require(all(root(w) in inferred for w in parents), "unanchored wire sort")
    types = {wire: inferred[root(wire)] for wire in parents}
    for box in clause.boxes:
        if box.op == Op.LITERAL:
            atoms = _atoms(library, types[box.wires[0]], signature)
            require(atoms is None or box.auxiliary in atoms, "invalid literal atom")
    return types


def _strata(dependencies, unconditional):
    try:
        tuple(TopologicalSorter(unconditional).static_order())
    except CycleError as error:
        raise ValueError("unconditional call cycle") from error

    depths = [0] * len(dependencies)
    # A simple path uses at most n-1 edges. A still-growing depth implies a split cycle.
    for _ in depths:
        updated = [
            max([depths[index], *(depths[target] + split for target, split in edges)])
            for index, edges in enumerate(dependencies)
        ]
        if updated == depths:
            return
        require(max(updated) <= 2, "split cycle or split depth above two")
        depths = updated
    raise ValueError("split cycle")


def _validate(library, public_signature):
    require(len(library.sorts) <= 252 and len(library.tables) <= 255
            and 1 <= len(library.definitions) <= 255
            and ordinal(library.entry, len(library.definitions)), "invalid library counts")
    sort_count = len(library.sorts) + 3

    def check_sorts(sorts):
        require(all(ordinal(sort, sort_count) for sort in sorts), "invalid sort index")

    for decl in library.sorts:
        if isinstance(decl, EnumDecl):
            require(ordinal(decl.cardinality, 11) and decl.cardinality > 0,
                    "invalid enum cardinality")
        else:
            require(isinstance(decl, TreeDecl) and 1 <= len(decl.variants) <= 255,
                    "invalid tree declaration")
            for variant in decl.variants:
                require(isinstance(variant, Variant) and len(variant.sorts) <= 7,
                        "invalid constructor variant")
                check_sorts(variant.sorts)
    tags = constructors(library)
    require(len(tags) <= 255, "too many constructors")
    inhabited = {0, 1, 2} | {i for i, d in enumerate(library.sorts, 3)
                              if isinstance(d, EnumDecl)}
    while True:
        added = {root for root, fields in tags if all(s in inhabited for s in fields)}
        if added <= inhabited:
            break
        inhabited |= added
    require(len(inhabited) == sort_count, "unproductive tree sort")

    for table in library.tables:
        check_sorts(table.sorts)
        require(1 <= len(table.sorts) <= 5 and 1 <= len(table.rows) <= 200,
                "invalid table dimensions")
        sizes = [enum_size(library, s) for s in table.sorts]
        require(all(sizes) and all(len(row) == len(sizes) and
                all(ordinal(a, size) for a, size in zip(row, sizes)) for row in table.rows),
                "invalid table row or column sort")
        require(len(set(table.rows)) == len(table.rows), "duplicate table row")

    heads = tuple(d.sorts for d in library.definitions)
    tables = tuple(t.sorts for t in library.tables)
    entry = heads[library.entry]
    require(entry, "entry requires an answer")
    if public_signature is not None:
        check_sorts(public_signature.entries)
        require(entry[:-1] == public_signature.entries and
                (public_signature.answer is None or
                 (ordinal(public_signature.answer, sort_count)
                  and entry[-1] == public_signature.answer)), "wrong entry signature")
    for definition in library.definitions:
        check_sorts(definition.sorts)
        require(len(definition.sorts) <= 8 and 1 <= len(definition.clauses) <= 10,
                "invalid definition dimensions")
        _guards(library, definition, tags, public_signature)

    dependencies = []
    unconditional = {}
    inferred = []
    for index, definition in enumerate(library.definitions):
        edges = []
        types = []
        for clause in definition.clauses:
            types.append(_clause_types(library, definition.sorts, clause, tags, tables,
                                       heads, public_signature))
            edges.extend((b.auxiliary, b.op == Op.SPLIT) for b in clause.boxes
                         if b.op in (Op.CALL, Op.SPLIT))
        dependencies.append(edges)
        inferred.append(tuple(types))
        if definition.clauses[0].guard.kind == GuardKind.TRUE:
            unconditional[index] = {target for target, split in edges if not split}
    _strata(dependencies, unconditional)
    return tuple(inferred)


def validate(library, public_signature):
    """Reject malformed libraries and return per-definition, per-arm wire types."""
    require(isinstance(public_signature, PublicSignature), "validation requires a public signature")
    return _validate(library, public_signature)
