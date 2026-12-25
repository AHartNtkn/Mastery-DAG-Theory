"""The ordinal I1 grammar and its formation judgements."""

from dataclasses import dataclass
from enum import IntEnum

from ..h1.syntax import (
    BOOL, LABEL, LIBRARY_BITS, REF, EnumDecl, Op as _H1Op,
    PublicSignature as _H1Signature, Table, TreeDecl, Variant, _guard_operands,
    _strata, box_types as _h1_box_types, constructors, enum_size, ordinal,
    require, wire_numbers,
)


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
    EMPTY = 9
    END_L = 10
    END_R = 11
    START_L = 12
    START_R = 13
    MOVE_L = 14
    MOVE_R = 15
    SEEK_L = 16
    SEEK_R = 17
    SEEK_LINK = 18


WORD_OPS = (Op.EMPTY, Op.END_L, Op.END_R)
FOCUS_OPS = (Op.START_L, Op.START_R, Op.MOVE_L, Op.MOVE_R, Op.SEEK_L, Op.SEEK_R)
SORT_AUX_OPS = WORD_OPS + FOCUS_OPS


class GuardKind(IntEnum):
    TRUE = 0
    TAG = 1
    ATOM = 2
    SAME = 3
    DIFFERENT = 4
    ELSE = 5
    EMPTY = 6
    NONEMPTY = 7


@dataclass(frozen=True, slots=True)
class WordDecl:
    element: int


@dataclass(frozen=True, slots=True)
class FocusDecl:
    word: int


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
    sorts: tuple[EnumDecl | TreeDecl | WordDecl | FocusDecl, ...]
    tables: tuple[Table, ...]
    definitions: tuple[Def, ...]
    entry: int

    def __post_init__(self):
        object.__setattr__(self, "sorts", tuple(self.sorts))
        object.__setattr__(self, "tables", tuple(self.tables))
        object.__setattr__(self, "definitions", tuple(self.definitions))


@dataclass(frozen=True, slots=True)
class PublicSignature(_H1Signature):
    """The fixed public interface with unsigned 32-bit Label codes."""
    def __post_init__(self):
        _H1Signature.__post_init__(self)
        require(all(code < 2**32 for code in self.labels), "public label exceeds 32 bits")


def label_codes(signature):
    return tuple(sorted(signature.labels))


def _decl(sorts, index):
    if ordinal(index, len(sorts) + 3) and index >= 3:
        return sorts[index - 3]
    return None


def box_types(op, aux, tags, tables, heads, sorts):
    """Return the port types encoded by an opcode, or unanchored positions."""
    require(isinstance(op, Op) and ordinal(aux, 256), "invalid box opcode or auxiliary")
    if op <= Op.SPLIT:
        return _h1_box_types(_H1Op(op), aux, tags, tables, heads)
    if op == Op.SEEK_LINK:
        require(aux < 6, "invalid slot index")
        return (REF, LABEL, REF, BOOL)
    decl = _decl(sorts, aux)
    if op in WORD_OPS:
        require(isinstance(decl, WordDecl), "box auxiliary must name a word sort")
        return (aux,) if op == Op.EMPTY else (aux, decl.element, aux)
    require(isinstance(decl, FocusDecl), "box auxiliary must name a focus sort")
    word = _decl(sorts, decl.word)
    require(isinstance(word, WordDecl), "focus must name a word sort")
    if op in (Op.START_L, Op.START_R):
        return (decl.word, aux)
    crossing = (aux, word.element, aux)
    return (*crossing, BOOL) if op in (Op.SEEK_L, Op.SEEK_R) else crossing


def _atoms(library, sort, signature):
    if sort == LABEL:
        return None if signature is None else signature.labels
    return range(enum_size(library, sort))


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
    if first.kind in (GuardKind.EMPTY, GuardKind.NONEMPTY):
        require(len(guards) == 2 and {g.kind for g in guards} ==
                {GuardKind.EMPTY, GuardKind.NONEMPTY} and len(first.wires) == 1 and
                all(g.wires == first.wires for g in guards) and
                isinstance(_decl(library.sorts, definition.sorts[first.wires[0]]), WordDecl),
                "invalid word partition")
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
        sorts = box_types(box.op, box.auxiliary, tags, tables, heads, library.sorts)
        require(len(box.wires) == len(sorts) <= 8 and
                all(ordinal(w, None) for w in box.wires), "invalid box ports")
        for wire, sort in zip(box.wires, sorts):
            parents.setdefault(wire, wire)
            if sort is not None:
                require(anchors.setdefault(wire, sort) == sort, "inconsistent wire sort")
        if box.op == Op.EQUAL:
            left, right = box.wires
            parents[root(right)] = root(left)
        elif box.op in (Op.LINK, Op.SEEK_LINK) and signature is not None:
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


def _label_alphabet(signature):
    require(isinstance(signature, PublicSignature), "Label tables require a public signature")
    require(len(signature.labels) <= 16, "Label table alphabet exceeds 16 symbols")
    return label_codes(signature)


def _table_columns(library, table, signature):
    return tuple(("Label", _label_alphabet(signature)) if sort == LABEL else
                 enum_size(library, sort) for sort in table.sorts)


def _check_table_rows(sizes, rows):
    require(1 <= len(sizes) <= 5 and isinstance(rows, tuple) and 1 <= len(rows) <= 200,
            "invalid table dimensions")
    require(all(sizes) and all(isinstance(row, tuple) and len(row) == len(sizes) and
            all(ordinal(a, size) for a, size in zip(row, sizes)) for row in rows),
            "invalid table row or column sort")
    require(len(set(rows)) == len(rows), "duplicate table row")


def _validated_table_columns(library, table, signature):
    require(isinstance(table, Table) and
            all(ordinal(sort, len(library.sorts) + 3) for sort in table.sorts),
            "invalid table column sort")
    columns = _table_columns(library, table, signature)
    sizes = tuple(len(column[1]) if isinstance(column, tuple) else column for column in columns)
    require(all(ordinal(size, 17) and size > 0 and (size <= 10 or sort == LABEL)
                for size, sort in zip(sizes, table.sorts)), "invalid table column cardinality")
    _check_table_rows(sizes, table.rows)
    return columns


def _validate(library, public_signature, *, rooted=False):
    require(len(library.sorts) <= 252 and len(library.tables) <= 255
            and 1 <= len(library.definitions) <= 255
            and ordinal(library.entry, len(library.definitions)), "invalid library counts")
    sort_count = len(library.sorts) + 3

    def check_sorts(sorts):
        require(all(ordinal(sort, sort_count) for sort in sorts), "invalid sort index")

    words = set()
    foci = set()
    for decl in library.sorts:
        if isinstance(decl, EnumDecl):
            require(ordinal(decl.cardinality, 11) and decl.cardinality > 0,
                    "invalid enum cardinality")
        elif isinstance(decl, WordDecl):
            check_sorts((decl.element,))
            require(decl.element in (LABEL, BOOL) or
                    isinstance(_decl(library.sorts, decl.element), EnumDecl),
                    "invalid word element sort")
            require(decl.element not in words, "duplicate word sort")
            words.add(decl.element)
        elif isinstance(decl, FocusDecl):
            require(isinstance(_decl(library.sorts, decl.word), WordDecl),
                    "focus must name a word sort")
            require(decl.word not in foci, "duplicate focus sort")
            foci.add(decl.word)
        else:
            require(isinstance(decl, TreeDecl) and 1 <= len(decl.variants) <= 255,
                    "invalid tree declaration")
            for variant in decl.variants:
                require(isinstance(variant, Variant) and len(variant.sorts) <= 7,
                        "invalid constructor variant")
                check_sorts(variant.sorts)
                require(all(not isinstance(_decl(library.sorts, s), FocusDecl)
                            for s in variant.sorts), "focus cannot be a constructor field")
    tags = constructors(library)
    require(len(tags) <= 255, "too many constructors")
    inhabited = {0, 1, 2} | {i for i, d in enumerate(library.sorts, 3)
                              if isinstance(d, (EnumDecl, WordDecl, FocusDecl))}
    while True:
        added = {root for root, fields in tags if all(s in inhabited for s in fields)}
        if added <= inhabited:
            break
        inhabited |= added
    require(len(inhabited) == sort_count, "unproductive tree sort")

    for table in library.tables:
        _validated_table_columns(library, table, public_signature)

    heads = tuple(d.sorts for d in library.definitions)
    tables = tuple(t.sorts for t in library.tables)
    entry = heads[library.entry]
    require(rooted or entry, "entry requires an answer")
    if public_signature is not None and not rooted:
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
    require(rooted or all(not isinstance(_decl(library.sorts, s), FocusDecl) for s in entry),
            "focus cannot appear in a public interface")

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


def validate(library, public_signature=None):
    """Reject malformed libraries and return per-definition, per-arm wire types."""
    require(public_signature is None or isinstance(public_signature, PublicSignature),
            "invalid public signature")
    return _validate(library, public_signature)
