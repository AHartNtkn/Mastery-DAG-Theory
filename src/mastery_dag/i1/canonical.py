"""Structural identity of the reachable, ordered I1 syntax."""

from .codec import _image, _radix
from .syntax import (
    SORT_AUX_OPS, Box, Clause, Def, FocusDecl, Guard, GuardKind, Library, Op,
    Table, TreeDecl, Variant, WordDecl, _validated_table_columns, constructors, label_codes,
    ordinal, require, validate, wire_numbers,
)

DIALECT = "I1"


def _order(library, root):
    tags = constructors(library)
    numbers = {"sort": {i: i for i in range(3)}, "table": {}, "def": {}}

    def references(kind, index):
        if kind == "sort":
            decl = library.sorts[index - 3]
            if isinstance(decl, TreeDecl):
                for variant in decl.variants:
                    yield from (("sort", sort) for sort in variant.sorts)
            elif isinstance(decl, WordDecl):
                yield "sort", decl.element
            elif isinstance(decl, FocusDecl):
                yield "sort", decl.word
        elif kind == "table":
            yield from (("sort", sort) for sort in library.tables[index].sorts)
        else:
            definition = library.definitions[index]
            yield from (("sort", sort) for sort in definition.sorts)
            for clause in definition.clauses:
                if clause.guard.kind == GuardKind.TAG:
                    yield "sort", tags[clause.guard.auxiliary][0]
                for box in clause.boxes:
                    if box.op == Op.CONSTRUCTOR:
                        yield "sort", tags[box.auxiliary][0]
                    elif box.op == Op.TABLE:
                        yield "table", box.auxiliary
                    elif box.op in (Op.CALL, Op.SPLIT):
                        yield "def", box.auxiliary
                    elif box.op in SORT_AUX_OPS:
                        yield "sort", box.auxiliary

    stack = [iter((("def", root),))]
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            continue
        kind, index = item
        seen = numbers[kind]
        if index not in seen:
            seen[index] = len(seen)
            stack.append(references(kind, index))
    return numbers


def canonical_skill(library, def_index, public_signature=None):
    """Return the definition's structural byte payload."""
    require(ordinal(def_index, len(library.definitions)), "invalid skill definition")
    if public_signature is not None:
        validate(library, public_signature)
    order = _order(library, def_index)
    sorts = order["sort"]
    tables = order["table"]
    definitions = order["def"]
    variants = {}
    for index, (sort, _) in enumerate(constructors(library)):
        variants.setdefault(sort, []).append(index)
    tags = {}
    decls = []
    for index in sorts:
        if index < 3:
            continue
        decl = library.sorts[index - 3]
        if isinstance(decl, TreeDecl):
            for tag in variants[index]:
                tags[tag] = len(tags)
            decl = TreeDecl(tuple(Variant(tuple(sorts[s] for s in v.sorts))
                                  for v in decl.variants))
        elif isinstance(decl, WordDecl):
            decl = WordDecl(sorts[decl.element])
        elif isinstance(decl, FocusDecl):
            decl = FocusDecl(sorts[decl.word])
        decls.append(decl)
    table_list = tuple(
        Table(tuple(sorts[s] for s in table.sorts), table.rows)
        for table in (library.tables[i] for i in tables)
    )

    def remap(box, wires):
        aux = box.auxiliary
        if box.op == Op.CONSTRUCTOR:
            aux = tags[aux]
        elif box.op == Op.TABLE:
            aux = tables[aux]
        elif box.op in (Op.CALL, Op.SPLIT):
            aux = definitions[aux]
        elif box.op in SORT_AUX_OPS:
            aux = sorts[aux]
        return Box(box.op, tuple(wires[w] for w in box.wires), aux)

    definition_list = []
    for index in definitions:
        definition = library.definitions[index]
        clauses = []
        for clause in definition.clauses:
            wires = wire_numbers(len(definition.sorts), clause.boxes)
            guard = clause.guard
            if guard.kind == GuardKind.TAG:
                guard = Guard(guard.kind, guard.wires, tags[guard.auxiliary])
            clauses.append(Clause(guard, tuple(remap(box, wires) for box in clause.boxes)))
        definition_list.append(Def(tuple(sorts[s] for s in definition.sorts), clauses))
    return _image(Library(decls, table_list, definition_list, 0))


def canonical_key(library, public_signature=None):
    """Return the dialect and public context together with the entry's structural bytes."""
    validate(library, public_signature)
    context = None
    if public_signature is not None:
        # The structural bytes already bind the validated entry sort vector.
        context = (label_codes(public_signature), public_signature.absence_label,
                   public_signature.slots, public_signature.answer is not None)
    return DIALECT, context, canonical_skill(library, library.entry)


def canonical_skill_key(library, def_index, public_signature):
    """Bind a definition payload to the fixed public interface and I1 dialect."""
    require(public_signature is not None, "skill identity requires a public signature")
    payload = canonical_skill(library, def_index, public_signature)
    head = library.definitions[library.entry].sorts
    interface = Library(library.sorts, (), (Def(head, (Clause(),)),), 0)
    context = (canonical_skill(interface, 0), label_codes(public_signature),
               public_signature.absence_label, public_signature.slots,
               public_signature.answer is not None)
    return DIALECT, context, payload


def table_key(library, table_index, public_signature=None):
    """Return a validated table's column identities and sorted rank tuples."""
    require(ordinal(table_index, len(library.tables)), "invalid table index")
    table = library.tables[table_index]
    return (_validated_table_columns(library, table, public_signature),
            _radix(table.rows, len(table.sorts)))


def canonical_order_key(skill):
    """Order definition bytes and structural table keys in a common namespace."""
    if isinstance(skill, tuple) and len(skill) == 3 and skill[0] == DIALECT:
        skill = skill[2]
    if isinstance(skill, bytes):
        return (0, skill)
    columns, rows = skill
    mapped = tuple((0, column) if isinstance(column, int) else (1, column[1])
                   for column in columns)
    return (1, (mapped, rows))
