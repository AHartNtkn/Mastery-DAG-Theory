"""Structural identity of the reachable, ordered H1 syntax."""

from .codec import _image
from .syntax import (
    Box, Clause, Def, Guard, GuardKind, Library, Op, Table, TreeDecl, Variant,
    constructors, ordinal, require, wire_numbers,
)


def _order(library, root):
    tags = constructors(library)
    numbers = {"sort": {i: i for i in range(3)}, "table": {}, "def": {}}

    def references(kind, index):
        if kind == "sort":
            decl = library.sorts[index - 3]
            if isinstance(decl, TreeDecl):
                for variant in decl.variants:
                    yield from (("sort", sort) for sort in variant.sorts)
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


def _radix(rows, width):
    for column in reversed(range(width)):
        buckets = [[] for _ in range(10)]
        for row in rows:
            buckets[row[column]].append(row)
        rows = tuple(row for bucket in buckets for row in bucket)
    return rows


def canonical_skill(library, def_index):
    """Return a structural key rooted at a definition in a well-formed library."""
    require(ordinal(def_index, len(library.definitions)), "invalid skill definition")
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
        decls.append(decl)
    table_list = tuple(
        Table(tuple(sorts[s] for s in table.sorts), _radix(table.rows, len(table.sorts)))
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


def canonical_key(library):
    return canonical_skill(library, library.entry)
