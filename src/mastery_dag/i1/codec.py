"""The I1 byte image with H1's framing and bit streams."""

from ..h1.codec import _Bits, _Reader, _check_length

from .syntax import (
    LIBRARY_BITS, Box, Clause, Def, EnumDecl, FocusDecl, Guard, GuardKind, Library,
    Op, PublicSignature, Table, TreeDecl, Variant, WordDecl, _validate, box_types, constructors, require,
    validate, wire_numbers,
)


def _radix(rows, width):
    for column in reversed(range(width)):
        buckets = [[] for _ in range(16)]
        for row in rows:
            buckets[row[column]].append(row)
        rows = tuple(row for bucket in buckets for row in bucket)
    return rows


def _image(library):
    header = bytearray((len(library.sorts), len(library.tables),
                        len(library.definitions), library.entry))
    for decl in library.sorts:
        if isinstance(decl, EnumDecl):
            header.extend((0, decl.cardinality))
        elif isinstance(decl, WordDecl):
            header.extend((2, decl.element))
        elif isinstance(decl, FocusDecl):
            header.extend((3, decl.word))
        else:
            header.extend((1, len(decl.variants)))
            for variant in decl.variants:
                header.extend((len(variant.sorts), *variant.sorts))

    records = []
    for table in library.tables:
        record = bytearray((len(table.sorts), *table.sorts, len(table.rows)))
        packed = _Bits()
        for row in _radix(table.rows, len(table.sorts)):
            for atom in row:
                packed.put(atom, 4)
        record.extend(packed.finish())
        records.append(record)
    for definition in library.definitions:
        record = bytearray((len(definition.sorts), *definition.sorts, len(definition.clauses)))
        for clause in definition.clauses:
            guard = clause.guard
            operands = (*guard.wires, 0, 0)
            record.extend((guard.kind, operands[0], operands[1], guard.auxiliary,
                           len(clause.boxes)))
            numbers = wire_numbers(len(definition.sorts), clause.boxes)
            packed = _Bits()
            for box in clause.boxes:
                packed.put(box.op, 8)
                packed.put(box.auxiliary, 8)
                for wire in box.wires:
                    packed.put(numbers[wire], 5)
            record.extend(packed.finish())
        records.append(record)

    offset = len(header) + 2 * len(records)
    for record in records:
        require(offset < 65536, "library directory offset exceeds two bytes")
        header.extend(offset.to_bytes(2, "little"))
        offset += len(record)
    return bytes(header) + b"".join(records)


def encode(library, public_signature=None, *, L=LIBRARY_BITS):
    """Encode first-use wire ordinals. A supplied signature checks public symbols."""
    validate(library, public_signature)
    blob = _image(library)
    _check_length(len(blob), L)
    return blob


def _decode(blob, public_signature, *, rooted=False):
    reader = _Reader(blob)
    nsort, ntable, ndef, entry = reader.take(4)
    require(nsort <= 252 and ndef and entry < ndef, "invalid library counts")
    sorts = []
    sort_kinds = (EnumDecl, TreeDecl, WordDecl, FocusDecl)
    for _ in range(nsort):
        kind, count = reader.take(2)
        require(kind < len(sort_kinds), "invalid sort kind")
        payload = (tuple(Variant(reader.take(reader.byte())) for _ in range(count))
                   if kind == 1 else count)
        sorts.append(sort_kinds[kind](payload))
    directory = tuple(int.from_bytes(reader.take(2), "little") for _ in range(ntable + ndef))
    end = len(blob)
    boundaries = (*directory, end)
    require(directory[0] == reader.position and
            all(left < right for left, right in zip(directory, boundaries[1:])),
            "inconsistent directory offsets")

    tables = []
    for index in range(ntable):
        columns = reader.byte()
        require(1 <= columns <= 5, "invalid table column count")
        signature = tuple(reader.take(columns))
        rows = reader.byte()
        require(1 <= rows <= 200, "invalid table row count")
        rank_rows = tuple(tuple(reader.get(4) for _ in signature) for _ in range(rows))
        require(rank_rows == _radix(rank_rows, columns), "unsorted table rows")
        tables.append(Table(signature, rank_rows))
        reader.align()
        require(reader.position == boundaries[index + 1], "inconsistent table end")

    heads = []
    for offset, boundary in zip(directory[ntable:], boundaries[ntable + 1:]):
        arity = blob[offset]
        require(arity <= 8 and offset + 1 + arity < boundary, "invalid definition head")
        heads.append(tuple(blob[offset + 1:offset + 1 + arity]))
    tags = constructors(Library(sorts, (), (), 0))
    table_types = tuple(table.sorts for table in tables)
    definitions = []
    for index, signature in enumerate(heads, ntable):
        reader.take(1 + len(signature))
        narms = reader.byte()
        require(1 <= narms <= 10, "invalid arm count")
        clauses = []
        for _ in range(narms):
            kind, first, second, aux, nboxes = reader.take(5)
            guard_kind = GuardKind(kind)
            operands = {
                GuardKind.ATOM: (first,), GuardKind.TAG: (first,),
                GuardKind.SAME: (first, second), GuardKind.DIFFERENT: (first, second),
                GuardKind.EMPTY: (first,), GuardKind.NONEMPTY: (first,),
            }.get(guard_kind, ())
            require((operands or first == 0) and (len(operands) == 2 or second == 0)
                    and nboxes <= 16, "unused guard operand or invalid box count")
            boxes = []
            next_wire = len(signature)
            for _ in range(nboxes):
                op, auxiliary = Op(reader.get(8)), reader.get(8)
                types = box_types(op, auxiliary, tags, table_types, heads, sorts)
                wires = tuple(reader.get(5) for _ in types)
                for wire in wires:
                    require(wire <= next_wire, "local wires out of first-use order")
                    next_wire += wire == next_wire
                boxes.append(Box(op, wires, auxiliary))
            reader.align()
            clauses.append(Clause(Guard(guard_kind, operands, aux), boxes))
        require(reader.position == boundaries[index + 1], "inconsistent definition end")
        definitions.append(Def(signature, clauses))
    library = Library(sorts, tables, definitions, entry)
    _validate(library, public_signature, rooted=rooted)
    return library


def decode(blob, public_signature=None, *, L=LIBRARY_BITS):
    """Decode exactly one validated I1 image under the fixed public signature."""
    require(isinstance(blob, (bytes, bytearray)), "expected a library byte image")
    require(public_signature is None or isinstance(public_signature, PublicSignature),
            "invalid public signature")
    _check_length(len(blob), L)
    return _decode(blob, public_signature)
