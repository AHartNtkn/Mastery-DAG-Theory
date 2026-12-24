"""H1's byte image, with independently aligned table and arm bit streams."""

from .syntax import (
    LIBRARY_BITS, Box, Clause, Def, EnumDecl, Guard, GuardKind, Library, Op, Table,
    TreeDecl, Variant, _validate, box_types, constructors, ordinal, require, validate, wire_numbers,
)


class _Bits:
    def __init__(self):
        self.data = bytearray()
        self.bits = 0
        self.pending = 0

    def put(self, value, width):
        self.pending |= value << self.bits
        self.bits += width
        while self.bits >= 8:
            self.data.append(self.pending & 255)
            self.pending >>= 8
            self.bits -= 8

    def finish(self):
        if self.bits:
            self.data.append(self.pending)
        return self.data


class _Reader:
    def __init__(self, data):
        self.data = data
        self.position = 0
        self.bits = 0
        self.pending = 0

    def take(self, size):
        end = self.position + size
        require(end <= len(self.data), "truncated library image")
        result = self.data[self.position:end]
        self.position = end
        return result

    def byte(self):
        return self.take(1)[0]

    def get(self, width):
        while self.bits < width:
            self.pending |= self.byte() << self.bits
            self.bits += 8
        result = self.pending & ((1 << width) - 1)
        self.pending >>= width
        self.bits -= width
        return result

    def align(self):
        require(self.pending == 0, "nonzero end padding")
        self.bits = 0


def _image(library):
    header = bytearray((len(library.sorts), len(library.tables),
                        len(library.definitions), library.entry))
    for decl in library.sorts:
        if isinstance(decl, EnumDecl):
            header.extend((0, decl.cardinality))
        else:
            header.extend((1, len(decl.variants)))
            for variant in decl.variants:
                header.extend((len(variant.sorts), *variant.sorts))

    records = []
    for table in library.tables:
        record = bytearray((len(table.sorts), *table.sorts, len(table.rows)))
        packed = _Bits()
        for row in table.rows:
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


def _check_length(size, L):
    require(ordinal(L, None) and size * 8 <= L, "library exceeds L")


def encode(library, public_signature=None, *, L=LIBRARY_BITS):
    """Encode first-use wire ordinals. A supplied signature checks public symbols."""
    if public_signature is None:
        _validate(library, None)
    else:
        validate(library, public_signature)
    blob = _image(library)
    _check_length(len(blob), L)
    return blob


def _decode(blob, public_signature):
    reader = _Reader(blob)
    nsort, ntable, ndef, entry = reader.take(4)
    require(nsort <= 252 and ndef and entry < ndef, "invalid library counts")
    sorts = []
    for _ in range(nsort):
        kind, count = reader.take(2)
        require(kind in (0, 1), "invalid sort kind")
        sorts.append(EnumDecl(count) if kind == 0 else
                     TreeDecl(tuple(Variant(reader.take(reader.byte())) for _ in range(count))))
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
        tables.append(Table(signature, tuple(tuple(reader.get(4) for _ in signature)
                                             for _ in range(rows))))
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
            }.get(guard_kind, ())
            require((operands or first == 0) and (len(operands) == 2 or second == 0)
                    and nboxes <= 16, "unused guard operand or invalid box count")
            boxes = []
            next_wire = len(signature)
            for _ in range(nboxes):
                op, auxiliary = Op(reader.get(8)), reader.get(8)
                types = box_types(op, auxiliary, tags, table_types, heads)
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
    validate(library, public_signature)
    return library


def decode(blob, public_signature, *, L=LIBRARY_BITS):
    """Decode exactly one validated H1 image under the fixed public signature."""
    _check_length(len(blob), L)
    return _decode(blob, public_signature)
