"""C2's calibrated symbolic machine and its charged binary image.

The host integers in this module implement tagged words, addresses and external
meters. Programs never inspect their representation. Negative host references
name raw occurrences, which can be held in registers but cannot be linked into
paper. The paper meter bounds allocated handles independently of elapsed ticks.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import IntEnum
from hashlib import sha256
from struct import pack, unpack
from typing import Iterable

from .c1 import Incidence, NEXT, PUBLIC

DATA_WORDS = 16
ATTENTION = 20
PAPER_CELLS = 192
MAX_PAPER_CELLS = 98_304
PAPER_SLOTS = 8
MISS = 127
NULL = 0
_SYMBOL = MAX_PAPER_CELLS + 1
_RETURN = _SYMBOL + 128
_EMPTY_LINKS = (NULL,) * PAPER_SLOTS


class Op(IntEnum):
    COPY = 0
    EQ = 1
    NE = 2
    JUMP = 3
    CALL = 4
    RETURN = 5
    READ = 6
    FOLLOW = 7
    ALLOC = 8
    RELABEL = 9
    LINK = 10
    PROBE = 11
    STOP = 12
    FAIL = 13


# Wire opcode 14 distinguishes the register form of Probe.
_PROBE_REGISTER = 14
_FINAL_CODE_SLOT = 1 << 31
# Extended framing uses spare operand bits of a non-fallthrough instruction.
_DESCRIPTOR_GAP = 1 << 26
_GAP_COUNT_SHIFT = 10
_EXITS = (Op.JUMP, Op.RETURN, Op.STOP, Op.FAIL)
# Literal forms are separate dispatch entries after predecoding.
(_COPY, _EQ, _NE, _JUMP, _CALL, _RET, _READ, _FOLLOW,
 _ALLOC, _RELABEL, _LINK, _PROBE, _STOP, _FAIL) = map(int, Op)
(_COPY_LITERAL, _EQ_LITERAL, _NE_LITERAL, _ALLOC_LITERAL,
 _RELABEL_LITERAL, _UNLINK, _PROBE_LITERAL) = range(16, 23)


class ImageCapacityError(ValueError):
    """A well-shaped image exceeds a calibrated address field."""


@dataclass(frozen=True, slots=True)
class Reg:
    index: int


@dataclass(frozen=True, slots=True)
class Lit:
    value: int | None


@dataclass(frozen=True, slots=True)
class Instruction:
    op: Op
    args: tuple


def ins(op: Op, *args: object) -> Instruction:
    return Instruction(op, args)


Pair = tuple[int, int]


@dataclass(frozen=True, slots=True)
class Table:
    row_origin: int
    col_origin: int
    rows: tuple[tuple[Pair | None, ...], ...]

    def __post_init__(self) -> None:
        rows = tuple(tuple(None if cell is None else tuple(cell) for cell in row)
                     for row in self.rows)
        if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
            raise ValueError("probe table needs a nonempty rectangle")
        for origin, span in ((self.row_origin, len(rows)), (self.col_origin, len(rows[0]))):
            _uint(origin, 7, "axis origin")
            if span > 16 or origin + span > MISS:
                raise ValueError("probe axis exceeds its calibrated span or alphabet")
        for row in rows:
            for cell in row:
                if cell is not None:
                    if len(cell) != 2:
                        raise ValueError("probe payload needs exactly two symbols")
                    for symbol in cell:
                        _uint(symbol, 7, "payload symbol")
                        if symbol == MISS:
                            raise ValueError("payload cannot store the reserved miss symbol")
        object.__setattr__(self, "rows", rows)


def _uint(value: int, bits: int, name: str) -> int:
    if type(value) is not int or not 0 <= value < 1 << bits:
        raise ValueError(f"invalid {name}: {value!r}")
    return value


def _reg(operand: Reg) -> int:
    if not isinstance(operand, Reg):
        raise ValueError(f"expected register, received {operand!r}")
    return _uint(operand.index, 4, "data register")


def _operand(operand: Reg | Lit, *, symbol: bool = True, null: bool = True) -> int:
    if isinstance(operand, Reg):
        return 128 + _reg(operand)
    if isinstance(operand, Lit):
        if operand.value is None and null:
            return 144
        if operand.value is not None and symbol:
            return _uint(operand.value, 7, "literal symbol")
    raise ValueError(f"invalid operand {operand!r}")


def _read_operand(value: int) -> Reg | Lit:
    if value < 128:
        return Lit(value)
    if value < 144:
        return Reg(value - 128)
    if value == 144:
        return Lit(None)
    raise ValueError("reserved operand encoding")


def _slot(value: int) -> int:
    return _uint(value, 3, "paper/public slot")


def _pack_fields(*fields: tuple[int, int]) -> int:
    word = 0
    for value, width in fields:
        word = (word << width) | value
    return word


def _unpack_fields(word: int, *widths: int) -> tuple[int, ...]:
    values = []
    for width in reversed(widths):
        values.append(word & ((1 << width) - 1))
        word >>= width
    if word:
        raise ValueError("nonzero reserved bits")
    return tuple(reversed(values))


def _encode_instruction(instruction: Instruction, c: int, d: int, gap: int) -> int:
    op, args = instruction.op, instruction.args
    if not isinstance(op, Op):
        raise ValueError("expected a C2 opcode")

    def target(value: int) -> int:
        if _uint(value, 10, "PC target") >= c:
            raise ValueError("PC target outside code")
        return value + (d if value >= gap else 0)

    if op in (Op.COPY, Op.ALLOC, Op.RELABEL):
        dest, source = args
        fields = ((_reg(dest), 4), (_operand(source, null=False), 8))
    elif op in (Op.EQ, Op.NE):
        lhs, rhs, pc = args
        fields = ((_reg(lhs), 4), (_operand(rhs), 8), (target(pc), 10))
    elif op == Op.JUMP:
        (pc,) = args
        fields = ((target(pc), 10),)
    elif op == Op.CALL:
        dest, pc = args
        fields = ((_reg(dest), 4), (target(pc), 10))
    elif op in (Op.RETURN, Op.STOP):
        (reg,) = args
        fields = ((_reg(reg), 4),)
    elif op == Op.READ:
        dest, source = args
        fields = ((_reg(dest), 4), (_reg(source), 4))
    elif op == Op.FOLLOW:
        dest, source, slot = args
        fields = ((_reg(dest), 4), (_reg(source), 4), (_slot(slot), 3))
    elif op == Op.LINK:
        owner, slot, source = args
        fields = ((_reg(owner), 4), (_slot(slot), 3), (_operand(source, symbol=False), 8))
    elif op == Op.PROBE:
        descriptor, row, col, first, second = args
        if _uint(descriptor, 8, "table index") >= d:
            raise ValueError("probe target outside descriptors")
        fields = ((gap + descriptor, 8), (_reg(row), 4), (_reg(first), 4),
                  (_reg(second), 4), (_operand(col, null=False) & 127, 7))
        if isinstance(col, Reg):
            op = _PROBE_REGISTER
    elif op == Op.FAIL:
        () = args
        fields = ()
    return (int(op) << 27) | _pack_fields(*fields)


def _decode_instruction(word: int, gap: int, d: int) -> Instruction:
    opcode = word >> 27
    data = word & ((1 << 27) - 1)
    op = Op.PROBE if opcode == _PROBE_REGISTER else Op(opcode)
    if op in (Op.COPY, Op.ALLOC, Op.RELABEL):
        dest, source = _unpack_fields(data, 4, 8)
        args = (Reg(dest), _read_operand(source))
    elif op in (Op.EQ, Op.NE):
        lhs, rhs, pc = _unpack_fields(data, 4, 8, 10)
        args = (Reg(lhs), _read_operand(rhs), pc)
    elif op == Op.JUMP:
        args = _unpack_fields(data, 10)
    elif op == Op.CALL:
        dest, pc = _unpack_fields(data, 4, 10)
        args = (Reg(dest), pc)
    elif op in (Op.RETURN, Op.STOP):
        (reg,) = _unpack_fields(data, 4)
        args = (Reg(reg),)
    elif op == Op.READ:
        dest, source = _unpack_fields(data, 4, 4)
        args = (Reg(dest), Reg(source))
    elif op == Op.FOLLOW:
        dest, source, slot = _unpack_fields(data, 4, 4, 3)
        args = (Reg(dest), Reg(source), slot)
    elif op == Op.LINK:
        owner, slot, source = _unpack_fields(data, 4, 3, 8)
        args = (Reg(owner), slot, _read_operand(source))
    elif op == Op.PROBE:
        descriptor, row, first, second, col = _unpack_fields(data, 8, 4, 4, 4, 7)
        cue = Reg(col) if opcode == _PROBE_REGISTER else Lit(col)
        args = (descriptor - gap, Reg(row), cue, Reg(first), Reg(second))
    elif op == Op.FAIL:
        args = _unpack_fields(data)
    if op in (Op.EQ, Op.NE, Op.JUMP, Op.CALL) and args[-1] >= gap:
        if args[-1] < gap + d:
            raise ValueError("PC target points into descriptors")
        args = (*args[:-1], args[-1] - d)
    return Instruction(op, args)


def _image_sections(data: bytes) -> tuple[int, int, int]:
    """Recover logical code count, descriptor count and physical descriptor start."""
    slot = 0
    gap, d = 0, 0
    slot_count = len(data) // 4
    while slot < min(slot_count, 1024):
        word, = unpack(">I", data[4 * slot:4 * slot + 4])
        slot += 1
        if word & _FINAL_CODE_SLOT:
            c = slot - d
            if gap:
                return c, d, gap
            if 4 * slot < len(data):
                if slot >= slot_count:
                    raise ValueError("truncated descriptor")
                first, = unpack(">I", data[4 * slot:4 * slot + 4])
                d = (first & 1023) - slot
                if d < 1 or slot + d > min(256, slot_count):
                    raise ValueError("invalid descriptor region")
            return c, d, c
        if word >> 27 in _EXITS and word & _DESCRIPTOR_GAP:
            d = (word >> _GAP_COUNT_SHIFT) & 255
            if gap or not d or slot + d > 256:
                raise ValueError("invalid low-slot descriptor region")
            gap = slot
            slot += d
    raise ValueError("image has no final-code flag")


@dataclass(frozen=True, slots=True)
class Image:
    """Big-endian code and descriptors, followed by padded indexes and payloads.

    Instructions use five high mode/opcode bits and right-aligned operands.
    The highest mode bit marks the last code slot.
    Descriptor fields run high to low: row and column origins, row and column
    extents minus one, absolute 32-bit-slot index base. Index positions point
    to absolute 16-bit payload offsets, with all-one bits for a miss or pad.
    Payload pairs use two seven-bit symbols, first symbol in the higher bits.
    If descriptors are present, the first descriptor's index base is C+D.
    Together with the last-code flag, this frames the image within its bit charge.
    When C+D exceeds 256 and D is nonzero, place descriptors after the first
    unconditional exit. Its operand bit 26 signals the gap and bits 10–17
    encode D. Wire PC targets skip the gap; decoded code uses consecutive PCs.
    """

    code: tuple[Instruction, ...]
    tables: tuple[Table, ...]
    counts: tuple[int, int, int, int] = field(init=False)
    canonical_bytes: bytes = field(init=False, repr=False)

    def __post_init__(self) -> None:
        code, tables = tuple(self.code), tuple(self.tables)
        if any(type(entry) is not Instruction or type(entry.args) is not tuple for entry in code):
            raise ValueError("code must contain immutable instructions")
        if any(type(table) is not Table for table in tables):
            raise ValueError("descriptors must reference validated tables")
        c, d = len(code), len(tables)
        if c < 1:
            raise ValueError("C2 image requires at least one code slot")
        if not d and c > 256:
            raise ImageCapacityError("descriptorless images require C <= 256")
        if c + d > 1024:
            raise ImageCapacityError("code and descriptors exceed ten-bit addresses")
        gap = c
        if d and c + d > 256:
            gap = next((i for i, entry in enumerate(code, 1) if entry.op in _EXITS), c)
            if gap + d > 256:
                raise ImageCapacityError("descriptors must fit in the first 256 slots")
        words = [_encode_instruction(entry, c, d, gap) for entry in code]
        words[-1] |= _FINAL_CODE_SLOT
        if gap != c:
            words[gap - 1] |= _DESCRIPTOR_GAP | (d << _GAP_COUNT_SHIFT)
        descriptors = []
        indexes = []
        pool = {}
        for table in tables:
            row_count, col_count = len(table.rows), len(table.rows[0])
            base = c + d + len(indexes) // 2
            if base >= 1 << 10:
                raise ImageCapacityError("descriptor index base exceeds ten bits")
            descriptors.append(_pack_fields(
                (table.row_origin, 7), (table.col_origin, 7), (row_count - 1, 4),
                (col_count - 1, 4), (base, 10),
            ))
            for row in table.rows:
                for cell in row:
                    indexes.append(None if cell is None else pool.setdefault(cell, len(pool)))
            if len(indexes) % 2:
                indexes.append(None)

        offset = 2 * (c + d) + len(indexes)
        if offset + len(pool) > 65535:
            raise ImageCapacityError("library payload offset exceeds 16-bit address space")
        positions = [65535 if index is None else offset + index for index in indexes]
        payloads = [(first << 7) | second for first, second in pool]
        code_and_descriptors = pack(f">{c + d}I", *words[:gap], *descriptors, *words[gap:])
        data = pack(f">{len(positions) + len(payloads)}H", *positions, *payloads)
        object.__setattr__(self, "code", code)
        object.__setattr__(self, "tables", tables)
        object.__setattr__(self, "counts", (c, d, len(positions), len(payloads)))
        object.__setattr__(self, "canonical_bytes", code_and_descriptors + data)

    @property
    def bits(self) -> int:
        c, d, k, v = self.counts
        return 32 * (c + d) + 16 * (k + v)

    @property
    def sha256(self) -> str:
        return sha256(self.canonical_bytes).hexdigest()

    @classmethod
    def from_bytes(cls, data: bytes, code_slots: int | None = None,
                   descriptor_slots: int | None = None) -> Image:
        """Decode and validate a canonical image before it can be executed."""
        if len(data) < 4 or len(data) % 2:
            raise ValueError("truncated or misaligned image")
        c, d, gap = _image_sections(data)
        if ((code_slots is not None and code_slots != c)
                or (descriptor_slots is not None and descriptor_slots != d)):
            raise ValueError("declared section sizes differ from image framing")
        slots = unpack(f">{c+d}I", data[:4 * (c + d)])
        halfwords = unpack(f">{len(data)//2}H", data)
        words = list(slots[:gap] + slots[gap + d:])
        if gap != c:
            words[gap - 1] &= ~(_DESCRIPTOR_GAP | (255 << _GAP_COUNT_SHIFT))
        words[-1] &= ~_FINAL_CODE_SLOT
        code = tuple(_decode_instruction(word, gap, d) for word in words)
        descriptions = []
        end = 2 * (c + d)
        for word in slots[gap:gap + d]:
            row, col, height, width, base = _unpack_fields(word, 7, 7, 4, 4, 10)
            height += 1
            width += 1
            if base * 2 != end:
                raise ValueError("overlapping, unordered or disjoint indexes")
            size = height * width
            descriptions.append((row, col, height, width, end))
            end += size + size % 2
        if end > len(halfwords):
            raise ValueError("truncated index array")
        tables = []
        for row, col, height, width, base in descriptions:
            cells = []
            for pointer in halfwords[base:base + height * width]:
                if pointer == 65535:
                    cells.append(None)
                elif end <= pointer < len(halfwords):
                    cells.append(_unpack_fields(halfwords[pointer], 7, 7))
                else:
                    raise ValueError("index points outside payload pool")
            tables.append(Table(row, col, tuple(
                tuple(cells[i:i + width]) for i in range(0, len(cells), width)
            )))
        image = cls(code, tuple(tables))
        if image.canonical_bytes != data:
            raise ValueError("image has noncanonical padding, pointers or payloads")
        return image


@dataclass(frozen=True, slots=True)
class Limits:
    attention: int = ATTENTION
    paper: int = PAPER_CELLS
    ticks: int = 20000
    bits: int = 32768

    def __post_init__(self) -> None:
        for value, max_value in zip(
            (self.attention, self.paper, self.ticks, self.bits),
            (ATTENTION, MAX_PAPER_CELLS, 3_000_000, 32768),
        ):
            if type(value) is not int or not 0 <= value <= max_value:
                raise ValueError("limits must fit the C2 calibration")


@dataclass(frozen=True, slots=True)
class SkillLimits(Limits):
    ticks: int = 10000
    bits: int = 16384


@dataclass(frozen=True, slots=True)
class Tick:
    pc: int
    next_pc: int
    registers: tuple[int, ...]
    allocated: int
    probe: Pair | None
    """Observed pair or miss at a Probe, distinguished by the instruction at pc."""
    edit: tuple[int, int | None, int] | None
    """Owner, slot (None for a label), and written value in the machine state."""


@dataclass(frozen=True, slots=True)
class Replay:
    ticks: int
    paper: int
    attention: int
    bits: int
    reason: str | None
    root: int | None
    output: tuple[int, ...] | None
    submission: Incidence | None
    final_paper: tuple[tuple[int, tuple[int, ...]], ...] | None
    trace: tuple[Tick, ...]
    probes: tuple[tuple[int, int, int, int, Pair | None], ...]

    @property
    def used(self) -> tuple[int, int, int, int]:
        return self.attention, self.paper, self.ticks, self.bits


@dataclass(frozen=True, slots=True)
class ChargedReplay:
    """Inspection record. Offline grading is deliberately stored elsewhere."""

    image: Image
    mode: int
    bound: int
    prompt: Incidence
    limits: Limits
    skill_limits: SkillLimits | None
    contracts: tuple[object, ...]
    replay: Replay

    def steps(self) -> Iterable[tuple[int, Instruction, Tick]]:
        """Expose the ordered tick, instruction (with operands) and machine state."""
        for number, event in enumerate(self.replay.trace, 1):
            yield number, self.image.code[event.pc], event


def _predecode(instruction: Instruction) -> tuple[int, ...]:
    """Resolve wire operands once, outside the charged execution."""
    op, args = instruction.op, instruction.args
    if op in (Op.COPY, Op.ALLOC, Op.RELABEL):
        dest, source = args
        literals = {Op.COPY: _COPY_LITERAL, Op.ALLOC: _ALLOC_LITERAL,
                    Op.RELABEL: _RELABEL_LITERAL}
        if isinstance(source, Reg):
            return int(op), dest.index, source.index, 0, 0, 0
        return literals[op], dest.index, _SYMBOL + source.value, 0, 0, 0
    if op in (Op.EQ, Op.NE):
        lhs, rhs, pc = args
        if isinstance(rhs, Reg):
            return int(op), lhs.index, rhs.index, pc, 0, 0
        value = NULL if rhs.value is None else _SYMBOL + rhs.value
        return (_EQ_LITERAL if op == Op.EQ else _NE_LITERAL), lhs.index, value, pc, 0, 0
    if op == Op.LINK:
        owner, slot, source = args
        if isinstance(source, Reg):
            return int(op), owner.index, slot, source.index, 0, 0
        return _UNLINK, owner.index, slot, 0, 0, 0
    if op == Op.PROBE:
        descriptor, row, col, out1, out2 = args
        if isinstance(col, Reg):
            return int(op), descriptor, row.index, col.index, out1.index, out2.index
        return _PROBE_LITERAL, descriptor, row.index, _SYMBOL + col.value, out1.index, out2.index
    values = tuple(arg.index if isinstance(arg, Reg) else arg for arg in args)
    return (int(op), *values, *((0,) * (5 - len(values))))


def _word_output(labels: list[int], links: list[list[int]], root: int) -> tuple[int, ...] | None:
    seen = set()
    word = []
    while root:
        if root in seen:
            return None
        seen.add(root)
        label = labels[root - 1]
        edges = links[root - 1]
        if any(edges[:NEXT]) or any(edges[NEXT + 1:]):
            return None
        word.append(label - _SYMBOL)
        root = edges[NEXT]
    return tuple(word)


def _submission(labels: list[int], links: list[list[int]], root: int) -> Incidence:
    order = [root]
    indexes = {root: 0}
    for node in order:
        for target in links[node - 1]:
            if target and target not in indexes:
                indexes[target] = len(order)
                order.append(target)
    return Incidence(
        tuple(labels[node - 1] - _SYMBOL for node in order),
        tuple(tuple(indexes.get(target) for target in links[node - 1]) for node in order),
        (0,), PUBLIC,
    )


class Machine:
    """Execute the same instruction loop with or without external tracing."""

    def __init__(self, image: Image, limits: Limits = Limits(),
                 skill_limits: SkillLimits | None = SkillLimits()) -> None:
        self.image = image
        self.limits = limits
        self.skill_limits = skill_limits
        metered = limits if skill_limits is None else skill_limits
        if min(limits.attention, metered.attention) < ATTENTION:
            raise ValueError("the fixed C2 bank occupies 20 words")
        if image.bits > min(limits.bits, metered.bits):
            raise ValueError("image exceeds total or per-skill storage ceiling")
        self._bits = image.bits
        self._tick_limit = min(limits.ticks, metered.ticks)
        self._paper_limit = min(limits.paper, metered.paper)
        self._code = tuple(_predecode(entry) for entry in image.code)
        self._tables = tuple(
            (table.row_origin + _SYMBOL, table.col_origin + _SYMBOL,
             len(table.rows), len(table.rows[0]),
             tuple((_SYMBOL + pair[0], _SYMBOL + pair[1]) if pair is not None else None
                   for row in table.rows for pair in row))
            for table in image.tables
        )

    def charged_replay(self, prompt: Incidence, *, mode: int, bound: int,
                       contracts: Iterable[object] = ()) -> ChargedReplay:
        return ChargedReplay(
            self.image, mode, bound, prompt, self.limits, self.skill_limits,
            tuple(contracts), self.run(prompt, trace=True),
        )

    def run(self, prompt: Incidence, *, trace: bool = False, profile: bool = False,
            submission: bool = False) -> Replay:
        return self._run(prompt, trace=trace, profile=profile, submission=submission)

    def _run(self, prompt, *, trace=False, profile=False, submission=False, start=None,
             checked=None, observe=None, probe_checkpoints=None, miss_tick=None, undo=None):
        if prompt.vocabulary is not PUBLIC and prompt.vocabulary != PUBLIC:
            raise ValueError("raw structure does not use the calibrated C3a medium")
        if start is None:
            pc = tick = 0
            reg = [NULL] * DATA_WORDS
            reg[0] = -prompt.entries[0] - 1
            labels, links = [], []
        else:
            pc, tick, reg, labels, links = start
        public_labels = prompt.labels
        public_links = prompt.links
        steps = []
        probes = []
        collect_probes = profile or trace
        code, tables = self._code, self._tables
        code_size = len(code)
        tick_limit, paper_limit = self._tick_limit, self._paper_limit
        allocated = len(labels)
        if start is not None and (not 0 <= pc < code_size or not 0 <= tick <= tick_limit
                                  or len(reg) != DATA_WORDS or allocated > paper_limit
                                  or len(links) != allocated):
            raise ValueError("resumed state exceeds the C2 execution meter")
        root = None
        reason = None
        tags = {} if checked is None else checked.tags
        watermark = 0

        while tick < tick_limit:
            at = pc
            op, a, b, c, d, e = code[pc]
            tick += 1
            pc += 1
            observed = None
            edit = None

            if op == _READ:
                cursor = reg[b]
                if tags and tags.get(cursor):
                    raise ValueError("invocation read an envelope tag")
                if cursor < NULL:
                    reg[a] = _SYMBOL + public_labels[-cursor - 1]
                elif NULL < cursor <= allocated:
                    reg[a] = labels[cursor - 1]
                else:
                    reason = "invalid observation handle"

            elif op == _FOLLOW:
                cursor = reg[b]
                if cursor < NULL:
                    target = public_links[-cursor - 1][c]
                    reg[a] = NULL if target is None else -target - 1
                elif NULL < cursor <= allocated:
                    reg[a] = links[cursor - 1][c]
                else:
                    reason = "invalid observation handle"

            elif op == _COPY:
                reg[a] = reg[b]
            elif op == _COPY_LITERAL:
                reg[a] = b

            elif op in (_EQ, _NE, _EQ_LITERAL, _NE_LITERAL):
                left = reg[a]
                right = reg[b] if op == _EQ or op == _NE else b
                if (left >= _RETURN or right >= _RETURN
                        or (left < _SYMBOL) != (right < _SYMBOL)):
                    reason = "incompatible test operands"
                elif (left == right) == (op == _EQ or op == _EQ_LITERAL):
                    pc = c

            elif op == _ALLOC or op == _ALLOC_LITERAL:
                label = reg[b] if op == _ALLOC else b
                if not _SYMBOL <= label < _SYMBOL + MISS:
                    reason = "invalid paper label"
                elif allocated == paper_limit:
                    reason = "paper limit"
                else:
                    labels.append(label)
                    links.append(list(_EMPTY_LINKS))
                    allocated += 1
                    reg[a] = allocated
                    if trace:
                        edit = allocated, None, label

            elif op == _LINK or op == _UNLINK:
                owner = reg[a]
                target = reg[c] if op == _LINK else NULL
                if NULL < owner <= allocated and NULL <= target <= allocated:
                    if owner <= watermark:
                        raise ValueError("invocation mutated borrowed paper")
                    if undo is not None:
                        undo.append((links[owner - 1], b, links[owner - 1][b]))
                    links[owner - 1][b] = target
                    if trace:
                        edit = owner, b, target
                else:
                    reason = "invalid paper link"

            elif op == _PROBE or op == _PROBE_LITERAL:
                row, col = reg[b], reg[c] if op == _PROBE else c
                if not (_SYMBOL <= row < _RETURN and _SYMBOL <= col < _RETURN):
                    reason = "invalid probe cue"
                else:
                    if probe_checkpoints is not None and tick - 1 in probe_checkpoints:
                        probe_checkpoints[tick - 1](at, tick - 1, reg.copy(), labels, links)
                    row_origin, col_origin, height, width, positions = tables[a]
                    i, j = row - row_origin, col - col_origin
                    pair = (positions[i * width + j] if tick - 1 != miss_tick
                            and 0 <= i < height and 0 <= j < width else None)
                    if pair is None:
                        if checked is not None:
                            raise ValueError("invocation replay encountered a probe miss")
                        reg[d] = reg[e] = _SYMBOL + MISS
                    else:
                        reg[d], reg[e] = pair
                        if collect_probes:
                            observed = pair[0] - _SYMBOL, pair[1] - _SYMBOL
                    if collect_probes:
                        probes.append((at, a, row - _SYMBOL, col - _SYMBOL, observed))

            elif op == _JUMP:
                pc = a
            elif op == _CALL:
                if pc < code_size:
                    reg[a] = _RETURN + pc
                    pc = b
                    if checked is not None:
                        summary = checked.enter(at, pc, reg[0], tick - 1, allocated, labels, links,
                                                len(probes), tick_limit, paper_limit, watermark)
                        if summary is not None:
                            tick += summary.ticks - 1
                            probes.extend(summary.probes)
                            reg[0] = summary.instantiate(labels, links, allocated)
                            allocated += summary.cells
                            pc = at + 1
                            continue
                        watermark = allocated
                else:
                    reason = "invalid saved continuation"
            elif op == _RET:
                continuation = reg[a] - _RETURN
                if 0 <= continuation < code_size:
                    pc = continuation
                else:
                    reason = "invalid return"

            elif op == _RELABEL or op == _RELABEL_LITERAL:
                owner, label = reg[a], reg[b] if op == _RELABEL else b
                if NULL < owner <= allocated and _SYMBOL <= label < _SYMBOL + MISS:
                    if owner <= watermark:
                        raise ValueError("invocation mutated borrowed paper")
                    if undo is not None:
                        undo.append((labels, owner - 1, labels[owner - 1]))
                    labels[owner - 1] = label
                    if trace:
                        edit = owner, None, label
                else:
                    reason = "invalid paper relabel"

            elif op == _STOP:
                if NULL < reg[a] <= allocated:
                    root = reg[a]
                else:
                    reason = "invalid submission root"
            elif op == _FAIL:
                reason = "unresolved stop"

            if pc >= code_size and reason is None and root is None:
                reason = "PC outside code"
            if trace:
                steps.append(Tick(at, pc, tuple(reg), allocated, observed, edit))
            if reason is None:
                if observe is not None:
                    observe(at, pc, op, tick - 1, probes)
                if checked is not None:
                    if op == _RET:
                        watermark = checked.leave(pc, reg[0], tick, allocated, labels, links, probes)
                    elif root is not None and checked.stack:
                        raise ValueError("execution abandoned a live invocation")
            if reason is not None or root is not None:
                break

        if reason is None and root is None:
            reason = "tick limit"
        output = _word_output(labels, links, root) if root is not None else None
        graph = _submission(labels, links, root) if root is not None and (trace or submission) else None
        final_paper = (
            tuple((label - _SYMBOL, tuple(row)) for label, row in zip(labels, links))
            if trace else None
        )
        return Replay(tick, allocated, ATTENTION, self._bits, reason, root,
                      output, graph, final_paper, tuple(steps), tuple(probes))
