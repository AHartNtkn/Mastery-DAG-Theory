"""A1 binary images and checked relocation for the C2 instruction set."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from hashlib import sha256
from struct import pack, unpack, unpack_from
from types import MappingProxyType, SimpleNamespace

from ..c123 import c2

MAX_CODE = 1 << 14
MAX_TABLES = 1 << 8
MAX_HALFWORDS = (1 << 16) - 1
MISS_INDEX = MAX_HALFWORDS
HEADER_BITS = 64

_TARGETS = frozenset((c2.Op.EQ, c2.Op.NE, c2.Op.JUMP, c2.Op.CALL))
_NO_FALLTHROUGH = frozenset((c2.Op.JUMP, c2.Op.RETURN, c2.Op.STOP, c2.Op.FAIL))


def _check_counts(c: int, d: int, k: int, vp: int) -> None:
    if not (1 <= c <= MAX_CODE and 0 <= d <= MAX_TABLES
            and 0 <= k <= MAX_HALFWORDS and 0 <= vp <= MAX_HALFWORDS):
        raise c2.ImageCapacityError("section counts exceed A1 binary capacity")


def _instruction_word(instruction: c2.Instruction, c: int, d: int) -> int:
    op, args = instruction.op, instruction.args
    if op not in _TARGETS:
        # Non-control operand fields are unchanged from C2, with descriptors
        # occupying their own address space starting at zero.
        return c2._encode_instruction(instruction, c, d, 0)
    if not isinstance(op, c2.Op):
        raise ValueError("expected a C2 opcode")
    if op in (c2.Op.EQ, c2.Op.NE):
        lhs, rhs, target = args
        fields = ((c2._reg(lhs), 4), (c2._operand(rhs), 8), (target, 14))
    elif op == c2.Op.CALL:
        continuation, target = args
        fields = ((c2._reg(continuation), 4), (target, 14))
    else:
        (target,) = args
        fields = ((target, 14),)
    if c2._uint(target, 14, "PC target") >= c:
        raise ValueError("PC target outside code")
    return int(op) << 27 | c2._pack_fields(*fields)


def _read_instruction(word: int) -> c2.Instruction:
    opcode, data = word >> 27, word & ((1 << 27) - 1)
    if opcode not in _TARGETS:
        return c2._decode_instruction(word, 0, 0)
    op = c2.Op(opcode)
    if op in (c2.Op.EQ, c2.Op.NE):
        lhs, rhs, target = c2._unpack_fields(data, 4, 8, 14)
        return c2.ins(op, c2.Reg(lhs), c2._read_operand(rhs), target)
    if op == c2.Op.CALL:
        reg, target = c2._unpack_fields(data, 4, 14)
        return c2.ins(op, c2.Reg(reg), target)
    return c2.ins(op, *c2._unpack_fields(data, 14))


def bit_count(counts: tuple[int, int, int, int]) -> int:
    c, d, k, vp = counts
    return HEADER_BITS + 32 * c + 64 * d + 16 * (k + vp)


@dataclass(frozen=True, slots=True)
class BinaryImage:
    """Big-endian header, code, descriptors, indexes and interned payload pairs.

    Descriptor bases are relative to the index halfword array. Index values
    are relative to the pair array. All reserved bits are zero.
    """

    code: tuple[c2.Instruction, ...]
    tables: tuple[c2.Table, ...] = ()
    counts: tuple[int, int, int, int] = field(init=False)
    canonical_bytes: bytes = field(init=False, repr=False)

    def __post_init__(self) -> None:
        code, tables = tuple(self.code), tuple(self.tables)
        if any(type(ins) is not c2.Instruction or type(ins.args) is not tuple for ins in code):
            raise ValueError("code must contain immutable C2 instructions")
        if any(type(table) is not c2.Table for table in tables):
            raise ValueError("images require validated C2 tables")
        c, d = len(code), len(tables)
        _check_counts(c, d, 0, 0)
        words = [_instruction_word(ins, c, d) for ins in code]
        descriptors: list[int] = []
        positions: list[int] = []
        pool: dict[c2.Pair, int] = {}
        for table in tables:
            height, width = len(table.rows), len(table.rows[0])
            base = len(positions)
            if base + height * width > MAX_HALFWORDS:
                raise c2.ImageCapacityError("table rectangle exceeds 16-bit index array")
            descriptors.append(c2._pack_fields(
                (table.row_origin, 7), (table.col_origin, 7), (height - 1, 4),
                (width - 1, 4), (base, 16),
            ))
            for row in table.rows:
                for cell in row:
                    positions.append(MISS_INDEX if cell is None else pool.setdefault(cell, len(pool)))
        counts = (c, d, len(positions), len(pool))
        _check_counts(*counts)
        payload = [(first << 7) | second for first, second in pool]
        data = (pack(">4H", *counts) + pack(f">{c}I", *words)
                + pack(f">{d}Q", *descriptors)
                + pack(f">{len(positions) + len(payload)}H", *positions, *payload))
        if len(data) * 8 != bit_count(counts):
            raise ValueError("encoded image and physical bit count disagree")
        object.__setattr__(self, "code", code)
        object.__setattr__(self, "tables", tables)
        object.__setattr__(self, "counts", counts)
        object.__setattr__(self, "canonical_bytes", data)

    def __hash__(self) -> int:
        return hash(self.canonical_bytes)

    @property
    def bits(self) -> int:
        return bit_count(self.counts)

    @property
    def sha256(self) -> str:
        return sha256(self.canonical_bytes).hexdigest()

    @classmethod
    def from_bytes(cls, data: bytes) -> BinaryImage:
        if len(data) < HEADER_BITS // 8:
            raise ValueError("truncated A1 header")
        c, d, k, vp = unpack_from(">4H", data)
        _check_counts(c, d, k, vp)
        if len(data) * 8 != bit_count((c, d, k, vp)):
            raise ValueError("image length disagrees with its header")
        code_end = 8 + 4 * c
        index_start = code_end + 8 * d
        code = tuple(map(_read_instruction, unpack(f">{c}I", data[8:code_end])))
        descriptors = unpack(f">{d}Q", data[code_end:index_start])
        positions = unpack_from(f">{k}H", data, index_start)
        payload = tuple(c2._unpack_fields(value, 7, 7)
                        for value in unpack_from(f">{vp}H", data, index_start + 2 * k))
        end = 0
        tables = []
        for descriptor in descriptors:
            row, col, height, width, base = c2._unpack_fields(descriptor, 7, 7, 4, 4, 16)
            height, width = height + 1, width + 1
            if base != end or base + height * width > k:
                raise ValueError("table rectangles must partition the index array consecutively")
            end = base + height * width
            cells = []
            for pointer in positions[base:end]:
                if pointer == MISS_INDEX:
                    cells.append(None)
                elif pointer < vp:
                    cells.append(payload[pointer])
                else:
                    raise ValueError("table index points outside payload array")
            tables.append(c2.Table(row, col, tuple(
                tuple(cells[start:start + width]) for start in range(0, len(cells), width)
            )))
        if end != k:
            raise ValueError("unreferenced table indexes")
        image = cls(code, tuple(tables))
        if image.canonical_bytes != data:
            raise ValueError("noncanonical binary image")
        return image


@dataclass(frozen=True, slots=True)
class CodeRef:
    """A relocation-stable code site, within a named physical module."""

    module: str
    pc: int = 0

    def __post_init__(self) -> None:
        if type(self.module) is not str or not self.module or type(self.pc) is not int or self.pc < 0:
            raise ValueError("a code site needs a named module and nonnegative integer address")


@dataclass(frozen=True, slots=True)
class Module:
    """An immutable block with local numeric or external symbolic transfers."""

    name: str
    code: tuple[c2.Instruction, ...]
    tables: tuple[c2.Table, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "code", tuple(self.code))
        object.__setattr__(self, "tables", tuple(self.tables))
        if not isinstance(self.name, str) or not self.name or not self.code:
            raise ValueError("every physical module needs a name and code")
        _check_counts(len(self.code), len(self.tables), 0, 0)
        if any(type(ins) is not c2.Instruction or type(ins.args) is not tuple for ins in self.code):
            raise ValueError("code must contain immutable C2 instructions")
        if self.code[-1].op not in _NO_FALLTHROUGH:
            raise ValueError("module must explicitly transfer control across seams")
        # Validate the source image's operands independently of placement.
        for ins in self.code:
            if ins.op in _TARGETS and isinstance(ins.args[-1], CodeRef):
                ins = c2.ins(ins.op, *ins.args[:-1], 0)
            _instruction_word(ins, len(self.code), len(self.tables))
        if any(type(table) is not c2.Table for table in self.tables):
            raise ValueError("module descriptors must reference validated tables")

    @classmethod
    def from_image(cls, name: str, image: c2.Image | BinaryImage) -> Module:
        return cls(name, image.code, image.tables)


@dataclass(frozen=True, slots=True)
class Atom:
    """A unit of stored information, identified by actual storage and bindings."""

    kind: str
    payload: Module | c2.Table | c2.Pair | None = None

    @property
    def counts(self) -> tuple[int, int, int, int]:
        if self.kind == "code":
            return len(self.payload.code), 0, 0, 0
        if self.kind == "table":
            return 0, 1, len(self.payload.rows) * len(self.payload.rows[0]), 0
        if self.kind == "pair":
            return 0, 0, 0, 1
        if self.kind == "header":
            return 0, 0, 0, 0
        raise ValueError(f"unknown atom kind {self.kind!r}")

    @property
    def bits(self) -> int:
        return HEADER_BITS if self.kind == "header" else bit_count(self.counts) - HEADER_BITS


def module_atoms(modules: Iterable[Module]) -> frozenset[Atom]:
    """Return union-accountable physical atoms before fixing linked addresses."""
    modules = tuple(modules)
    tables = {table for module in modules for table in module.tables}
    pairs = {cell for table in tables for row in table.rows for cell in row if cell is not None}
    return frozenset((
        Atom("header"), *(Atom("code", module) for module in modules),
        *(Atom("table", table) for table in tables), *(Atom("pair", pair) for pair in pairs),
    ))


def _target(module: Module, ins: c2.Instruction) -> CodeRef:
    target = ins.args[-1]
    return target if isinstance(target, CodeRef) else CodeRef(module.name, target)


@dataclass(frozen=True, slots=True)
class LinkedImage:
    """One executable installation and its proof-relevant relocation map."""

    image: BinaryImage
    modules: Mapping[str, Module]
    entry: CodeRef
    atoms: frozenset[Atom]
    sites: tuple[CodeRef, ...]
    addresses: Mapping[CodeRef, int]
    entry_footprints: Mapping[CodeRef, int]
    entry_atoms: Mapping[CodeRef, frozenset[Atom]]
    router: frozenset[str]
    local_limit: int

    @property
    def bits(self) -> int:
        return self.image.bits

    def footprint(self, entry: CodeRef) -> int:
        return self.entry_footprints[entry]

    def footprint_atoms(self, entry: CodeRef) -> frozenset[Atom]:
        return self.entry_atoms[entry]

    def machine(self, limits: c2.Limits = c2.Limits()) -> c2.Machine:
        """Use the original C2 loop after checking A1's separate local bounds."""
        if max(self.entry_footprints.values(), default=0) > limits.bits:
            raise ValueError("a linked entry exceeds the execution storage ceiling")
        # C2's original constructor meters its complete, unlinked Image. A1's
        # linker already checked each local footprint and any installation cap.
        metering = SimpleNamespace(attention=limits.attention, paper=limits.paper,
                                   ticks=limits.ticks, bits=self.image.bits)
        machine = c2.Machine(self.image, metering, skill_limits=None)
        machine.limits = limits
        return machine

    def verify_relocation(self) -> None:
        """Check instructions, descriptor bindings, fallthrough and sealed returns."""
        if self.sites[0] != self.entry or len(self.sites) != len(self.image.code):
            raise ValueError("entry or code size disagrees with relocation")
        if len(self.addresses) != len(self.sites):
            raise ValueError("relocation aliases distinct code sites")
        for pc, site in enumerate(self.sites):
            if self.addresses[site] != pc:
                raise ValueError("relocation is not invertible")
            module = self.modules[site.module]
            source, instruction = module.code[site.pc], self.image.code[pc]
            if instruction.op != source.op:
                raise ValueError("opcode changed during relocation")
            if instruction.op in _TARGETS:
                if (self.sites[instruction.args[-1]] != _target(module, source)
                        or instruction.args[:-1] != source.args[:-1]):
                    raise ValueError("incorrect relocated control transfer")
            elif instruction.op == c2.Op.PROBE:
                if (self.image.tables[instruction.args[0]] != module.tables[source.args[0]]
                        or instruction.args[1:] != source.args[1:]):
                    raise ValueError("incorrect relocated table binding")
            elif instruction != source:
                raise ValueError("nonrelocatable operands changed")
            if instruction.op not in _NO_FALLTHROUGH:
                if pc + 1 == len(self.sites) or self.sites[pc + 1] != CodeRef(site.module, site.pc + 1):
                    raise ValueError("fallthrough or return crosses an unmarked seam")


def _closure(start: Iterable[str], dependencies: Mapping[str, set[str]]) -> set[str]:
    pending = list(start)
    reached = set(pending)
    while pending:
        for target in dependencies[pending.pop()] - reached:
            reached.add(target)
            pending.append(target)
    return reached


def link(
    modules: Iterable[Module],
    *,
    entry: CodeRef,
    local_limit: int = 32768,
    storage_limit: int | None = None,
    entries: Iterable[CodeRef] = (),
    router: Iterable[str] = (),
) -> LinkedImage:
    """Pack fixed modules and verify their code/table relocation.

    For a shared dispatcher, give its modules in router and the controller
    entries in entries. A router's own storage is bounded, and every root
    footprint includes the router and the root's dependency closure.
    """
    if type(local_limit) is not int or local_limit < 0:
        raise ValueError("local storage limit must be a nonnegative integer")
    if storage_limit is not None and (type(storage_limit) is not int or storage_limit < 0):
        raise ValueError("installation storage limit must be a nonnegative integer")
    by_name: dict[str, Module] = {}
    for module in modules:
        if by_name.setdefault(module.name, module) != module:
            raise ValueError(f"incompatible bindings for module {module.name!r}")
    if entry.module not in by_name or not 0 <= entry.pc < len(by_name[entry.module].code):
        raise ValueError("entry points outside linked code")
    router = frozenset(router)
    entries = tuple(dict.fromkeys(entries))
    if router and (entry.module not in router or not entries or not router <= by_name.keys()):
        raise ValueError("a linked router requires a dispatcher entry and bounded controller entries")
    if entry.pc:
        boot = Module("$entry", (c2.ins(c2.Op.JUMP, entry),))
        if boot.name in by_name:
            raise ValueError("entry trampoline name conflicts with a module")
        by_name[boot.name] = boot
        entry = CodeRef(boot.name)
        if router:
            router |= {boot.name}
    order = (entry.module, *sorted(by_name.keys() - {entry.module}))
    sites = tuple(CodeRef(name, pc) for name in order for pc in range(len(by_name[name].code)))
    addresses = {site: pc for pc, site in enumerate(sites)}
    table_index = {table: index for index, table in enumerate(dict.fromkeys(
        table for name in order for table in by_name[name].tables
    ))}
    dependencies: dict[str, set[str]] = {name: set() for name in order}
    code: list[c2.Instruction] = []
    dispatch_targets: set[CodeRef] = set()
    for site in sites:
        module = by_name[site.module]
        ins = module.code[site.pc]
        if ins.op in _TARGETS:
            target = _target(module, ins)
            if target not in addresses:
                raise ValueError(f"unresolved code relocation {target!r}")
            dependencies[module.name].add(target.module)
            if site.module in router and target.module not in router:
                dispatch_targets.add(target)
            ins = c2.ins(ins.op, *ins.args[:-1], addresses[target])
        elif ins.op == c2.Op.PROBE:
            descriptor, *args = ins.args
            ins = c2.ins(ins.op, table_index[module.tables[descriptor]], *args)
        code.append(ins)
    if router and dispatch_targets - set(entries):
        raise ValueError("dispatcher transfers to an undeclared controller entry")
    footprints: dict[CodeRef, int] = {}
    entry_atoms: dict[CodeRef, frozenset[Atom]] = {}
    for root in (entry, *entries):
        if root not in addresses:
            raise ValueError(f"footprint entry points outside linked code {root!r}")
        needed = router if router and root == entry else _closure((root.module,), dependencies) | router
        footprint_atoms = module_atoms(by_name[name] for name in needed)
        footprint = sum(atom.bits for atom in footprint_atoms)
        if footprint > local_limit:
            raise ValueError(f"linked entry {root!r} exceeds local storage ceiling")
        footprints[root] = footprint
        entry_atoms[root] = footprint_atoms
    image = BinaryImage(tuple(code), tuple(table_index))
    atoms = module_atoms(by_name.values())
    if sum(atom.bits for atom in atoms) != image.bits:
        raise ValueError("physical atom union disagrees with linked image length")
    if storage_limit is not None and image.bits > storage_limit:
        raise ValueError("linked image exceeds total storage ceiling")
    linked = LinkedImage(image, MappingProxyType(by_name), entry, atoms, sites,
                         MappingProxyType(addresses), MappingProxyType(footprints),
                         MappingProxyType(entry_atoms), router, local_limit)
    linked.verify_relocation()
    return linked
