"""The finite sheet and the syntax of a local strategy."""

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction

Cell = str | None
Offset = tuple[int, int]
DIRECTIONS = {"N": (-1, 0), "S": (1, 0), "E": (0, 1), "W": (0, -1)}
CORNERS = {"NW": (False, False), "NE": (False, True),
           "SW": (True, False), "SE": (True, True)}


def glyph(value):
    return isinstance(value, str) and bool(value)


@dataclass(frozen=True)
class Board:
    rows: tuple[tuple[Cell, ...], ...]

    def __post_init__(self):
        if not self.rows or not self.rows[0]:
            raise ValueError("empty board")
        width = len(self.rows[0])
        if any(len(row) != width for row in self.rows):
            raise ValueError("nonrectangular board")
        if any(cell is not None and not glyph(cell) for row in self.rows for cell in row):
            raise ValueError("invalid board glyph")

    @classmethod
    def from_strings(cls, *rows: str):
        if len(rows) == 1 and not isinstance(rows[0], str):
            rows = tuple(rows[0])
        return cls(tuple(tuple(None if cell == "." else cell for cell in row) for row in rows))

    @property
    def shape(self):
        return len(self.rows), len(self.rows[0])

    def contains(self, site: Offset):
        row, col = site
        height, width = self.shape
        return 0 <= row < height and 0 <= col < width

    def _ink_and_alphabet(self, alphabet, check):
        ink = 0
        valid = True
        cells_until_check = 0
        for row in self.rows:
            for start in range(0, len(row), 256):
                chunk = row[start:start + 256]
                if check is not None:
                    if cells_until_check < len(chunk):
                        check()
                        cells_until_check = 256
                    cells_until_check -= len(chunk)
                ink += len(chunk) - chunk.count(None)
                if alphabet is not None and valid:
                    valid = all(cell is None or cell in alphabet for cell in chunk)
        return ink, valid

    def _with_deposits(self, writes, check):
        if not writes:
            return self

        def copy(items):
            if check is None:
                return list(items)
            result = []
            for start in range(0, len(items), 256):
                check()
                result.extend(items[start:start + 256])
            return result

        rows = copy(self.rows)
        for row, deposits in writes.items():
            cells = copy(rows[row])
            for i, (col, mark) in enumerate(deposits.items(), 1):
                if check is not None and i % 256 == 0:
                    check()
                cells[col] = mark
            rows[row] = tuple(cells)
        # Replay deposits valid glyphs at sampled sites, preserving the board invariant.
        result = object.__new__(Board)
        object.__setattr__(result, "rows", tuple(rows))
        return result


@dataclass(frozen=True)
class Relation:
    rows: frozenset[tuple[str, ...]]
    arity: int | None = None

    def __post_init__(self):
        arity = self.arity
        if arity is None and self.rows:
            arity = len(next(iter(self.rows)))
        if not arity or arity < 1:
            raise ValueError("relation needs a positive arity")
        if any(len(row) != arity or not all(map(glyph, row)) for row in self.rows):
            raise ValueError("invalid relation row")
        object.__setattr__(self, "arity", arity)

    @classmethod
    def from_strings(cls, *rows: str):
        return cls(frozenset(map(tuple, rows)))

    @property
    def key(self):
        return self.arity, tuple(sorted(self.rows))

    def supports(self, observed: tuple[Cell, ...]):
        return frozenset(self._matching_rows(observed))

    def _matching_rows(self, observed, check=None):
        if len(observed) != self.arity or observed.count(None) != 1:
            raise ValueError("retrieval needs one blank at the relation's arity")
        for i, row in enumerate(self.rows, 1):
            if check is not None and i % 128 == 0:
                check()
            if all(cell is None or cell == mark for cell, mark in zip(observed, row)):
                yield row


@dataclass(frozen=True)
class Write:
    ports: tuple[Offset, ...]
    relation: Relation


@dataclass(frozen=True)
class Step:
    direction: str


@dataclass(frozen=True)
class FrameTest:
    direction: str


@dataclass(frozen=True)
class BlankTest:
    offset: Offset


@dataclass(frozen=True)
class CellEqTest:
    offset1: Offset
    offset2: Offset


@dataclass(frozen=True)
class LitEqTest:
    offset: Offset
    literal: str


Test = FrameTest | BlankTest | CellEqTest | LitEqTest


@dataclass(frozen=True)
class Guard:
    test: Test
    then_block: "Block"
    else_block: "Block"


@dataclass(frozen=True)
class Sweep:
    direction: str
    check_frame: bool
    body: "Block"


@dataclass(frozen=True)
class Exit:
    pass


Instruction = Write | Step | Guard | Sweep | Exit
Block = tuple[Instruction, ...]


@dataclass(frozen=True)
class TaskCase:
    board: Board
    answer_region: tuple[Offset, ...]
    expected: tuple[Cell, ...]

    def __post_init__(self):
        if (len(self.answer_region) != len(self.expected)
                or len(set(self.answer_region)) != len(self.answer_region)
                or any(not self.board.contains(site) for site in self.answer_region)
                or any(cell is not None and not glyph(cell) for cell in self.expected)):
            raise ValueError("invalid answer region or expected contents")

    def accepts(self, board: Board):
        return all(board.rows[row][col] == cell
                   for (row, col), cell in zip(self.answer_region, self.expected))


@dataclass(frozen=True)
class TaskSpec:
    name: str
    signature: str
    start_corner: str
    cases: tuple[TaskCase, ...]

    def __post_init__(self):
        if self.start_corner not in CORNERS or not self.cases:
            raise ValueError("task needs a starting corner and cases")


@dataclass(frozen=True)
class Caps:
    window: tuple[int, int, int, int] = (0, 0, -1, 1)
    k: int = 4
    max_area: int = 10_000
    max_ink: int = 10_000
    max_ticks: int = 100_000
    max_table_rows: int = 1_000
    max_description: int = 10_000
    max_nodes: int = 100
    alphabet: frozenset[str] | None = None

    def __post_init__(self):
        top, bottom, left, right = self.window
        if not (top <= 0 <= bottom and left <= 0 <= right):
            raise ValueError("window must contain the origin")
        if self.k < 1 or min(self.max_area, self.max_ink, self.max_ticks,
                             self.max_table_rows, self.max_description, self.max_nodes) < 0:
            raise ValueError("invalid cap")
        if self.alphabet is not None and not all(map(glyph, self.alphabet)):
            raise ValueError("invalid alphabet")

    def contains_offset(self, offset: Offset):
        row, col = offset
        top, bottom, left, right = self.window
        return top <= row <= bottom and left <= col <= right


@dataclass(frozen=True)
class Prices:
    b: Fraction = Fraction(1)
    t: Fraction = Fraction(1)
    p: Fraction = Fraction(0)
    s: Fraction = Fraction(1)
    e: Fraction = Fraction(1)
    alpha: Fraction = Fraction(1)
    gamma: Fraction = Fraction(1)
    H: Fraction = Fraction(100)
    rho: Fraction = Fraction(1, 8)
    c: Fraction = Fraction(1)

    def __post_init__(self):
        for name in ("b", "t", "p", "s", "e", "alpha", "gamma", "H", "rho", "c"):
            value = Fraction(getattr(self, name))
            if value < 0:
                raise ValueError("negative price or threshold")
            object.__setattr__(self, name, value)
        if not 0 < self.rho < 1:
            raise ValueError("fluency tariff must lie between zero and one")


def _footprint(block: Block, caps: Caps | None = None, axes=frozenset()):
    units = nodes = 0
    tables = set()
    for instruction in block:
        units += 1
        nodes += 1
        children = ()
        match instruction:
            case Write(ports, relation):
                units += len(ports)
                tables.add(relation)
                if caps is not None:
                    if not 1 <= len(ports) <= caps.k or len(ports) != relation.arity:
                        raise ValueError("bad write arity")
                    if len(set(ports)) != len(ports):
                        raise ValueError("repeated write port")
                    _validate_offsets(ports, caps)
            case Step() | Sweep():
                direction = instruction.direction
                if direction not in DIRECTIONS:
                    raise ValueError("unknown motion direction")
                axis = "V" if direction in ("N", "S") else "H"
                if caps is not None and axis in axes:
                    raise ValueError("motion uses a bound sweep axis")
                if isinstance(instruction, Sweep):
                    if not isinstance(instruction.check_frame, bool):
                        raise ValueError("invalid sweep end convention")
                    children = (instruction.body,)
                    child_axes = axes | {axis}
            case Guard(test, yes, no):
                child_axes = axes
                children = yes, no
                match test:
                    case FrameTest(direction):
                        if direction not in DIRECTIONS:
                            raise ValueError("unknown frame direction")
                        offsets = ()
                        units += 1
                    case BlankTest(offset):
                        offsets = (offset,)
                    case CellEqTest(first, second):
                        offsets = first, second
                    case LitEqTest(offset, literal):
                        if not glyph(literal) or (caps is not None and caps.alphabet is not None
                                                  and literal not in caps.alphabet):
                            raise ValueError("expected a nonblank glyph literal")
                        offsets = (offset,)
                        units += 1
                    case _:
                        raise ValueError("unknown guard test")
                units += len(offsets)
                if caps is not None:
                    _validate_offsets(offsets, caps)
            case Exit():
                if caps is not None and not axes:
                    raise ValueError("exit outside a sweep")
            case _:
                raise ValueError("unknown instruction")

        for child in children:
            child_units, child_nodes, child_tables = _footprint(child, caps, child_axes)
            units += child_units
            nodes += child_nodes
            tables.update(child_tables)
    return units, nodes, tables


def _validate_offsets(offsets, caps):
    if not all(caps.contains_offset(offset) for offset in offsets):
        raise ValueError("offset outside window")


def description_units(schedules: Mapping[str, Block] | Iterable[Block],
                      tables: Iterable[Relation] = ()):
    blocks = schedules.values() if isinstance(schedules, Mapping) else schedules
    stored = set(tables)
    units = 0
    for block in blocks:
        local_units, _, mentioned = _footprint(block)
        units += local_units
        stored.update(mentioned)
    return units + sum(table.arity * len(table.rows) for table in stored)


def validate_schedule(schedule: Block, caps: Caps):
    units, nodes, tables = _footprint(schedule, caps)
    if nodes > caps.max_nodes:
        raise ValueError("syntax node cap")
    for table in tables:
        if len(table.rows) > caps.max_table_rows:
            raise ValueError("table row cap")
        if caps.alphabet is not None and any(
                cell not in caps.alphabet for row in table.rows for cell in row):
            raise ValueError("table glyph outside alphabet")
    if units + sum(table.arity * len(table.rows) for table in tables) > caps.max_description:
        raise ValueError("description cap")
