"""I7 syntax, static validation and open-paper execution."""

from collections import Counter
from collections.abc import Mapping
from contextvars import ContextVar
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from time import perf_counter
from typing import NamedTuple

BLANK = "."
EAST, SOUTH, WEST, NORTH = DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
Point = tuple[int, int]
Table = tuple[str, ...]
Block = tuple[tuple, ...]
Program = Mapping[str, Block]


class TaskCase(NamedTuple):
    """Printed rows of the prompt frame and required final cells within it."""

    sheet: tuple[str, ...]
    answer: Mapping[Point, str]


TaskSpec = tuple[TaskCase, ...] | list[TaskCase]
Tasks = Mapping[str, TaskSpec]


@dataclass(frozen=True)
class Prices:
    b: Fraction = Fraction(1)
    t: Fraction = Fraction(1)
    p: Fraction = Fraction(1)
    s: Fraction = Fraction(1)
    e: Fraction = Fraction(1)
    alpha: Fraction = Fraction(1)
    gamma: Fraction = Fraction(8)
    H: Fraction = Fraction(100)
    rho: Fraction = Fraction(1, 8)
    c: Fraction = Fraction(5)


@dataclass(frozen=True)
class SearchSpace:
    G: str = "01"
    window: tuple[Point, ...] = tuple(product(range(5), range(-1, 2)))
    write_arities: tuple[int, ...] = (1, 2, 3, 4)
    max_writes: int = 64
    max_sweeps: int = 32
    max_guards: int = 32
    max_steps: int = 64
    max_calls: int = 32
    max_defs: int = 16
    rows: int = 256
    L: int = 4096
    area: int = 256
    ink: int = 256
    ticks: int = 16384
    prices: Prices = Prices()


class Interrupted(Exception):
    """The cooperative search budget was spent."""


class InvalidProgram(ValueError):
    """A program violates a syntactic constraint."""


class RunFailure(ValueError):
    """Execution exceeded a cap, failed a write or missed an answer."""


class VisitLimit(Exception):
    """A bypass replay attempted to enter one visit beyond its limit."""


@dataclass
class Budget:
    remaining: int | float
    deadline: float


_budget: ContextVar[Budget | None] = ContextVar("i7_budget", default=None)


def poll():
    budget = _budget.get()
    if budget is not None:
        budget.remaining -= 1
        if budget.remaining < 0 or perf_counter() >= budget.deadline:
            raise Interrupted


def metered(items):
    for item in items:
        poll()
        yield item


def _point(value):
    return isinstance(value, tuple) and len(value) == 2 and all(type(i) is int for i in value)


def validate(tasks: Tasks, space: SearchSpace):
    p = space.prices
    positive = p.b, p.t, p.p, p.s, p.e, p.alpha, p.gamma
    if (not all(type(x) in (int, Fraction) for x in (*positive, p.H, p.c, p.rho))
            or min(positive) <= 0 or min(p.H, p.c) < 0 or not 0 < p.rho < 1):
        raise ValueError("invalid prices")
    glyphs = space.G
    if not isinstance(glyphs, str) or not glyphs or BLANK in glyphs or len(set(glyphs)) != len(glyphs):
        raise ValueError("invalid alphabet")
    caps = (space.max_writes, space.max_sweeps, space.max_guards, space.max_steps,
            space.max_calls, space.max_defs, space.rows, space.L, space.area, space.ink, space.ticks)
    if (not all(type(n) is int and n >= 0 for n in caps)
            or not isinstance(space.write_arities, tuple)
            or not all(type(a) is int and a > 0 for a in metered(space.write_arities))
            or not isinstance(space.window, tuple)):
        raise ValueError("invalid machine bounds")
    window = set()
    for offset in metered(space.window):
        if not _point(offset) or offset in window:
            raise ValueError("invalid window offset")
        window.add(offset)
    if (0, 0) not in window:
        raise ValueError("window omits the focus")
    alphabet = set(glyphs + BLANK)
    if not isinstance(tasks, Mapping) or not tasks:
        raise ValueError("missing requests")
    for name, cases in metered(tasks.items()):
        if not isinstance(name, str) or not isinstance(cases, (tuple, list)) or not cases:
            raise ValueError("invalid request or prompt collection")
        for case in metered(cases):
            if not isinstance(case, tuple) or len(case) != 2:
                raise ValueError("expected a TaskCase")
            sheet, answer = case
            if not isinstance(sheet, tuple) or not sheet or not sheet[0]:
                raise ValueError("invalid frame")
            width = len(sheet[0]) if isinstance(sheet[0], str) else 0
            for row in metered(sheet):
                if not isinstance(row, str) or len(row) != width or any(
                        glyph not in alphabet for glyph in metered(row)):
                    raise ValueError("invalid printed row")
            if not isinstance(answer, Mapping):
                raise ValueError("invalid answer map")
            for site, glyph in metered(answer.items()):
                if (not _point(site) or not (0 <= site[0] < len(sheet) and 0 <= site[1] < width)
                        or not isinstance(glyph, str) or glyph not in alphabet):
                    raise ValueError("invalid answer cell")


def add(a: Point, b: Point) -> Point:
    return a[0] + b[0], a[1] + b[1]


def Step(direction: Point) -> tuple:
    return "m", direction


def Sweep(direction: Point, checked: bool = True, body: Block = ()) -> tuple:
    return "s", direction, checked, body


def Exit() -> tuple:
    return ("x",)


def Call(name: str) -> tuple:
    return "c", name


def Guard(test: tuple, yes: Block = (), no: Block = ()) -> tuple:
    return "g", test, yes, no


def FrameTest(direction: Point) -> tuple:
    return "f", direction


def BlankTest(offset: Point) -> tuple:
    return "b", offset


def EqualTest(first: Point, second: Point) -> tuple:
    return "e", first, second


def LiteralTest(offset: Point, glyph: str) -> tuple:
    return "l", offset, glyph


def Write(ports: tuple[Point, ...], destination: int, table: Table) -> tuple:
    """Bind canonical columns in an explicit order, including for symmetric tables."""
    return "w", ports, destination, table


def _column_orders(rows, arity):
    if not rows or not arity or any(
            not isinstance(row, str) or len(row) != arity for row in metered(rows)):
        raise ValueError("expected nonempty rows of uniform table width")
    for order in permutations(range(arity)):
        poll()
        table = tuple(sorted("".join(row[i] for i in order) for row in metered(rows)))
        yield table, order


def canonical_table(rows) -> Table:
    """Canonical identity under simultaneous permutation of all columns."""
    rows = tuple(metered(rows))
    arity = len(rows[0]) if rows and isinstance(rows[0], str) else 0
    return min(table for table, _ in _column_orders(rows, arity))


def bind(ports, rows, destination=None):
    """Canonicalize a write, solving for the last supplied port by default.

    Ties use port order. Use Write to specify a particular symmetric alignment.
    """
    ports = tuple(metered(ports))
    rows = tuple(metered(rows))
    if destination is None:
        destination = len(ports) - 1
    table, binding, column = min(
        (table, tuple(ports[i] for i in order), order.index(destination))
        for table, order in _column_orders(rows, len(ports))
    )
    return Write(binding, column, table)


def description(tasks, code, space, *, symbolic=False):
    """Return written length and the set of distinct canonical tables."""
    def require(condition, reason):
        if not condition:
            raise InvalidProgram(reason)

    require(tasks.keys() <= code.keys(), "missing root")
    length = len(code) - len(tasks)
    require(length <= space.max_defs, "too many auxiliary definitions")
    axes, active, tables, counts = {}, set(), set(), Counter()
    window = set(metered(space.window))
    alphabet = set(space.G + BLANK)

    def definition(name):
        if name not in axes:
            require(name in code and name not in active, "undefined or cyclic call")
            active.add(name)
            axes[name] = block(code[name], False)
            active.remove(name)
        return axes[name]

    def block(body, in_sweep):
        nonlocal length
        require(isinstance(body, tuple), "expected a tuple of instructions")
        motion = set()
        for op in metered(body):
            require(isinstance(op, tuple) and bool(op), "invalid instruction")
            kind = op[0]
            counts[kind] += 1
            length += 1
            if kind == "w":
                require(len(op) == 4, "invalid write")
                _, ports, dest, table = op
                require(isinstance(ports, tuple), "invalid binding")
                arity = len(ports)
                require(arity in space.write_arities
                        and type(dest) is int and 0 <= dest < arity
                        and all(_point(port) for port in metered(ports))
                        and len(set(ports)) == arity and set(ports) <= window, "invalid binding")
                length += arity
                if symbolic:
                    continue
                require(isinstance(table, tuple) and 0 < len(table) <= space.rows, "invalid table")
                require(isinstance(table[0], str) and len(table[0]) == arity, "table arity mismatch")
                if table not in tables:
                    for row in metered(table):
                        require(isinstance(row, str) and len(row) == arity
                                and set(row) <= alphabet, "invalid row")
                    require(len(set(table)) == len(table) and table == canonical_table(table),
                            "duplicate or noncanonical rows")
                    tables.add(table)
                    length += arity * len(table)
            elif kind == "c":
                require(len(op) == 2, "invalid call")
                motion.update(definition(op[1]))
            elif kind == "g":
                require(len(op) == 4 and isinstance(op[1], tuple) and len(op[1]) >= 2,
                        "invalid guard")
                _, test, yes, no = op
                tag, offset, *args = test
                require(_point(offset), "invalid test coordinate")
                require((tag == "f" and offset in DIRECTIONS and not args)
                        or (offset in window and (
                            (tag == "b" and not args)
                            or (tag == "e" and len(args) == 1 and _point(args[0])
                                and args[0] in window)
                            or (tag == "l" and len(args) == 1 and isinstance(args[0], str)
                                and len(args[0]) == 1 and args[0] in space.G))), "invalid test")
                length += len(test) - 1
                motion.update(block(yes, in_sweep) | block(no, in_sweep))
            elif kind in ("s", "m"):
                require(len(op) == (4 if kind == "s" else 2)
                        and _point(op[1]) and op[1] in DIRECTIONS, "invalid motion")
                axis = abs(op[1][0])
                if kind == "s":
                    require(type(op[2]) is bool, "invalid sweep mode")
                    inner = block(op[3], True)
                    require(axis not in inner, "sweep body uses its bound axis")
                    motion.update(inner)
                motion.add(axis)
            else:
                require(op == Exit() and in_sweep, "unknown instruction or unbound exit")
        return motion

    for name in metered(code):
        definition(name)
    limits = (space.max_writes, space.max_sweeps, space.max_guards, space.max_steps, space.max_calls)
    require(all(counts[k] <= n for k, n in zip("wsgmc", limits)), "instruction cap exceeded")
    require(length <= space.L, "description cap exceeded")
    return length, tables


class Sites:
    """Intern expanded paths on demand, including only executed call sites."""

    def __init__(self):
        self.links = [None]
        self.ids = {}

    def child(self, parent, slot):
        key = parent, slot
        if key not in self.ids:
            self.ids[key] = len(self.links)
            self.links.append(key)
        return self.ids[key]

    def relative(self, site, prefix):
        path = []
        while site != prefix:
            poll()
            site, slot = self.links[site]
            path.append(slot)
        result = 0
        for slot in reversed(path):
            result = self.child(result, slot)
        return result


class Event(NamedTuple):
    owner: int
    position: tuple
    eighths: int
    fact: tuple[Table, str] | None


class CallInterval(NamedTuple):
    name: str
    visit: int
    end_visit: int
    first_event: int
    end_event: int
    site: int


@dataclass
class Execution:
    board: dict[Point, str]
    focus: Point
    footprint: tuple[int, int, int, int]
    ticks: int
    area: int
    peak_ink: int
    visits: list[tuple[int | None, int]]
    events: list[Event]
    calls: list[CallInterval]


def run(root, case: TaskCase, code: Program, space: SearchSpace, *, skip=-1, limit=None):
    """Execute a program with validated syntax, optionally bypassing one visit."""
    return _run(root, *case, code, space, skip=skip, limit=limit, lessons=code.keys())


def _run(root, sheet, answer, code, space, *, skip=-1, limit=None, start=None,
         index=None, grow=None, sites=None, lessons=()):
    height, width = len(sheet), len(sheet[0])
    if start is None:
        board = {(i, j): glyph for i, row in enumerate(sheet)
                 for j, glyph in enumerate(metered(row)) if glyph != BLANK}
        focus, box = (0, 0), (0, height - 1, 0, width - 1)
    else:
        board, focus, box = start
    if index is None:
        index = {}
    trace = skip < 0 and grow is None
    if sites is None and trace:
        sites = Sites()
    ticks = count = 0
    area = (box[1] - box[0] + 1) * (box[3] - box[2] + 1)
    visits, events, calls = [], [], []

    def charge(amount, site=None):
        nonlocal ticks, box, area
        ticks += amount
        if site is not None:
            a, b, c, d = box
            i, j = site
            if not (a <= i <= b and c <= j <= d):
                box = a, b, c, d = min(i, a), max(i, b), min(j, c), max(j, d)
                area = (b - a + 1) * (d - c + 1)
        if ticks > space.ticks or area > space.area or len(board) > space.ink:
            raise RunFailure("resource cap exceeded")

    def sample(offset):
        poll()
        site = add(focus, offset)
        charge(1, site)
        return board.get(site, BLANK)

    def outside(direction):
        poll()
        charge(1)
        i, j = add(focus, direction)
        return not (0 <= i < height and 0 <= j < width)

    def visit(parent, site):
        nonlocal count
        poll()
        if count == limit:
            raise VisitLimit
        ordinal = count
        count += 1
        if trace:
            visits.append((parent, site))
        return ordinal

    def move(owner, direction):
        nonlocal focus
        focus = add(focus, direction)
        charge(1, focus)
        if trace:
            events.append(Event(owner, Step(direction), 1, None))

    def walk(seq, parent, path):
        for slot, op in enumerate(seq):
            site = sites.child(path, slot) if trace else 0
            owner = visit(parent, site)
            if owner == skip:
                continue
            kind = op[0]
            if kind == "m":
                move(owner, op[1])
            elif kind == "w":
                _, ports, dest, table = op
                observed = "".join(map(sample, ports))
                if observed[dest] != BLANK:
                    raise RunFailure("occupied destination")
                if grow is not None:
                    table = grow(table, dest, observed)
                key = table, dest
                if key not in index:
                    projection = {}
                    for row in metered(table):
                        source = row[:dest] + row[dest + 1:]
                        projection[source] = None if source in projection else row
                    index[key] = projection
                chosen = index[key].get(observed[:dest] + observed[dest + 1:])
                if chosen is None:
                    raise RunFailure("write requires one matching row")
                charge(1 + len(table))
                if chosen[dest] != BLANK:
                    board[add(focus, ports[dest])] = chosen[dest]
                charge(1)
                if trace:
                    events.append(Event(owner, (op, observed, chosen), 24 + len(ports), (table, chosen)))
            elif kind == "g":
                _, test, yes, no = op
                tag, offset, *args = test
                readings = (outside(offset),) if tag == "f" else (sample(offset),)
                if tag == "e":
                    readings += (sample(args[0]),)
                decision = (readings[0] if tag == "f" else
                            readings[0] == (BLANK if tag == "b" else readings[1] if tag == "e" else args[0]))
                charge(1)
                if trace:
                    events.append(Event(owner, ("g", test, readings, decision), 8 + len(readings), None))
                branch = sites.child(site, int(decision)) if trace else 0
                if walk(yes if decision else no, owner, branch):
                    return True
            elif kind == "s":
                _, direction, checked, body = op
                while not walk(body, owner, site):
                    if checked:
                        stop = outside(direction)
                        if trace:
                            events.append(Event(owner, ("f", direction, stop), 1, None))
                        if stop:
                            break
                    owner = visit(owner, site)
                    if owner == skip:
                        break
                    move(owner, direction)
            elif kind == "c":
                name = op[1]
                replay = trace and name in lessons
                if replay:
                    before = dict(metered(board.items())), focus, box
                    lo, base = len(events), ticks
                walk(code[name], owner, site)
                if replay:
                    result = _run(name, sheet, answer, code, space, start=before, index=index)
                    if ((result.board, result.focus, result.footprint, result.ticks)
                            != (board, focus, box, 1 + ticks - base)
                            or [e.position for e in result.events]
                            != [e.position for e in metered(events[lo:])]):
                        raise RunFailure("lesson replay diverged")
                    calls.append(CallInterval(name, owner, count, lo, len(events), site))
            else:
                if trace:
                    events.append(Event(owner, Exit(), 0, None))
                return True
        return False

    charge(1)
    walk(code[root], None, 0)
    if start is None:
        for site, glyph in metered(answer.items()):
            if board.get(site, BLANK) != glyph:
                raise RunFailure("final answer rejected")
    # A successful write either leaves a blank or fills one, so ink is monotone.
    return Execution(board, focus, box, ticks, area, len(board), visits, events, calls)
