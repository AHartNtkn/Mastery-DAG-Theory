"""Replay an I5 strategy with exact event costs."""

from dataclasses import dataclass
from fractions import Fraction

from .board import (
    CORNERS, DIRECTIONS, BlankTest, Block, Board, Caps, CellEqTest, Exit,
    FrameTest, Guard, LitEqTest, Offset, Relation, Step, Sweep, Write, validate_schedule,
)

_SMALL = Fraction(1, 8)
_ONE = Fraction(1)


@dataclass(frozen=True)
class Event:
    kind: str
    ticks: int
    cold: Fraction
    data: tuple = ()
    support: int = 0


@dataclass(frozen=True)
class Position:
    shape: tuple
    pattern: tuple
    action: tuple[Relation, int, tuple[str, ...]] | None
    events: tuple[Event, ...]

    @property
    def cold(self):
        return sum((event.cold for event in self.events), Fraction(0))


@dataclass(frozen=True)
class RunTrace:
    board: Board
    start: Offset
    events: tuple[Event, ...]
    positions: tuple[Position, ...]
    error: str | None

    @property
    def ticks(self):
        return sum(event.ticks for event in self.events)

    @property
    def cold(self):
        return sum((event.cold for event in self.events), Fraction(0))


class _Failure(Exception):
    pass


class UnresolvedWrite(RuntimeError):
    """Pause synthesis at a query whose relation has yet to be fitted."""

    trace: RunTrace


def run(schedule: Block, board: Board, start_corner: str, caps: Caps):
    validate_schedule(schedule, caps)
    return _execute(schedule, board, start_corner, caps)


def _execute(schedule: Block, board: Board, start_corner: str, caps: Caps, lookup=None, *,
             _check_budget=None):
    if start_corner not in CORNERS:
        raise ValueError("unknown starting corner")
    height, width = board.shape
    bottom, right = CORNERS[start_corner]
    start = focus = (height - 1 if bottom else 0, width - 1 if right else 0)
    area = height * width
    writes: dict[int, dict[int, str]] = {}
    occupied = 0
    limit_ink = caps.max_ink < area
    events = []
    positions = []
    ticks = 0

    def trace(error=None):
        result = board._with_deposits(writes, _check_budget)
        return RunTrace(result, start, tuple(events), tuple(positions), error)

    def emit(kind, elapsed, cost, data=(), support=0):
        nonlocal ticks
        events.append(Event(kind, elapsed, cost, data, support))
        if _check_budget is not None and len(events) % 128 == 0:
            _check_budget()
        ticks += elapsed
        if ticks > caps.max_ticks:
            raise _Failure("tick cap")

    def relative(offset):
        return focus[0] + offset[0], focus[1] + offset[1]

    def sample(offset):
        site = relative(offset)
        if not board.contains(site):
            emit("sample", 1, _SMALL, (site,))
            raise _Failure("sample outside board")
        row, col = site
        deposits = writes.get(row)
        value = board.rows[row][col] if deposits is None else deposits.get(col, board.rows[row][col])
        emit("sample", 1, _SMALL, (site, value))
        return value

    def record(begin, shape, observed=(), action=None):
        positions.append(Position(shape, (shape, observed), action, tuple(events[begin:])))

    def frame(direction):
        exists = board.contains(relative(DIRECTIONS[direction]))
        emit("frame", 1, _SMALL, (direction, exists))
        return exists

    def step(direction):
        nonlocal focus
        begin = len(events)
        destination = relative(DIRECTIONS[direction])
        emit("step", 1, _SMALL, (direction, focus, destination))
        if not board.contains(destination):
            raise _Failure("step outside board")
        focus = destination
        record(begin, ("step", direction))

    def write(instruction):
        nonlocal occupied
        begin = len(events)
        observed = tuple(map(sample, instruction.ports))
        if observed.count(None) != 1:
            raise _Failure("write needs exactly one blank")
        hole = observed.index(None)
        target = relative(instruction.ports[hole])
        relation = instruction.relation if lookup is None else lookup(instruction, observed, target)
        count = 0
        row = None
        for match in relation._matching_rows(observed, _check_budget):
            count += 1
            row = match if count == 1 else None
        emit("retrieval", 1 + len(relation.rows), _ONE + count, (relation, hole, row), count)
        if count != 1:
            raise _Failure("retrieval needs exactly one support")
        emit("deposit", 1, _ONE, (target, row[hole]))
        if limit_ink and occupied == caps.max_ink:
            raise _Failure("ink cap")
        r, c = target
        writes.setdefault(r, {})[c] = row[hole]
        occupied += 1
        record(begin, ("write", relation, instruction.ports, hole), observed, (relation, hole, row))

    def guard(test):
        begin = len(events)
        observed = ()
        match test:
            case FrameTest(direction):
                result = frame(direction)
            case BlankTest(offset):
                observed = (sample(offset),)
                result = observed[0] is None
            case CellEqTest(first, second):
                observed = sample(first), sample(second)
                result = observed[0] == observed[1]
            case LitEqTest(offset, literal):
                observed = (sample(offset),)
                result = observed[0] == literal
        emit("decision", 1, _ONE, (test, result))
        record(begin, ("guard", test, result), observed)
        return result

    def block(instructions):
        for instruction in instructions:
            match instruction:
                case Write():
                    write(instruction)
                case Step(direction):
                    step(direction)
                case Guard(test, yes, no):
                    if block(yes if guard(test) else no):
                        return True
                case Sweep(direction, check_frame, body):
                    while not block(body):
                        if check_frame:
                            begin = len(events)
                            exists = frame(direction)
                            record(begin, ("frame", direction, exists))
                            if not exists:
                                break
                        step(direction)
                case Exit():
                    begin = len(events)
                    emit("exit", 0, Fraction(0))
                    record(begin, ("exit",))
                    return True
        return False

    try:
        emit("entry", 1, _ONE, (start,))
        if area > caps.max_area:
            raise _Failure("area cap")
        if limit_ink or caps.alphabet is not None:
            occupied, valid = board._ink_and_alphabet(caps.alphabet, _check_budget)
            if occupied > caps.max_ink:
                raise _Failure("ink cap")
            if not valid:
                raise _Failure("board glyph outside alphabet")
        block(schedule)
    except _Failure as failure:
        return trace(str(failure))
    except UnresolvedWrite as pause:
        pause.trace = trace()
        raise
    return trace()
