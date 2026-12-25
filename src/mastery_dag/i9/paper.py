"""Public paper inputs, syntax, and static well-formedness."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, fields
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product

BLANK = None
ZERO, EAST, WEST, SOUTH = (0, 0), (1, 0), (-1, 0), (0, 1)


class Invalid(ValueError):
    """An ill-formed input, failed execution, or inadmissible teaching order."""


class BudgetExceeded(Exception):
    """Cooperative search budget exhausted."""


def require(condition, message=""):
    if not condition:
        raise Invalid(message)


def idle():
    pass


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def square(radius):
    return tuple(product(range(-radius, radius + 1), repeat=2))


DIRECTIONS = square(1)


@dataclass(frozen=True)
class Prices:
    b: Fraction = 1
    t: Fraction = 1
    p: Fraction = 1
    s: Fraction = 1
    e: Fraction = 1
    alpha: Fraction = 1
    gamma: Fraction = 1
    H: Fraction = 500
    c: Fraction = 500
    rho: Fraction = Fraction(1, 8)

    def __post_init__(self):
        for field in fields(self):
            raw = getattr(self, field.name)
            require(not isinstance(raw, bool), f"invalid rational price {field.name}")
            try:
                value = Fraction(raw)
            except (ValueError, TypeError, OverflowError, ZeroDivisionError) as error:
                raise Invalid(f"invalid rational price {field.name}") from error
            object.__setattr__(self, field.name, value)
            if field.name == "rho":
                require(0 < value < 1, "rho must be strictly between zero and one")
            elif field.name in ("H", "c"):
                require(value >= 0, f"{field.name} must be nonnegative")
            else:
                require(value > 0, f"{field.name} must be positive")


def is_coordinate(coordinate):
    return (isinstance(coordinate, tuple) and len(coordinate) == 2
            and all(type(component) is int for component in coordinate))


@dataclass(frozen=True)
class Question:
    """Public frame including blank fields, with exact cells and/or a final predicate.

    The predicate receives the original question and the sparse final paper on the
    exact answer cells, or on the full public frame when no exact cells are given.
    """

    ink: dict
    width: int
    height: int
    answer: dict | None = None
    predicate: Callable[[Question, dict], bool] | None = None

    def __post_init__(self):
        self._validate()

    def _validate(self):
        require(type(self.width) is int and type(self.height) is int
                and self.width > 0 and self.height > 0, "invalid frame dimensions")
        require(isinstance(self.ink, Mapping) and
                (self.answer is None or isinstance(self.answer, Mapping)), "invalid paper cells")
        require(self.answer is not None or callable(self.predicate), "missing answer criterion")
        require(self.predicate is None or callable(self.predicate), "predicate must be callable")
        require(all(self.inside(cell) and glyph is not BLANK for cell, glyph in self.ink.items()),
                "printed ink must be nonblank and inside the frame")
        if self.answer is not None:
            require(all(map(self.inside, self.answer)), "answer cells must be inside the frame")

    def inside(self, coordinate):
        return (is_coordinate(coordinate) and 0 <= coordinate[0] < self.width
                and 0 <= coordinate[1] < self.height)

    def __iter__(self):
        return iter((self.ink, self.width, self.height, self.answer))

    def __getitem__(self, index):
        return (self.ink, self.width, self.height, self.answer)[index]


@dataclass(frozen=True)
class Problem:
    requests: dict
    glyphs: tuple = tuple(range(20))
    window: tuple = square(2)
    prices: Prices = Prices()
    max_length: int = 1000
    max_ticks: int = 2000
    max_footprint: int = 1000
    max_ink: int = 1000
    max_arity: int = 4
    max_rows: int = 256

    def __post_init__(self):
        try:
            cells = tuple(self.window)
        except TypeError as error:
            raise Invalid("invalid relative window") from error
        require(all(map(is_coordinate, cells)), "invalid relative window")
        object.__setattr__(self, "window", tuple(sorted(set(cells))))
        validate_problem(self)


def validate_problem(problem):
    require(isinstance(problem.glyphs, tuple) and bool(problem.glyphs),
            "glyph vocabulary must be a nonempty ordered tuple")
    try:
        glyphs = set(problem.glyphs)
    except TypeError as error:
        raise Invalid("glyphs must be hashable") from error
    require(BLANK not in glyphs and len(glyphs) == len(problem.glyphs),
            "glyph vocabulary must contain distinct nonblank glyphs")
    require(ZERO in problem.window and all(map(is_coordinate, problem.window)),
            "relative window must contain zero")
    require(isinstance(problem.prices, Prices), "expected Prices")
    for name in ("max_length", "max_ticks", "max_footprint", "max_ink", "max_arity", "max_rows"):
        cap = getattr(problem, name)
        require(type(cap) is int and cap >= 0, f"{name} must be a nonnegative integer")
    require(isinstance(problem.requests, Mapping) and bool(problem.requests),
            "expected at least one public request")
    for root, questions in problem.requests.items():
        require(isinstance(root, str) and root and not root.startswith("@"), "invalid root name")
        require(isinstance(questions, Sequence) and bool(questions),
                "each root must have at least one question")
        for question in questions:
            require(isinstance(question, Question), "expected Question")
            question._validate()
            try:
                require(all(glyph in glyphs for glyph in question.ink.values()), "unknown ink glyph")
                if question.answer is not None:
                    require(all(glyph is BLANK or glyph in glyphs for glyph in question.answer.values()),
                            "unknown answer glyph")
            except TypeError as error:
                raise Invalid("question glyphs must be hashable") from error


def Copy(source, destination):
    return ("C", source, destination)


def Put(glyph, destination):
    return ("P", glyph, destination)


def Infer(table, ports, destination):
    return ("R", table, ports, destination)


def If(guard, yes, no=()):
    return ("I", guard, yes, no)


def At(direction, body):
    return ("A", direction, body)


def Walk(direction, guard, body=(), final=()):
    return ("W", direction, guard, body, final)


def Call(name):
    return ("K", name)


@lru_cache(maxsize=2048)
def _canonical(rows, glyphs):
    require(bool(rows) and bool(rows[0]), "expected a nonempty relation of positive arity")
    require(all(len(row) == len(rows[0]) for row in rows), "ragged relation rows")
    rank = {glyph: index for index, glyph in enumerate((BLANK,) + glyphs)}
    try:
        ranked_rows = [tuple(rank[glyph] for glyph in row) for row in rows]
    except KeyError as error:
        raise Invalid("unknown relation glyph") from error
    best, transports = None, []
    for columns in permutations(range(len(rows[0]))):
        variant = tuple(sorted(tuple(row[index] for index in columns) for row in ranked_rows))
        if best is None or variant < best:
            best, transports = variant, [columns]
        elif variant == best:
            transports.append(columns)
    alphabet = (BLANK,) + glyphs
    table = tuple(tuple(alphabet[index] for index in row) for row in best)
    return table, tuple(transports)


def _relation_rows(rows):
    try:
        return tuple(dict.fromkeys(map(tuple, rows)))
    except TypeError as error:
        raise Invalid("expected iterable relation rows with hashable glyphs") from error


def canonical_table(rows, glyphs, *, poll=idle):
    poll()
    return _canonical(_relation_rows(rows), glyphs)[0]


def canonical_bindings(rows, ports, destination, glyphs, *, poll=idle):
    poll()
    table, transports = _canonical(_relation_rows(rows), glyphs)
    return tuple(dict.fromkeys(
        Infer(table, tuple(ports[index] for index in columns), columns.index(destination))
        for columns in transports
    ))


def guard_cost(guard):
    return len(guard) - 2


def body_length(body):
    length = 0
    pending = list(body)
    while pending:
        statement = pending.pop()
        opcode = statement[0]
        if opcode in ("C", "P"):
            length += 3
        elif opcode == "R":
            length += 1 + len(statement[2])
        elif opcode == "K":
            length += 1
        elif opcode == "A":
            length += 2
            pending.extend(statement[2])
        elif opcode in ("I", "W"):
            length += len(statement) - 3 + guard_cost(statement[-3])
            pending.extend(statement[-2])
            pending.extend(statement[-1])
        else:
            raise Invalid("unknown statement")
    return length


def validate_library(problem, definitions, *, poll=idle):
    """Validate dormant syntax too, interning bodies in call-dependency order."""
    require(problem.requests.keys() <= definitions.keys(), "missing root definition")
    require(all(isinstance(name, str) and name for name in definitions), "invalid definition name")
    window = set(problem.window)
    glyphs = set(problem.glyphs)
    ids, intern, active, tables = {}, {}, set(), set()

    def offset(cell):
        return is_coordinate(cell) and cell in window

    def ink(glyph):
        try:
            return glyph in glyphs
        except TypeError:
            return False

    def check_guard(guard):
        require(isinstance(guard, tuple) and len(guard) >= 3, "invalid guard")
        kind, sign, operand = guard[:3]
        require(kind in ("B", "F", "L", "E") and type(sign) in (int, bool)
                and sign in (0, 1) and offset(operand)
                and len(guard) == (3 if kind in ("B", "F") else 4), "invalid guard")
        if kind == "L":
            require(ink(guard[3]), "unknown guard glyph")
        if kind == "E":
            require(offset(guard[3]) and guard[3] != operand, "invalid equality operands")

    def check_body(body):
        require(isinstance(body, tuple), "expected tuple body")
        structural = []
        for statement in body:
            poll()
            require(isinstance(statement, tuple) and bool(statement), "invalid statement")
            opcode = statement[0]
            require(isinstance(opcode, str) and
                    len(statement) == {"C": 3, "P": 3, "R": 4, "A": 3,
                                       "K": 2, "W": 5, "I": 4}.get(opcode), "invalid statement")
            if opcode == "K":
                callee = statement[1]
                require(isinstance(callee, str) and callee in definitions and callee not in active,
                        "missing callee or cyclic call graph")
                if callee not in ids:
                    yield callee, definitions[callee]
                statement = ("K", ids[callee])
            elif opcode == "C":
                require(all(map(offset, statement[1:])) and statement[1] != statement[2],
                        "invalid copy operands")
            elif opcode == "P":
                require(ink(statement[1]) and offset(statement[2]), "invalid literal write")
            elif opcode == "R":
                _, table, ports, target = statement
                require(isinstance(ports, tuple) and type(target) is int
                        and 0 <= target < len(ports) <= problem.max_arity
                        and all(map(offset, ports)) and len(set(ports)) == len(ports), "invalid ports")
                require(isinstance(table, tuple) and 0 < len(table) <= problem.max_rows
                        and all(isinstance(row, tuple) and len(row) == len(ports)
                                and all(glyph is BLANK or ink(glyph) for glyph in row)
                                for row in table), "invalid relation rows")
                require(canonical_table(table, problem.glyphs, poll=poll) == table,
                        "noncanonical relation")
                tables.add(table)
            else:
                if opcode in ("A", "W"):
                    direction = statement[1]
                    require(offset(direction) and direction in DIRECTIONS
                            and (opcode == "W" or direction != ZERO), "invalid direction")
                if opcode in ("I", "W"):
                    check_guard(statement[-3])
                    first = yield None, statement[-2]
                    second = yield None, statement[-1]
                    statement = statement[:-2] + (first, second)
                else:
                    inner = yield None, statement[2]
                    statement = statement[:2] + (inner,)
            structural.append(statement)
        return tuple(structural)

    # Resume each body after its lexical child or callee has been checked.
    for name in definitions:
        if name in ids:
            continue
        active.add(name)
        stack = [(name, check_body(definitions[name]))]
        result = None
        while stack:
            label, body = stack[-1]
            try:
                child, statements = body.send(result)
            except StopIteration as completed:
                stack.pop()
                result = intern.setdefault(completed.value, len(intern))
                if label is not None:
                    ids[label] = result
                    active.remove(label)
            else:
                if child is not None:
                    active.add(child)
                stack.append((child, check_body(statements)))
                result = None
    facts = {(table, row) for table in tables for row in table}
    length = len(definitions) - len(problem.requests) + sum(map(body_length, definitions.values()))
    length += sum(len(row) for _, row in facts)
    require(length <= problem.max_length, "description cap exceeded")
    return ids, length, facts
