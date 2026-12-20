"""Represented contracts and the bounded production language of M1."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Callable, Literal as LiteralKind, TypeAlias

Predicate: TypeAlias = Callable[[object], bool]
Relation: TypeAlias = Callable[[object, object], bool]


class SpecificationError(ValueError):
    """The presentation or a concrete execution violates M1."""


def unrestricted(value: object) -> bool:
    return True


def unchanged(before: object, after: object) -> bool:
    return before == after


@dataclass(frozen=True, eq=False)
class Sort:
    name: str
    contains: Predicate


@dataclass(frozen=True, eq=False)
class Format:
    name: str
    valid: Predicate
    decode: Callable[[object], object] = lambda value: value
    normal: Predicate = unrestricted
    sort: Sort | None = None
    fields: tuple[Format, ...] | None = None

    def represent(self, syntax: object) -> Value:
        return Value(self, syntax)


@dataclass(frozen=True)
class Value:
    format: Format
    syntax: object

    def decode(self) -> object:
        if not self.format.valid(self.syntax):
            raise SpecificationError(f"Invalid {self.format.name} syntax: {self.syntax!r}")
        value = self.format.decode(self.syntax)
        if self.format.sort is not None and not self.format.sort.contains(value):
            raise SpecificationError(f"Decoder for {self.format.name} returned an out-of-sort value")
        return value


def product(*formats: Format) -> Format:
    """A product of represented fields with componentwise decoding."""
    def valid(value: object) -> bool:
        return (
            isinstance(value, tuple) and len(value) == len(formats)
            and all(fmt.valid(field) for fmt, field in zip(formats, value))
        )

    return Format(
        " × ".join(fmt.name for fmt in formats),
        valid,
        lambda values: tuple(fmt.represent(field).decode() for fmt, field in zip(formats, values)),
        lambda values: all(fmt.normal(field) for fmt, field in zip(formats, values)),
        fields=formats,
    )


@dataclass(frozen=True)
class AnswerChecks:
    syntax: bool
    normal: bool
    semantics: bool

    @property
    def passed(self) -> bool:
        return self.syntax and self.normal and self.semantics


def check_answer(
    source: Value, answer: Value, output: Format, relation: Relation, form: Predicate | None,
) -> AnswerChecks:
    syntax = answer.format is output and output.valid(answer.syntax)
    if not syntax:
        return AnswerChecks(False, False, False)
    return AnswerChecks(
        True, (form or output.normal)(answer.syntax), relation(source.decode(), answer.decode()),
    )


@dataclass(frozen=True, eq=False)
class Contract:
    """An operation declaration. Identity follows the declaration across renames."""

    name: str
    input: Format
    output: Format
    relation: Relation
    domain: Predicate = unrestricted
    form: Predicate | None = None
    rank: int | None = None
    workspace_effect: Callable[[object, object, tuple], bool] | None = None
    stream_effect: Callable[[object, object, tuple], bool] | None = None

    def accepts(self, value: Value) -> bool:
        return (
            value.format is self.input and self.input.valid(value.syntax)
            and self.domain(value.syntax)
        )

    def check(self, source: Value, answer: Value) -> AnswerChecks:
        return check_answer(source, answer, self.output, self.relation, self.form)


class Tool(Enum):
    MENTAL = "mental"
    PAPER = "paper"


@dataclass(frozen=True, eq=False)
class Request:
    name: str
    operation: Contract
    profile: tuple[Value, ...]
    tool: Tool = Tool.MENTAL
    limit: int = 1
    masses: tuple[Fraction, ...] | None = None
    form: Predicate | None = None
    relation: Relation | None = None
    output_format: Format | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.tool, Tool) or type(self.limit) is not int or self.limit < 1:
            raise SpecificationError(f"Invalid tool or attempt bound for {self.name}")
        if not self.profile:
            raise SpecificationError(f"Empty profile for {self.name}")
        masses = self.masses
        if masses is None:
            masses = (Fraction(1, len(self.profile)),) * len(self.profile)
        if (len(masses) != len(self.profile)
                or any(type(m) not in (int, Fraction) or m <= 0 for m in masses)
                or sum(masses) != 1):
            raise SpecificationError(f"Invalid profile masses for {self.name}")
        object.__setattr__(self, "masses", tuple(map(Fraction, masses)))
        if self.output is not self.operation.output and self.relation is None:
            raise SpecificationError("A different terminal format requires a target relation")

    @property
    def input(self) -> Format:
        return self.operation.input

    @property
    def output(self) -> Format:
        return self.output_format or self.operation.output

    def check(self, source: Value, answer: Value) -> AnswerChecks:
        form = self.form
        return check_answer(
            source, answer, self.output, self.relation or self.operation.relation,
            None if form is None else lambda y: self.output.normal(y) and form(y),
        )


@dataclass(frozen=True)
class Symbol:
    """An interpreted operation or Boolean-valued relation on the theory's sorts."""

    name: str
    inputs: tuple[Sort, ...]
    output: Sort
    interpret: Callable[..., object]
    domain: Predicate = unrestricted


@dataclass(frozen=True)
class Law:
    """A typed equation or rewrite, with its check on the declared value sorts."""

    name: str
    variables: tuple[Sort, ...]
    equation: Callable[..., bool]
    condition: Predicate = unrestricted

    def holds(self, *values: object) -> bool:
        if len(values) != len(self.variables) or not all(
            sort.contains(value) for sort, value in zip(self.variables, values)
        ):
            raise SpecificationError(f"Ill-sorted values for law {self.name}")
        return not self.condition(values) or self.equation(*values)


@dataclass(frozen=True)
class Theory:
    sorts: tuple[Sort, ...] = ()
    operations: tuple[Symbol, ...] = ()
    laws: tuple[Law, ...] = ()


@dataclass(frozen=True, eq=False)
class Guard:
    """Independent applicability check on represented input syntax."""

    name: str
    applies: Predicate


@dataclass(frozen=True, eq=False)
class Primitive:
    """Declared syntax access or a single measured elementary action.

    Interpretations take syntax, never the semantic checker or the evaluator.
    Wiring is reserved for the free structural operations of the presentation.
    """

    contract: Contract
    kind: LiteralKind["wire", "F", "P", "T"]
    interpret: Callable[[object], object]

    def __post_init__(self) -> None:
        if self.kind not in {"wire", "F", "P", "T"}:
            raise SpecificationError(f"Invalid primitive kind {self.kind!r}")


class Expr:
    """An expression evaluated by value in program order."""


@dataclass(frozen=True)
class Ref(Expr):
    name: str


@dataclass(frozen=True)
class Literal(Expr):
    value: object


@dataclass(frozen=True)
class Pack(Expr):
    fields: tuple[Expr, ...]


@dataclass(frozen=True)
class Get(Expr):
    source: Expr
    index: int


@dataclass(frozen=True)
class Apply(Expr):
    primitive: Primitive
    argument: Expr


@dataclass(frozen=True)
class Call(Expr):
    operation: Contract
    argument: Expr
    cap: int = 1
    stream: bool = False


class Statement:
    """One instruction in an ordered block."""


Block: TypeAlias = tuple[Statement, ...]


@dataclass(frozen=True)
class Bind(Statement):
    name: str
    value: Expr


@dataclass(frozen=True)
class Set(Statement):
    name: str
    value: Expr


@dataclass(frozen=True)
class Return(Statement):
    value: Expr


@dataclass(frozen=True)
class Miss(Statement):
    pass


@dataclass(frozen=True)
class If(Statement):
    test: Apply
    then: Block
    otherwise: Block = ()


@dataclass(frozen=True)
class For(Statement):
    item: str
    traversal: Expr
    cap: Expr
    body: Block
    measured: bool = True


@dataclass(frozen=True)
class While(Statement):
    test: Apply
    cap: Expr
    body: Block


@dataclass(frozen=True, eq=False)
class Storage:
    """A typed slot family. Workspace slots are shared across frames."""

    name: str
    format: Format
    private: bool = False
    workspace: bool = False
    buffered: bool = False

    def __post_init__(self) -> None:
        if self.private and self.workspace:
            raise SpecificationError("Workspace slots cannot be private")


@dataclass(frozen=True)
class Address:
    storage: Storage
    index: Expr = Literal(None)


@dataclass(frozen=True)
class Acquire(Statement):
    address: Address
    value: Expr


@dataclass(frozen=True)
class Release(Statement):
    address: Address


@dataclass(frozen=True)
class Update(Statement):
    """Replace an internal item without an intervening gap in its lifetime."""

    address: Address
    value: Expr


@dataclass(frozen=True)
class Access(Expr):
    address: Address
    mode: LiteralKind["peek", "load", "take"] = "peek"


@dataclass(frozen=True)
class Present(Expr):
    address: Address


@dataclass(frozen=True)
class PaperWrite(Statement):
    address: Address


@dataclass(frozen=True)
class PaperRead(Statement):
    address: Address


@dataclass(frozen=True)
class Match(Statement):
    guard: Guard
    argument: Expr
    then: Block
    otherwise: Block = ()


@dataclass(frozen=True)
class Choose(Expr):
    traversal: Expr


@dataclass(frozen=True)
class Prompt(Expr):
    pass


@dataclass(frozen=True)
class ToolIs(Expr):
    tool: Tool


@dataclass(frozen=True)
class History(Expr):
    """Completed attempt records in execution order."""


@dataclass(frozen=True)
class Emit(Statement):
    value: Expr


@dataclass(frozen=True)
class Finish(Statement):
    formatter: Primitive


@dataclass(frozen=True)
class Advance(Statement):
    value: Expr
    goal: Contract


@dataclass(frozen=True, eq=False)
class Cue:
    name: str


@dataclass(frozen=True)
class Production:
    name: str
    body: Block
    guard: Guard | None = None
    parameter: str = "input"
    cue: Cue | None = None


@dataclass(frozen=True)
class Operation:
    """An interface grammar with optional per-tree limits inherited from amalgamation."""

    contract: Contract
    productions: tuple[Production, ...]
    production_bounds: tuple[int | None, ...] | None = None


@dataclass(frozen=True)
class Presentation:
    """The grammar lists the allowed complete trees for each interface."""

    operations: tuple[Operation, ...]
    node_bound: int | None = None


@dataclass(frozen=True)
class Specification:
    theory: Theory
    presentation: Presentation
    requests: tuple[Request, ...]
