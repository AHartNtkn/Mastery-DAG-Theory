"""Call-by-value execution and mastery-independent invocation traces."""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import Iterator, Literal as LiteralKind, Mapping

from .candidates import Candidate, CandidateSpace, Identity, enumerate_candidates
from .spec import (
    Acquire, Apply, Bind, Block, Call, Expr, For, Format, Get, If, Literal, Miss, Pack, Ref,
    Release, Request, Return, Set, Specification, SpecificationError, Value, While,
)


@dataclass(frozen=True)
class Event:
    kind: LiteralKind["F", "P", "T", "I", "Call"]
    operands: object
    result: object
    child: Frame | None = None
    declaration: object = None


@dataclass(frozen=True)
class Frame:
    id: int
    candidate: Candidate
    argument: Value
    answer: Value | None
    events: tuple[Event, ...]
    entry: int
    exit: int

    @property
    def succeeded(self) -> bool:
        return self.answer is not None

    def walk(self) -> Iterator[Frame]:
        yield self
        for event in self.events:
            if event.child is not None:
                yield from event.child.walk()


@dataclass(frozen=True)
class Instant:
    kind: LiteralKind["initial", "entry", "event", "before holding change", "holding change", "return"]
    holdings: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Trace:
    root: Frame
    instants: tuple[Instant, ...]
    eligible: frozenset[Identity] | None = None

    def invocations(self) -> Iterator[Trace]:
        """Rebase each invocation to its own root, omitting suspended ancestors."""
        for frame in self.root.walk():
            if frame is self.root:
                yield self
                continue
            instants = self.instants[
                frame.entry - self.root.entry : frame.exit - self.root.entry + 1
            ]
            yield Trace(frame, tuple(
                Instant(instant.kind, tuple(
                    (index, units) for index, units in instant.holdings if index >= frame.id
                ))
                for instant in instants
            ), self.eligible)


@dataclass(frozen=True)
class Observations:
    space: CandidateSpace
    target_runs: Mapping[Request, tuple[Trace, ...]]
    invocations: Mapping[Candidate, tuple[Trace, ...]]
    profiles: Mapping[Candidate, tuple[Trace, ...]]

    @property
    def candidates(self) -> tuple[Candidate, ...]:
        """The observed mastery variables H, with one successful trace per input."""
        return tuple(self.profiles)


@dataclass
class _Active:
    id: int
    candidate: Candidate
    events: list[Event] = field(default_factory=list)
    holdings: int = 0


class _Return(Exception):
    def __init__(self, answer: Value | None):
        self.answer = answer


class _Run:
    def __init__(self) -> None:
        self.stack: list[_Active] = []
        self.instants: list[Instant] = []
        self.next_id = 0

    def snapshot(self, kind: LiteralKind[
        "initial", "entry", "event", "before holding change", "holding change", "return",
    ]) -> None:
        self.instants.append(Instant(kind, tuple((f.id, f.holdings) for f in self.stack)))

    def event(self, event: Event) -> None:
        self.stack[-1].events.append(event)
        self.snapshot("event")

    def invoke(self, candidate: Candidate, argument: Value) -> Frame:
        contract = candidate.operation
        if not contract.accepts(argument):
            raise SpecificationError(f"{contract.name} input outside its contract: {argument!r}")
        argument.decode()
        active = _Active(self.next_id, candidate)
        self.next_id += 1
        self.stack.append(active)
        entry = len(self.instants)
        self.snapshot("initial" if entry == 0 else "entry")
        production = candidate.production
        try:
            self.block(production.body, [{production.parameter: argument}])
        except _Return as done:
            answer = done.answer
        else:
            raise SpecificationError(f"{production.name} ended without a return or miss")
        guard = production.guard
        applies = guard is None or guard.applies(argument.syntax)
        if (answer is not None) != applies:
            raise SpecificationError(f"{production.name} answer/miss disagrees with its guard")
        if answer is not None:
            checks = contract.check(argument, answer)
            if not checks.passed:
                raise SpecificationError(f"{contract.name} rejected {answer.syntax!r}: {checks}")
        if active.holdings:
            raise SpecificationError(f"{production.name} returned with pending holdings")
        self.stack.pop()
        exit = len(self.instants)
        self.snapshot("return")
        return Frame(active.id, candidate, argument, answer, tuple(active.events), entry, exit)

    def expression(self, expr: Expr, scopes: list[dict[str, object]]) -> object:
        match expr:
            case Ref(name):
                return self.binding(name, scopes)[name]
            case Literal(value):
                return value
            case Pack(fields):
                return tuple(self.expression(item, scopes) for item in fields)
            case Get(source, index):
                represented = self.expression(source, scopes)
                item = self.syntax(represented)[index]
                if isinstance(represented, Value) and represented.format.fields is not None:
                    return represented.format.fields[index].represent(item)
                return item
            case Apply(primitive, expr_argument):
                contract = primitive.contract
                value = self.expression(expr_argument, scopes)
                argument = self.represent(contract.input, value)
                if not contract.accepts(argument):
                    raise SpecificationError(f"{contract.name} undefined on {argument.syntax!r}")
                result = primitive.interpret(deepcopy(argument.syntax))
                answer = self.represent(contract.output, result)
                checks = contract.check(argument, answer)
                if not checks.passed:
                    raise SpecificationError(f"{contract.name} rejected {answer.syntax!r}: {checks}")
                if primitive.kind == "T" and type(answer.syntax) is not bool:
                    raise SpecificationError(f"{contract.name} test did not return a Boolean")
                if primitive.kind != "wire":
                    self.event(Event(primitive.kind, argument.syntax, answer.syntax,
                                     declaration=primitive))
                return answer
            case Call(operation, expr_argument, on_miss):
                value = self.expression(expr_argument, scopes)
                represented = self.represent(operation.input, value)
                argument = Value(represented.format, deepcopy(represented.syntax))
                caller = self.stack[-1]
                child_candidate = caller.candidate.callees[operation]
                if child_candidate.rank >= caller.candidate.rank:
                    raise SpecificationError("Call does not descend in rank")
                self.snapshot("event")
                child = self.invoke(child_candidate, argument)
                caller.events.append(Event("Call", argument, child.answer, child, operation))
                if child.answer is not None:
                    return child.answer
                if on_miss is None:
                    raise SpecificationError(f"Unhandled miss from {operation.name}")
                return self.expression(on_miss, scopes)
            case _:
                raise SpecificationError(f"Unknown expression {expr!r}")

    @staticmethod
    def syntax(value: object) -> object:
        return value.syntax if isinstance(value, Value) else value

    @classmethod
    def represent(cls, fmt: Format, value: object) -> Value:
        if isinstance(value, Value):
            return value
        if isinstance(value, tuple):
            if fmt.fields is not None and len(fmt.fields) == len(value):
                fields = tuple(cls.represent(field, item) for field, item in zip(fmt.fields, value))
                if any(represented.format is not field
                       for field, represented in zip(fmt.fields, fields)):
                    raise SpecificationError(f"Mismatched field format in {fmt.name}")
                return fmt.represent(tuple(field.syntax for field in fields))
            return fmt.represent(tuple(cls.syntax(item) for item in value))
        return fmt.represent(value)

    @staticmethod
    def binding(name: str, scopes: list[dict[str, object]]) -> dict[str, object]:
        for scope in reversed(scopes):
            if name in scope:
                return scope
        raise SpecificationError(f"Unbound variable {name!r}")

    def natural(self, expr: Expr, scopes: list[dict[str, object]]) -> int:
        value = self.syntax(self.expression(expr, scopes))
        if type(value) is not int or value < 0:
            raise SpecificationError(f"Expected a nonnegative count, got {value!r}")
        return value

    def block(self, body: Block, scopes: list[dict[str, object]]) -> None:
        for statement in body:
            match statement:
                case Bind(name, expr):
                    scopes[-1][name] = self.expression(expr, scopes)
                case Set(name, expr):
                    self.binding(name, scopes)[name] = self.expression(expr, scopes)
                case Return(expr):
                    fmt = self.stack[-1].candidate.operation.output
                    raise _Return(self.represent(fmt, self.expression(expr, scopes)))
                case Miss():
                    raise _Return(None)
                case If(test, then, otherwise):
                    branch = then if self.syntax(self.expression(test, scopes)) else otherwise
                    self.block(branch, [*scopes, {}])
                case For(item, traversal, cap, inner, enter):
                    limit = self.natural(cap, scopes)
                    values = self.syntax(self.expression(traversal, scopes))
                    for index, value in enumerate(values):
                        if index >= limit:
                            raise SpecificationError("For exceeded its entry cap")
                        iteration = [*scopes, {item: value}]
                        self.block(enter, iteration)
                        self.event(Event("I", index, value))
                        self.block(inner, iteration)
                case While(test, cap, inner):
                    limit = self.natural(cap, scopes)
                    index = 0
                    while self.syntax(self.expression(test, scopes)):
                        if index >= limit:
                            raise SpecificationError("While exceeded its entry cap")
                        self.event(Event("I", index, index))
                        self.block(inner, [*scopes, {}])
                        index += 1
                case Acquire(units) | Release(units):
                    amount = self.natural(units, scopes)
                    if amount:
                        active = self.stack[-1]
                        self.snapshot("before holding change")
                        active.holdings += amount if isinstance(statement, Acquire) else -amount
                        if active.holdings < 0:
                            raise SpecificationError("Released more holdings than were acquired")
                        self.snapshot("holding change")
                case _:
                    raise SpecificationError(f"Unknown statement {statement!r}")


def execute(candidate: Candidate, argument: Value) -> Trace:
    """Run one candidate, including contract checks on every invocation."""
    run = _Run()
    try:
        root = run.invoke(candidate, Value(argument.format, deepcopy(argument.syntax)))
    except SpecificationError:
        raise
    except Exception as exc:
        raise SpecificationError(f"Undefined execution of {candidate.production.name}: {exc}") from exc
    return Trace(root, tuple(run.instants))


def observe(specification: Specification, space: CandidateSpace | None = None) -> Observations:
    """Execute all specified root runs, collecting all observed callable profiles."""
    if space is None:
        space = enumerate_candidates(specification)
    target_runs = {}
    invocations: dict[Candidate, list[Trace]] = {}
    profiles: dict[Candidate, list[Trace]] = {}
    for request in specification.requests:
        if not request.profile:
            raise SpecificationError(f"Empty profile for {request.name}")
        seen: list[Value] = []
        for value in request.profile:
            if not request.operation.accepts(value) or not request.restrict(value.syntax):
                raise SpecificationError(f"Invalid profile input for {request.name}: {value!r}")
            if value in seen:
                raise SpecificationError(f"Duplicate profile input for {request.name}: {value!r}")
            seen.append(value)
        runs = []
        for root in space.roots[request]:
            for value in request.profile:
                trace = execute(root, value)
                answer = trace.root.answer
                if answer is not None:
                    checks = request.check(value, answer)
                    if not checks.passed:
                        raise SpecificationError(f"{request.name} rejected {answer.syntax!r}: {checks}")
                runs.append(trace)
                for invocation in trace.invocations():
                    candidate = invocation.root.candidate
                    invocations.setdefault(candidate, []).append(invocation)
                    if invocation.root.succeeded:
                        profile = profiles.setdefault(candidate, [])
                        if not any(old.root.argument == invocation.root.argument for old in profile):
                            profile.append(invocation)
        target_runs[request] = tuple(runs)
    eligible = frozenset(candidate.identity for candidate in profiles)

    def mark(runs: list[Trace] | tuple[Trace, ...]) -> tuple[Trace, ...]:
        return tuple(replace(run, eligible=eligible) for run in runs)

    return Observations(
        space, MappingProxyType({request: mark(runs) for request, runs in target_runs.items()}),
        MappingProxyType({candidate: mark(runs) for candidate, runs in invocations.items()}),
        MappingProxyType({candidate: mark(runs) for candidate, runs in profiles.items()}),
    )
