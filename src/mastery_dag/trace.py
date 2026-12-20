"""Bounded execution, complete search, and isolated replay."""

from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Callable, Iterable, Iterator, Literal as Kind, Mapping, TypeAlias, TypeVar

from .candidates import Candidate, CandidateSpace, enumerate_candidates
from .spec import (
    Access, Acquire, Address, Advance, Apply, Bind, Block, Call, Choose, Contract, Emit,
    Expr, Finish, For, Format, Get, History, If, Literal, Match, Miss, Pack, PaperRead, PaperWrite,
    Present, Primitive, Prompt, Ref, Release, Request, Return, Set, Specification,
    SpecificationError, Storage, Tool, ToolIs, Update, Value, While,
)

Cell: TypeAlias = tuple[int | None, Storage, object]
Outcome = Kind["success", "miss", "exhausted"]
AttemptRecord: TypeAlias = tuple[Candidate, Value, Outcome, Value | None]
Option = TypeVar("Option")


@dataclass(frozen=True)
class Event:
    kind: str
    operands: object
    result: object = None
    declaration: object = None
    child: Frame | None = None


@dataclass(frozen=True)
class Item:
    value: Value
    paper: bool = False
    inherited: bool = False


@dataclass(frozen=True)
class Context:
    argument: Value
    tool: Tool
    prompt: Value
    workspace: tuple[tuple[Cell, Item], ...] = ()
    history: tuple[AttemptRecord, ...] = ()

    def __hash__(self) -> int:
        # Formats may use unhashable represented syntax, including in workspace cells.
        return hash((self.argument.format, self.tool, self.prompt.format))


@dataclass(frozen=True)
class Frame:
    id: int
    candidate: Candidate
    context: Context
    outcome: Outcome
    answer: Value | None
    next_goal: Contract | None
    events: tuple[Event, ...]
    entry: int
    exit: int

    @property
    def argument(self) -> Value:
        return self.context.argument

    @property
    def succeeded(self) -> bool:
        return self.outcome == "success"

    @property
    def attempts(self) -> tuple[Frame, ...]:
        return tuple(event.child for event in self.events if event.child is not None)

    def walk(self) -> Iterator[Frame]:
        yield self
        for child in self.attempts:
            yield from child.walk()


@dataclass(frozen=True)
class Instant:
    kind: str
    active: tuple[int, ...]
    internal: tuple[tuple[Cell, Value], ...]
    paper: tuple[tuple[Cell, Value], ...]
    shared: int
    private: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Trace:
    argument: Value
    tool: Tool
    attempts: tuple[Frame, ...]
    instants: tuple[Instant, ...]
    answer: Value | None

    def frames(self) -> Iterator[Frame]:
        for frame in self.attempts:
            yield from frame.walk()

    def attempt_lists(self) -> Iterator[tuple[Frame, ...]]:
        yield self.attempts
        for frame in self.frames():
            yield frame.attempts

    def transitions(self) -> Iterator[tuple[Frame, Frame]]:
        """Adjacent attempts in the same list; differing labels are switches."""
        for attempts in self.attempt_lists():
            yield from zip(attempts, attempts[1:])


@dataclass(frozen=True)
class Observations:
    space: CandidateSpace
    target_runs: Mapping[Request, tuple[tuple[Trace, ...], ...]]
    replays: Mapping[Candidate, Mapping[Context, tuple[Trace, ...]]]

    @property
    def candidates(self) -> tuple[Candidate, ...]:
        return self.space.candidates

    def contexts(self, candidate: Candidate) -> tuple[Context, ...]:
        return tuple(self.replays[candidate])


@dataclass
class _Active:
    id: int
    candidate: Candidate
    stream: list[object]
    stream_start: int
    events: list[Event] = field(default_factory=list)


class _Stop(Exception):
    def __init__(self, outcome: Outcome, answer: Value | None = None, goal: Contract | None = None):
        self.outcome = outcome
        self.answer = answer
        self.goal = goal


class _Branch(Exception):
    def __init__(self, count: int):
        self.count = count


class _Run:
    def __init__(self, space: CandidateSpace, context: Context, decisions: tuple[int, ...]):
        self.space = space
        self.tool = context.tool
        self.prompt = context.prompt
        self.history = list(context.history)
        self.decisions = iter(decisions)
        self.stack: list[_Active] = []
        self.items = {
            cell: Item(item.value, item.paper, inherited=True)
            for cell, item in context.workspace
        }
        self.instants: list[Instant] = []
        self.next_id = 0
        self.snapshot("initial")

    def choose(self, options: tuple[Option, ...]) -> Option:
        if not options:
            raise _Stop("exhausted")
        if len(options) == 1:
            return options[0]
        choice = next(self.decisions, None)
        if choice is None:
            raise _Branch(len(options))
        return options[choice]

    def snapshot(self, kind: str) -> None:
        internal, paper = [], []
        shared = 0
        private = {frame.id: 0 for frame in self.stack}
        for cell, item in self.items.items():
            (paper if item.paper else internal).append((cell, item.value))
            if item.paper or item.inherited:
                continue
            if cell[1].private:
                owner = cell[0]
                if owner is None:
                    raise SpecificationError("Private cell has no owner")
                private[owner] += 1
            else:
                shared += 1
        self.instants.append(Instant(
            kind, tuple(private), tuple(internal), tuple(paper), shared, tuple(private.items()),
        ))

    def event(self, event: Event) -> None:
        self.stack[-1].events.append(event)
        self.snapshot(event.kind)

    def invoke(
        self, candidate: Candidate, argument: Value, stream: list[object] | None = None,
    ) -> Frame:
        contract = candidate.operation
        if not contract.accepts(argument):
            raise SpecificationError(f"{contract.name} input outside its contract: {argument!r}")
        argument.decode()
        context = Context(argument, self.tool, self.prompt, tuple(
            (cell, Item(item.value, item.paper))
            for cell, item in self.items.items() if cell[0] is None and cell[1] in candidate.workspace
        ), tuple(self.history) if candidate.reads_history else ())
        prior_items = self.items.copy()
        stream = [] if stream is None else stream
        active = _Active(self.next_id, candidate, stream, len(stream))
        self.next_id += 1
        prior_stream = len(active.stream)
        self.snapshot("suspend")
        self.stack.append(active)
        entry = len(self.instants)
        self.snapshot("entry")
        production = candidate.production
        try:
            self.block(production.body, [{production.parameter: argument}])
        except _Stop as stop:
            outcome, answer, goal = stop.outcome, stop.answer, stop.goal
        else:
            raise SpecificationError(f"{candidate.name} ended without a return or miss")

        if outcome != "exhausted":
            guard = production.guard
            applies = guard is None or guard.applies(argument.syntax)
            if (outcome == "success") != applies:
                raise SpecificationError(f"{candidate.name} disagrees with its guard")
            if answer is not None:
                checks = contract.check(argument, answer)
                if not checks.passed:
                    raise SpecificationError(f"{contract.name} rejected {answer.syntax!r}: {checks}")
                if goal is not None and not goal.accepts(answer):
                    raise SpecificationError(f"Invalid goal transition to {goal.name}")
                if contract.workspace_effect is not None:
                    changes = tuple(
                        (cell[1], cell[2], None if cell not in self.items else self.items[cell].value.syntax)
                        for cell in dict.fromkeys((*prior_items, *self.items))
                        if cell[0] is None and prior_items.get(cell) != self.items.get(cell)
                    )
                    if not contract.workspace_effect(argument.syntax, answer.syntax, changes):
                        raise SpecificationError(f"Invalid workspace effect of {candidate.name}")
                if contract.stream_effect is not None:
                    emitted = tuple(active.stream[prior_stream:])
                    if not contract.stream_effect(argument.syntax, answer.syntax, emitted):
                        raise SpecificationError(f"Invalid answer-stream effect of {candidate.name}")
            elif len(active.stream) != prior_stream or self._locations(self.items) != self._locations(prior_items):
                raise SpecificationError(f"{candidate.name} changed the problem on a miss")
            if any(cell[0] == active.id for cell in self.items):
                raise SpecificationError(f"{candidate.name} returned with unconsumed local items")

        self.snapshot("before return")
        if outcome == "exhausted":
            for cell in tuple(self.items):
                if cell[0] == active.id:
                    del self.items[cell]
                    self.snapshot("abandon local item")
        self.stack.pop()
        self.snapshot("return")
        self.history.append((candidate, argument, outcome, answer))
        return Frame(
            active.id, candidate, context, outcome, answer, goal, tuple(active.events),
            entry, len(self.instants) - 1,
        )

    @staticmethod
    def _locations(items: dict[Cell, Item]) -> dict[Cell, tuple[Value, bool]]:
        return {cell: (item.value, item.paper) for cell, item in items.items()}

    @staticmethod
    def syntax(value: object) -> object:
        if isinstance(value, Value):
            return value.syntax
        if isinstance(value, tuple):
            return tuple(_Run.syntax(item) for item in value)
        return value

    @classmethod
    def represent(cls, fmt: Format, value: object) -> Value:
        if isinstance(value, Value):
            return value
        if isinstance(value, tuple):
            if fmt.fields is not None and len(fmt.fields) == len(value):
                fields = tuple(cls.represent(field, item) for field, item in zip(fmt.fields, value))
                if any(item.format is not field for field, item in zip(fmt.fields, fields)):
                    raise SpecificationError(f"Mismatched field format in {fmt.name}")
                return fmt.represent(tuple(item.syntax for item in fields))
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
            raise SpecificationError(f"Expected a nonnegative cap, got {value!r}")
        return value

    def apply(self, primitive: Primitive, value: object) -> Value:
        contract = primitive.contract
        argument = self.represent(contract.input, value)
        if not contract.accepts(argument):
            raise SpecificationError(f"Invalid arguments to {contract.name}: {argument!r}")
        answer = contract.output.represent(primitive.interpret(deepcopy(argument.syntax)))
        checks = contract.check(argument, answer)
        if not checks.passed:
            raise SpecificationError(f"{contract.name} rejected {answer.syntax!r}: {checks}")
        if primitive.kind == "T" and type(answer.syntax) is not bool:
            raise SpecificationError(f"{contract.name} must return a Boolean")
        if primitive.kind != "wire":
            self.event(Event(primitive.kind, argument.syntax, answer.syntax, primitive))
        return answer

    def cell(self, address: Address, scopes: list[dict[str, object]]) -> Cell:
        storage = address.storage
        index = self.syntax(self.expression(address.index, scopes))
        return (None if storage.workspace else self.stack[-1].id), storage, index

    def transfer(self, cell: Cell, to_paper: bool) -> None:
        if self.tool is Tool.MENTAL:
            raise SpecificationError("Paper access in mental mode")
        item = self.items.get(cell)
        if item is None or item.paper == to_paper:
            raise SpecificationError(f"Undefined paper transfer at {cell[1].name}[{cell[2]!r}]")
        self.event(Event("W" if to_paper else "R", cell, item.value))
        self.items[cell] = Item(item.value, to_paper, item.inherited if to_paper else False)
        self.snapshot("after transfer")

    def release(self, cell: Cell) -> None:
        item = self.items.get(cell)
        if item is None or item.paper:
            raise SpecificationError(f"Release requires an internal item at {cell[1].name}")
        self.event(Event("release", cell, item.value))
        del self.items[cell]
        self.snapshot("after release")

    def lower(self, operation: Contract, argument: Value, cap: int, stream: bool) -> Value | None:
        caller = self.stack[-1]
        if self.space.ranks[operation] >= caller.candidate.rank:
            raise SpecificationError("Request does not descend in rank")
        choices = self.space.by_interface[operation]
        for _ in range(cap):
            if not choices:
                break
            candidate = self.choose(choices)
            child = self.invoke(candidate, argument, caller.stream if stream else None)
            self.event(Event("request", argument, child.answer, operation, child))
            if child.outcome == "exhausted":
                raise _Stop("exhausted")
            if child.succeeded:
                return child.answer
        return None

    def expression(self, expr: Expr, scopes: list[dict[str, object]]) -> object:
        match expr:
            case Ref(name):
                return self.binding(name, scopes)[name]
            case Literal(value):
                return value
            case Prompt():
                return self.prompt
            case ToolIs(tool):
                return self.tool is tool
            case History():
                return tuple(self.history)
            case Pack(items):
                return tuple(self.expression(item, scopes) for item in items)
            case Get(source, index):
                value = self.expression(source, scopes)
                if isinstance(value, Value) and value.format.fields is not None:
                    return value.format.fields[index].represent(value.syntax[index])
                return self.syntax(value)[index]
            case Apply(primitive, argument):
                return self.apply(primitive, self.expression(argument, scopes))
            case Call(operation, argument, cap, stream):
                value = self.represent(operation.input, self.expression(argument, scopes))
                answer = self.lower(operation, value, cap, stream)
                if answer is not None:
                    return answer
                raise _Stop("exhausted")
            case Present(address):
                return self.cell(address, scopes) in self.items
            case Access(address, mode):
                cell = self.cell(address, scopes)
                item = self.items.get(cell)
                if mode not in {"peek", "load", "take"}:
                    raise SpecificationError(f"Invalid storage access mode {mode!r}")
                if item is None or (item.paper and mode == "peek"):
                    raise SpecificationError(f"Undefined internal access at {cell[1].name}")
                if item.paper:
                    self.transfer(cell, to_paper=False)
                if mode == "take":
                    self.release(cell)
                return item.value
            case Choose(traversal):
                value = self.select_sequence(traversal, scopes)
                result = self.choose(value)
                self.event(Event("choice", value, result))
                return result
            case _:
                raise SpecificationError(f"Unknown expression {expr!r}")

    def select_sequence(self, expr: Expr, scopes: list[dict[str, object]]) -> tuple:
        value = self.syntax(self.expression(expr, scopes))
        if not isinstance(value, (tuple, list, str, range)):
            raise SpecificationError("Traversal requires a finite represented sequence")
        return tuple(value)

    def block(self, body: Block, scopes: list[dict[str, object]]) -> None:
        for statement in body:
            active = self.stack[-1]
            output = active.candidate.operation.output
            match statement:
                case Bind(name, expr):
                    scopes[-1][name] = self.expression(expr, scopes)
                case Set(name, expr):
                    self.binding(name, scopes)[name] = self.expression(expr, scopes)
                case Return(expr) | Advance(expr, _):
                    answer = self.represent(output, self.expression(expr, scopes))
                    goal = statement.goal if isinstance(statement, Advance) else None
                    raise _Stop("success", answer, goal)
                case Finish(formatter):
                    answer = self.apply(formatter, tuple(active.stream[active.stream_start:]))
                    raise _Stop("success", answer)
                case Emit(expr):
                    value = self.syntax(self.expression(expr, scopes))
                    active.stream.append(value)
                    self.event(Event("emit", value))
                case Miss():
                    raise _Stop("miss")
                case If(test, then, otherwise):
                    branch = then if self.syntax(self.expression(test, scopes)) else otherwise
                    self.block(branch, [*scopes, {}])
                case Match(guard, argument, then, otherwise):
                    value = self.syntax(self.expression(argument, scopes))
                    self.block(then if guard.applies(value) else otherwise, [*scopes, {}])
                case For(item, traversal, cap, inner, measured):
                    limit = self.natural(cap, scopes)
                    values = self.select_sequence(traversal, scopes)
                    for index, value in enumerate(values):
                        if index >= limit:
                            raise SpecificationError("For exceeded its entry cap")
                        if measured:
                            self.event(Event("I", index, value))
                        self.block(inner, [*scopes, {item: value}])
                case While(test, cap, inner):
                    limit = self.natural(cap, scopes)
                    index = 0
                    while self.syntax(self.expression(test, scopes)):
                        if index >= limit:
                            raise SpecificationError("While exceeded its entry cap")
                        self.event(Event("I", index, index))
                        self.block(inner, [*scopes, {}])
                        index += 1
                case Acquire(address, expr) | Update(address, expr):
                    cell = self.cell(address, scopes)
                    fmt = address.storage.format
                    value = self.represent(fmt, self.expression(expr, scopes))
                    previous = self.items.get(cell)
                    update = isinstance(statement, Update)
                    if (update and (previous is None or previous.paper)) or (not update and previous is not None):
                        raise SpecificationError(f"Invalid storage lifetime at {address.storage.name}")
                    if value.format is not fmt or not fmt.valid(value.syntax) or not fmt.normal(value.syntax):
                        raise SpecificationError(f"Invalid item at {address.storage.name}")
                    value.decode()
                    action = "update" if update else "acquire"
                    self.event(Event(action, cell, value))
                    self.items[cell] = Item(value)
                    self.snapshot(f"after {action}")
                    if address.storage.buffered and self.tool is Tool.PAPER:
                        self.transfer(cell, to_paper=True)
                case Release(address):
                    self.release(self.cell(address, scopes))
                case PaperWrite(address) | PaperRead(address):
                    self.transfer(self.cell(address, scopes), isinstance(statement, PaperWrite))
                case _:
                    raise SpecificationError(f"Unknown statement {statement!r}")


def _explore(
    space: CandidateSpace, context: Context, run_plan: Callable[[_Run], Trace],
) -> Iterator[Trace]:
    # Each decision prefix describes one branch. Re-executing it gives every
    # branch its own workspace and keeps primitives independent of search.
    pending = [()]
    while pending:
        decisions = pending.pop()
        run = _Run(space, context, decisions)
        try:
            yield run_plan(run)
        except _Branch as branch:
            pending.extend((*decisions, i) for i in reversed(range(branch.count)))
        except SpecificationError:
            raise
        except Exception as exc:
            raise SpecificationError(f"Undefined execution on {context.argument.syntax!r}: {exc}") from exc


def replay(space: CandidateSpace, candidate: Candidate, context: Context) -> Iterator[Trace]:
    """Prescribe one invocation, with fresh per-request choices and local accounting."""
    def plan(run: _Run) -> Trace:
        frame = run.invoke(candidate, context.argument)
        return Trace(context.argument, context.tool, (frame,), tuple(run.instants), frame.answer)

    return _explore(space, context, plan)


def derive(
    space: CandidateSpace, request: Request, argument: Value,
    mastered: Iterable[Candidate] | None = None,
) -> Iterator[Trace]:
    """Enumerate complete and exhausted outer routes in deterministic order."""
    allowed = None if mastered is None else frozenset(mastered)
    if not request.operation.accepts(argument):
        raise SpecificationError(f"Invalid target input to {request.name}")
    context = Context(argument, request.tool, argument)

    def plan(run: _Run) -> Trace:
        frames, answer = [], None
        goal, current = request.operation, argument
        for _ in range(request.limit):
            choices = tuple(h for h in space.by_interface[goal] if allowed is None or h in allowed)
            if not choices:
                break
            frame = run.invoke(run.choose(choices), current)
            frames.append(frame)
            if frame.outcome == "exhausted":
                break
            if not frame.succeeded:
                continue
            result = frame.answer
            assert result is not None
            checks = request.check(argument, result)
            if checks.passed:
                answer = result
                if run.items:
                    raise SpecificationError(f"{request.name} finished with live workspace")
                break
            if frame.next_goal is None or (checks.syntax and checks.normal):
                raise SpecificationError(f"{request.name} rejected {result.syntax!r}: {checks}")
            goal, current = frame.next_goal, result
        return Trace(argument, request.tool, tuple(frames), tuple(run.instants), answer)

    return _explore(space, context, plan)


def observe(specification: Specification) -> Observations:
    """Discover H, then collect restricted routes and all successful isolated replays."""
    grammar = enumerate_candidates(specification)
    successful = set()
    for request in specification.requests:
        if any(value in request.profile[:i] for i, value in enumerate(request.profile)):
            raise SpecificationError(f"Duplicate input in {request.name}")
        for value in request.profile:
            for trace in derive(grammar, request, value):
                successful.update(frame.candidate for frame in trace.frames() if frame.succeeded)

    space = grammar.restrict(successful)
    runs: dict[Request, tuple[tuple[Trace, ...], ...]] = {}
    contexts: dict[Candidate, dict[Context, None]] = {h: {} for h in space.candidates}
    for request in specification.requests:
        groups = tuple(tuple(derive(space, request, value)) for value in request.profile)
        runs[request] = groups
        for group in groups:
            for trace in group:
                for frame in trace.frames():
                    if frame.succeeded:
                        contexts[frame.candidate].setdefault(frame.context, None)
    replays = {}
    for candidate, entries in contexts.items():
        successful_replays = {}
        for context in entries:
            traces = tuple(
                trace for trace in replay(space, candidate, context) if trace.attempts[0].succeeded
            )
            if not traces:
                raise SpecificationError(f"Missing isolated replay for {candidate.name}")
            successful_replays[context] = traces
        replays[candidate] = MappingProxyType(successful_replays)
    return Observations(space, MappingProxyType(runs), MappingProxyType(replays))
