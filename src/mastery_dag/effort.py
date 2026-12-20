"""Exact residual effort and the finite family of M3 scenario inequalities."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import inf
from typing import Iterable, Iterator, TypeAlias

from .candidates import Candidate, Identity
from .spec import Request, Value
from .trace import Frame, Trace

Mastered: TypeAlias = Iterable[Candidate | Identity]


@dataclass(frozen=True)
class EffortParams:
    f: Fraction = Fraction(2)
    p: Fraction = Fraction(1)
    r: Fraction = Fraction(1)
    c: Fraction = Fraction(1)
    w: Fraction = Fraction(2)

    def __post_init__(self) -> None:
        for name in ("f", "p", "r", "c", "w"):
            value = getattr(self, name)
            if type(value) not in (int, Fraction) or value <= 0:
                raise ValueError(f"{name} must be a positive rational")
            object.__setattr__(self, name, Fraction(value))


DEFAULT_PARAMS = EffortParams()


def _ids(mastered: Mastered) -> frozenset[Identity]:
    return frozenset(m.identity if isinstance(m, Candidate) else m for m in mastered)


def direct_effort(frame: Frame, params: EffortParams = DEFAULT_PARAMS) -> Fraction:
    prices = {"F": params.f, "P": params.p, "T": params.r}
    events = frame.events
    return sum(
        (prices.get(event.kind, Fraction(0)) for event in events),
        params.c * max(0, len(events) - 1),
    )


def _paths(trace: Trace) -> Iterator[tuple[Frame, frozenset[Identity]]]:
    def walk(frame: Frame, path: frozenset[Identity]) -> Iterator[tuple[Frame, frozenset[Identity]]]:
        identity = frame.candidate.identity
        if trace.eligible is None or identity in trace.eligible:
            path = path | {identity}
        yield frame, path
        for event in frame.events:
            if event.child is not None:
                yield from walk(event.child, path)

    return walk(trace.root, frozenset())


@dataclass(frozen=True)
class ScenarioTerm:
    frame: int
    path: frozenset[Identity]
    weight: Fraction


@dataclass(frozen=True)
class Scenario:
    argument: Value
    instant: int
    terms: tuple[ScenarioTerm, ...]

    def cost(self, mastered: Mastered = ()) -> Fraction:
        selected = _ids(mastered)
        return sum(
            (term.weight for term in self.terms if term.path.isdisjoint(selected)), Fraction(0),
        )

    def loss(self, before: Mastered, after: Mastered) -> Fraction:
        """The right-hand side of the scenario subtraction identity."""
        previous, following = _ids(before), _ids(after)
        if not previous <= following:
            raise ValueError("Scenario subtraction requires nested mastery sets")
        added = following - previous
        return sum((
            term.weight for term in self.terms
            if term.path.isdisjoint(previous) and not term.path.isdisjoint(added)
        ), Fraction(0))


def scenarios(trace: Trace, params: EffortParams = DEFAULT_PARAMS) -> Iterator[Scenario]:
    frames = tuple((frame.id, path, direct_effort(frame, params)) for frame, path in _paths(trace))
    for time, instant in enumerate(trace.instants):
        holdings = dict(instant.holdings)
        yield Scenario(trace.root.argument, time, tuple(
            ScenarioTerm(frame, path, cost + params.w * holdings.get(frame, 0))
            for frame, path, cost in frames
        ))


def strict_improvement(scenarios: Iterable[Scenario], before: Mastered, after: Mastered) -> bool:
    previous, following = _ids(before), _ids(after)
    if not previous <= following:
        raise ValueError("Strict improvement requires nested mastery sets")
    costs = tuple((scenario.cost(previous), scenario) for scenario in scenarios)
    worst = max(cost for cost, _ in costs)
    return all(scenario.loss(previous, following) > 0 for cost, scenario in costs if cost == worst)


def peak_holdings(trace: Trace, mastered: Mastered = ()) -> int:
    selected = _ids(mastered)
    exposed = {frame.id for frame, path in _paths(trace) if path.isdisjoint(selected)}
    return max(sum(units for frame, units in instant.holdings if frame in exposed)
               for instant in trace.instants)


def instance_effort(
    trace: Trace, mastered: Mastered = (), params: EffortParams = DEFAULT_PARAMS,
) -> Fraction:
    """Price a trace, including a miss when inspecting an attempted execution."""
    selected = _ids(mastered)
    local = sum((
        direct_effort(frame, params) for frame, path in _paths(trace) if path.isdisjoint(selected)
    ), Fraction(0))
    return local + params.w * peak_holdings(trace, selected)


def method_effort(
    candidate: Candidate, traces: Iterable[Trace], mastered: Mastered = (),
    params: EffortParams = DEFAULT_PARAMS,
) -> Fraction:
    selected = _ids(mastered)
    costs = (
        instance_effort(trace, selected, params) for trace in traces
        if trace.root.candidate == candidate and trace.root.succeeded
    )
    return max(costs)


@dataclass(frozen=True)
class CoveredInput:
    argument: Value
    answer: Value
    cost: Fraction


@dataclass(frozen=True)
class TargetCoverage:
    compatible: bool
    complete: bool
    successes: tuple[CoveredInput, ...]
    cost: Fraction | float


def target_coverage(
    request: Request, candidate: Candidate, traces: Iterable[Trace], mastered: Mastered = (),
    params: EffortParams = DEFAULT_PARAMS,
) -> TargetCoverage:
    if request.operation is not candidate.operation:
        return TargetCoverage(False, False, (), inf)
    selected = _ids(mastered)
    successful = [
        trace for trace in traces if trace.root.candidate == candidate and trace.root.succeeded
    ]
    covered = []
    for value in request.profile:
        for trace in successful:
            answer = trace.root.answer
            if (trace.root.argument == value and answer is not None
                    and request.check(value, answer).passed):
                covered.append(CoveredInput(value, answer, instance_effort(trace, selected, params)))
                break
    complete = len(covered) == len(request.profile)
    return TargetCoverage(
        True, complete, tuple(covered),
        max(entry.cost for entry in covered) if complete else inf,
    )
