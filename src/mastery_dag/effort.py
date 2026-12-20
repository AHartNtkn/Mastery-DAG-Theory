"""Exact trace prices and the prompted-learning and open-solving queries."""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, fields
from fractions import Fraction
from math import inf
from types import MappingProxyType
from typing import Iterable, Mapping, TypeAlias
from weakref import ReferenceType, ref

from .candidates import Candidate
from .spec import Request, Value
from .trace import Context, Frame, Observations, Trace

Rational: TypeAlias = int | Fraction
Mastered: TypeAlias = Iterable[Candidate]
Cost: TypeAlias = Fraction | float  # The only non-rational cost is positive infinity.
Load: TypeAlias = tuple[int, frozenset[tuple[Candidate, int]]]


@dataclass(frozen=True)
class EffortParams:
    f: Fraction = Fraction(2)
    p: Fraction = Fraction(1)
    r: Fraction = Fraction(1)
    i: Fraction = Fraction(1)
    w: Fraction = Fraction(3)
    d_W: Fraction = Fraction(1, 2)
    d_R: Fraction = Fraction(1, 2)
    k: Fraction = Fraction(1)
    c: Fraction = Fraction(1)
    s: Fraction = Fraction(1)
    lam: Fraction = Fraction(1, 2)
    procedural_residual: int | Fraction = Fraction(1, 4)
    routine_share: Rational = Fraction(1)
    comfort_load: Rational = Fraction(20)
    overload_slope: Rational = Fraction(0)

    def __post_init__(self) -> None:
        residual = self.procedural_residual
        if type(residual) not in (int, Fraction) or not 0 < residual <= 1:
            raise ValueError(f"Invalid procedural_residual={residual!r}")
        object.__setattr__(self, "procedural_residual", Fraction(residual))
        rho = self.routine_share
        if type(rho) not in (int, Fraction) or not 0 <= rho <= 1:
            raise ValueError(f"Invalid routine_share={rho!r}")
        comfort = self.comfort_load
        if type(comfort) not in (int, Fraction) or comfort <= 0:
            raise ValueError(f"Invalid comfort_load={comfort!r}")
        slope = self.overload_slope
        if type(slope) not in (int, Fraction) or slope < 0:
            raise ValueError(f"Invalid overload_slope={slope!r}")
        object.__setattr__(self, "routine_share", Fraction(rho))
        object.__setattr__(self, "comfort_load", Fraction(comfort))
        object.__setattr__(self, "overload_slope", Fraction(slope))
        for field in fields(self):
            name = field.name
            if name in {"procedural_residual", "routine_share", "comfort_load", "overload_slope"}:
                continue
            value = getattr(self, name)
            if type(value) not in (int, Fraction) or value < 0 or (value == 0 and name not in {"s", "lam"}):
                raise ValueError(f"Invalid rational price {name}={value!r}")
            object.__setattr__(self, name, Fraction(value))


DEFAULT_PARAMS = EffortParams()


def direct_effort(frame: Frame, params: EffortParams = DEFAULT_PARAMS) -> Fraction:
    counts = Counter(event.kind for event in frame.events)
    return params.f * counts["F"] + params.p * counts["P"] + params.r * counts["T"] + params.i * counts["I"]


@dataclass(frozen=True)
class Price:
    A: Fraction
    G: Fraction

    @property
    def total(self) -> Fraction:
        return self.A + self.G


@dataclass(frozen=True)
class Accounting:
    """Sufficient statistics for pricing a trace at every mastery set."""

    local: tuple[tuple[Candidate, Fraction], ...]
    loads: tuple[Load, ...]
    N: int
    J: int
    S: int
    W: int
    R: int
    params: EffortParams

    @classmethod
    def from_trace(cls, trace: Trace, params: EffortParams = DEFAULT_PARAMS) -> Accounting:
        frames = {frame.id: frame for frame in trace.frames()}
        loads = {}
        for instant in trace.instants:
            private = Counter()
            for frame, units in instant.private:
                if units:
                    private[frames[frame].candidate] += units
            loads[instant.shared, frozenset(private.items())] = None
        stats = Counter(event.kind for frame in frames.values() for event in frame.events)
        transitions = tuple(trace.transitions())
        return cls(
            tuple((frame.candidate, direct_effort(frame, params)) for frame in frames.values()),
            tuple(loads), len(frames), len(transitions),
            sum(left.candidate != right.candidate for left, right in transitions),
            stats["W"], stats["R"], params,
        )

    @staticmethod
    def load(instant: Load, mastered: frozenset[Candidate]) -> int:
        shared, private = instant
        return shared + sum(units for label, units in private if label not in mastered)

    def peak(self, mastered: Mastered = ()) -> int:
        selected = frozenset(mastered)
        return max(self.load(instant, selected) for instant in self.loads)

    @property
    def overhead(self) -> Fraction:
        p = self.params
        return p.d_W * self.W + p.d_R * self.R + p.k * self.N + p.c * self.J + p.s * self.S

    def work(self, mastered: Mastered = ()) -> Fraction:
        selected = frozenset(mastered)
        local = sum(cost for label, cost in self.local if label not in selected)
        return local + self.params.w * self.peak(selected) + self.overhead

    def price(self, mastered: Mastered = ()) -> Price:
        selected = frozenset(mastered)
        cues = Counter(label.cue for label in selected)
        fan = sum(cues[label.cue] - (label in selected) for label, _ in self.local)
        return Price(self.work(selected), self.params.lam * fan)

    def difference(self, before: Mastered, after: Mastered) -> Fraction:
        """The right-hand side of the fixed-trace difference identity."""
        previous, following = _nested(before, after)
        added = following - previous
        return sum(cost for label, cost in self.local if label in added) + self.params.w * (
            self.peak(previous) - self.peak(following)
        )

    def peak_drops(self, before: Mastered, after: Mastered) -> bool:
        """Whether all old maxima lose a positive newly automatic holding."""
        previous, following = _nested(before, after)
        added = following - previous
        peak = self.peak(previous)
        return all(
            any(label in added and units > 0 for label, units in instant[1])
            for instant in self.loads if self.load(instant, previous) == peak
        )


def _nested(before: Mastered, after: Mastered) -> tuple[frozenset[Candidate], frozenset[Candidate]]:
    previous, following = frozenset(before), frozenset(after)
    if not previous <= following:
        raise ValueError("Expected nested mastery sets")
    return previous, following


def price_trace(trace: Trace, mastered: Mastered = (), params: EffortParams = DEFAULT_PARAMS) -> Price:
    return Accounting.from_trace(trace, params).price(mastered)


_EntryLoads: TypeAlias = Mapping[Candidate, Mapping[Context, Fraction]]
# Key by observation identity and release its tables when the observation dies.
_reference_cache: dict[int, tuple[ReferenceType[Observations], dict[EffortParams, _EntryLoads]]] = {}


def automatic_entry_loads(
    observed: Observations, params: EffortParams = DEFAULT_PARAMS,
) -> _EntryLoads:
    """Fan-free entry minima with every observed schema automatic, including misses."""
    key = id(observed)
    cached = _reference_cache.get(key)
    if cached is None:
        cached = _reference_cache.setdefault(key, (ref(observed, lambda _: _reference_cache.pop(key, None)), {}))
    _, prices = cached
    if params not in prices:
        full = frozenset(observed.candidates)
        rows = MappingProxyType({
            h: MappingProxyType({
                z: min(Accounting.from_trace(trace, params).work(full) for trace in traces)
                for z, traces in entries.items()
            })
            for h, entries in observed.replays.items()
        })
        return prices.setdefault(params, rows)
    return prices[params]


def reference_load(
    observed: Observations, candidate: Candidate, params: EffortParams = DEFAULT_PARAMS,
    *, contexts: Iterable[Context] | None = None,
) -> Fraction:
    """Required capacity at complete automaticity, restricted to the specified scope."""
    entries = automatic_entry_loads(observed, params)[candidate]
    return max(entries.values()) if contexts is None else max(entries[z] for z in contexts)


def excess_load(load: Fraction, reference: Fraction) -> Fraction:
    """Capacity above the head's fixed automatic requirement."""
    return load - reference


def learning_charge(load: Fraction, reference: Fraction, params: EffortParams = DEFAULT_PARAMS) -> Fraction:
    """Price the routine requirement and excess capacity above it."""
    return (
        params.routine_share * reference + excess_load(load, reference)
        + params.overload_slope * max(0, load - max(params.comfort_load, reference))
    )


def _reference_offset(reference: Fraction, params: EffortParams) -> Fraction:
    """The reference-dependent constant subtracted from the raw-load schedule."""
    return (
        (1 - params.routine_share) * reference
        + params.overload_slope * max(0, reference - params.comfort_load)
    )


def learn(
    observed: Observations, candidate: Candidate, mastered: Mastered = (),
    params: EffortParams = DEFAULT_PARAMS,
) -> Fraction:
    """Worst successful entry context, each using its cheapest prompted replay."""
    selected = frozenset(mastered)
    return max(
        min(Accounting.from_trace(trace, params).work(selected) for trace in traces)
        for traces in observed.replays[candidate].values()
    )


def learn_strictly_drops(
    observed: Observations, candidate: Candidate, before: Mastered, after: Mastered,
    params: EffortParams = DEFAULT_PARAMS,
) -> bool:
    previous, following = _nested(before, after)
    groups = tuple(
        tuple(Accounting.from_trace(trace, params) for trace in traces)
        for traces in observed.replays[candidate].values()
    )
    minima = tuple(min(cost.work(previous) for cost in group) for group in groups)
    worst = max(minima)
    return all(
        any(cost.work(following) < worst for cost in group)
        for old, group in zip(minima, groups) if old == worst
    )


@dataclass(frozen=True)
class Minimum:
    trace: Trace
    price: Price


@dataclass(frozen=True)
class InputSolution:
    argument: Value
    cost: Cost
    minima: tuple[Minimum, ...]


@dataclass(frozen=True)
class Solution:
    worst: Cost
    mean: Cost
    inputs: tuple[InputSolution, ...]

    @property
    def coordinates(self) -> tuple[Cost, Cost]:
        return self.worst, self.mean


def solve(
    observed: Observations, request: Request, mastered: Mastered = (),
    params: EffortParams = DEFAULT_PARAMS,
) -> Solution:
    """Price available solutions, retaining every minimizing trace and its A and G."""
    selected = frozenset(mastered) & frozenset(observed.candidates)
    inputs = []
    for argument, traces in zip(request.profile, observed.target_runs[request]):
        cost, minima = inf, []
        for trace in traces:
            if trace.answer is None or any(frame.candidate not in selected for frame in trace.attempts):
                continue
            price = price_trace(trace, selected, params)
            if price.total < cost:
                cost, minima = price.total, []
            if price.total == cost:
                minima.append(Minimum(trace, price))
        inputs.append(InputSolution(argument, cost, tuple(minima)))
    masses = request.masses
    assert masses is not None
    return Solution(
        max(entry.cost for entry in inputs),
        sum(mass * entry.cost for mass, entry in zip(masses, inputs)), tuple(inputs),
    )
