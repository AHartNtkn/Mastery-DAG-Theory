"""Executable M1 specifications, candidate generation, and exact residual effort."""

from .candidates import Candidate, CandidateSpace, Identity, enumerate_candidates, operation_ranks
from .effort import (
    DEFAULT_PARAMS, CoveredInput, EffortParams, Scenario, ScenarioTerm, TargetCoverage,
    direct_effort, instance_effort, method_effort, peak_holdings, scenarios, strict_improvement,
    target_coverage,
)
from .spec import (
    Acquire, AnswerChecks, Apply, Bind, Call, Contract, For, Format, Get, Guard, If, Law,
    Literal, Miss, Operation, Pack, Presentation, Primitive, Production, Ref, Release,
    Request, Return, Set, Sort, Specification, SpecificationError, Symbol, Theory, Value, While, product,
)
from .trace import Event, Frame, Instant, Observations, Trace, execute, observe

__all__ = [
    "DEFAULT_PARAMS", "Acquire", "AnswerChecks", "Apply", "Bind", "Call", "Candidate",
    "CandidateSpace", "Contract", "CoveredInput", "EffortParams", "Event", "For", "Format",
    "Frame", "Get", "Guard", "Identity", "If", "Instant", "Law", "Literal", "Miss", "Observations",
    "Operation", "Pack", "Presentation", "Primitive", "Production", "Ref", "Release", "Request",
    "Return", "Scenario", "ScenarioTerm", "Set", "Sort", "Specification", "SpecificationError", "Symbol",
    "TargetCoverage", "Theory", "Trace", "Value", "While", "direct_effort", "enumerate_candidates",
    "execute", "instance_effort", "method_effort", "observe", "operation_ranks", "peak_holdings",
    "product", "scenarios", "strict_improvement", "target_coverage",
]
