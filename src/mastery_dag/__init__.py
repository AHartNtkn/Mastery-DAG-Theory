"""Executable specifications, exact effort queries, and mastery orders."""

from .candidates import Candidate, CandidateSpace, Identity, enumerate_candidates
from .spec import (
    Access, Acquire, Address, Advance, AnswerChecks, Apply, Bind, Call, Choose, Contract, Cue,
    Emit, Finish, For, Format, Get, Guard, History, If, Law, Literal, Match, Miss, Operation, Pack,
    PaperRead, PaperWrite, Present, Presentation, Primitive, Production, Prompt, Ref, Release,
    Request, Return, Set, Sort, Specification, SpecificationError, Storage, Symbol, Theory,
    Tool, ToolIs, Update, Value, While, product,
)
from .trace import (
    Context, Decision, Event, Frame, Instant, LocalRecord, LoopIteration, Observations, PrivateHolding, Site, Trace,
    derive, observe, replay,
)
from .effort import (
    Accounting, DEFAULT_PARAMS, EffortParams, InputSolution, Minimum, Price, Solution,
    Rational, automatic_entry_loads, direct_effort, excess_load, learn, learn_strictly_drops, learning_charge,
    price_trace, reference_load, solve,
)
from .dag import (
    Budgets, EffortRedundantCover, LearningSpace, MasteryDAG, SkillRole, StepFailure,
    TargetBounds, TaskFailure, ValidationReport, classify_roles, learning_space, validate_dag,
)
from .optimize import (
    InfeasibilityCertificate, ObjectiveWeights, OptimalResult, StructuralExhaustion, construct_optimal_dag,
    description_bits, solve_fixed_repertoire, verify_infeasibility_certificate,
)
from .progressive import (
    ActionKey, HoldingKey, Scope, ScopeColumn, ScopeDictionary, ScopePredicate, ScopedDAG, ScopedEffort, ScopedLearningSpace,
    ScopedOptimalResult, ScopedSkill, ScopedValidationReport, construct_optimal_scoped_dag, root_transfer_keys,
    rebind_budgets, rebind_weights, scope_columns, scoped_learning_space, synthesize_scopes, validate_scoped_dag, verify_scoped_infeasibility_certificate,
)
from .cross_rep import (
    Alignment, FibreConflict, FibreSoundness, PreparationModel, PreparationRecord, PreparedDeadlock,
    PreparedEffort, PreparedInfeasibilityCertificate, PreparedOptimalResult, SubsetDPResult,
    check_fibre_soundness, construct_optimal_prepared_dag, prepared_learning_space, subset_dp,
    validate_prepared_dag, verify_prepared_infeasibility_certificate,
)
from .combine import (
    BridgeData, CombinedSpecification, PriceMismatch, SeparabilityReport, TheoryComponent,
    check_separability, combine_specifications, glue_disjoint_results, is_pareto_efficient_design,
)
from .unified import (
    ScopedPreparationModel, ScopedPreparationRecord, UnifiedDeadlock, UnifiedEffort,
    UnifiedInfeasibilityCertificate, UnifiedOptimalResult, UnifiedValidationReport,
    construct_optimal_unified_dag, is_unified_pareto_efficient, unified_learning_space,
    unified_subset_dp, validate_unified_dag, verify_unified_infeasibility_certificate,
)
from .solver_mip import UnifiedMIPResult, solve_unified_mip

from .domain import (
    CandidateAudit, CoverageEvidence, DomainCoverageCertificate, DomainCoverageResult, DomainRound,
    InputRef, InputSource, RefinementWitness, ScopeComparison, StructuralDomain, TerminalLowerBound,
    automatic_terminal_bound, check_witness_sufficiency, refine_domain,
    verify_domain_certificate,
)
