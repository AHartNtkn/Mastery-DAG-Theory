# R1a. Derived skills and coupled library learning

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 0, Step 2a.** Working [tentative R1a solution](../construction/R1a-derived-skills-and-coupled-library-learning.md) and [verification audit](../construction/R1a-verification-audit.md) are in place to build [R1b](R1b-cold-start-discovery.md) on (subject to revision if R1b–R3 expose defects).

## Inputs

- The [tentative R0 specification](../construction/R0-non-cheating-theory-input.md) and a finite corpus of valid [R0 §2](../construction/R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) derivations of instances of $Q$. The corpus is a constructor intermediate. [R1b](R1b-cold-start-discovery.md) owns seed discovery.
- The [E6 literature dossier](../construction/E6-deriving-skills-from-theories-and-tasks.md), [research charter](../../../charter.md), [derived candidates and generators](../construction/results/derived-candidates-and-generators.md), and [modeling boundaries](../../../results/modeling-boundaries.md).

## Core question and constraints

Given an admissible $I=(T,R,Q)$ and the corpus, how can a constructor work backward from target problems to learn reusable partial moves and compress their solutions into a mastery DAG in one coupled problem? Reject blind forward enumeration from bare $T$ up to an arbitrary size cutoff.

1. **Define a candidate skill.** Give a lifted, scope-preserving dependency sub-DAG or an equivalent abstraction. Specify its guard over obtainable observations, its checked partial-progress effect replayable in R0 §2 for every allowed witness choice, and its composition interface for consuming and exporting spellings, facts, and fresh names. Use one definition for equational arithmetic and algebra, ordered noncommutative rewriting in $F_2$, and coherent existential constructions with dependent witnesses. Exclude author-supplied procedures, loops, `Call` trees, and verdict oracles.
2. **Learn and compress jointly.** Adapt dependency-graph sub-DAG extraction, explanation-based lifting, and e-graph or equivalence-aware anti-unification beyond their published domains where needed. Use one objective to govern skill creation, shared sub-skill factoring, and prerequisite structure. Account for description savings, guard recognition, parameter matching, and choice among applicable moves. State effort and objective parameters explicitly. Justify prerequisite credit by the work earlier mastery makes routine.

## Closing deliverable

Give minimal formal definitions, a coupled extraction and compression objective and procedure, and soundness, termination, and exactness claims with explicit hypotheses and optimization scope. Show which observations, effects, and dependencies the abstraction preserves. Work through these cases with replayable derivations and the resulting library and prerequisite choices.

- Decimal addition of `47 + 58` and `999 + 1`, including the observed digits and reuse across carry propagation.
- Free-group reduction of `baA`, including the observed inverse pair and preservation of factor order.
- Euclid I.1 followed by dependent ray transfer, preserving both incidences of one fresh point and reusing that same point.

## What the next milestones consume

[R1b](R1b-cold-start-discovery.md) consumes the corpus interface and learned-library procedure. [R1c](R1c-identifiable-complete-subdomains.md) uses the skill interface and coupled objective to characterize sampling-free synthesis and scope any claims of exact optimality. [R2a](R2a-peer-reversible-moves.md), [R2b](R2b-mastery-dependent-search.md), [R2c](R2c-propositions-vs-skills.md), and [R3](R3-backend-audit-and-reintegration.md) consume the skill interface, coupled objective, and proved scope.

## Pass / fail gate

Pass only if one minimal formalism supports checked replay and composition across all three domains and the joint objective governs what is learned and how it is factored. Fail on hidden work, arbitrary theory-size cutoffs, disconnected learning and DAG stages, or domain-specific machinery that substitutes for a shared abstraction.
