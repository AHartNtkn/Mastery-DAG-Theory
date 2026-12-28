# C4. Symbolic relational factorization and mode-schedule synthesis

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 4.** Working [tentative C4 baseline](../construction/C4-symbolic-factorization-and-schedules.md) (Revision 1, audited by orchestrator) is in place. Gated on [C1](C1-semantic-relational-input.md) and [C2](C2-bounded-cognitive-machine-and-skills.md).

## Inputs

- Closed [C1](C1-semantic-relational-input.md) semantic input and [C2](C2-bounded-cognitive-machine-and-skills.md) `(A, P, T, L)` cognitive machine.
- [Relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) (§1, §4c–d, §5B).
- Prior exploratory findings from [R2a](../construction/R2a-peer-reversible-moves.md) (ZX reversible moves) and [R2c](../construction/R2c-propositions-vs-skills.md) (propositions vs. skills).

## Core question and constraints

How can skill discovery and offline soundness certification extend beyond finite enumerative slices ([C3](C3-finite-slice-skill-discovery.md)) to **continuous, symbolic, and unbounded domains**—such as Euclidean geometry (constructions and refutation proofs) and ZX-calculus diagram equivalence—where exhaustive enumeration over all realizations is impossible?

Requirements:

1. **Offline symbolic factorization and certification:** Define how bounded-interface relational separators, narrowing invariants, refutation schemes, and equivalence rewrites are discovered and certified sound **strictly offline** (e.g., via algebraic, relational, or neo-Peircean diagrammatic certificates) and compiled into executable `C2` `(A, P, T, L)` mode schedules—without turning offline proof micro-steps into learner actions.
2. **Presentation robustness:** Avoid brittle dependence on one lucky syntactic presentation of a domain.
3. **Unified cognitive interface:** Every skill produced by `C4` must satisfy the exact same `C2` execution and resource contract as skills produced by `C3`.

## Closing deliverable

A formal symbolic discovery and schedule-compilation framework, plus verification on:
- **Dual-presentation robustness falsifier:** Provide place value and addition in two independently justified equivalent presentations (powers-of-ten vs. digit-fold) under frozen operator, auxiliary-state, and search budgets; discover in *both* presentations a reusable bounded-interface summary with verified forward and missing-addend `C2` schedules.
- **Non-arithmetic symbolic litmus tests:** Derive certified executable `C2` skills for Euclid I.1 construction, Euclid I.27 proof by contradiction (with explicit paper assumption-scope tracking), and a non-trivial ZX local simplification fragment.

## What the next milestone consumes

[C5](C5-mode-aware-mastery-dag-and-scaling.md) consumes `C4` skills alongside `C3` skills under one uniform DAG constructor, enabling theory-derived [S2](S2-adversarial-domain-boundaries.md).

## Pass / fail gate

- **Pass:** Passes the dual-presentation robustness falsifier on both arithmetic presentations and derives certified, resource-charged `C2` skills on Euclid I.1/I.27 and ZX without smuggling solutions into `C1` or leaking offline proof steps into learner execution.
- **Fail:** Fails on either equivalent arithmetic presentation, cannot handle Euclid I.27 refutation/assumption discharge, breaks ZX scalar/equivalence soundness, or collapses back into formal proof-step micro-execution.
