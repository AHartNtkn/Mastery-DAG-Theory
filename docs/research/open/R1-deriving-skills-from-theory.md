# R1. Deriving skills from theory

**Gated on [R0](R0-non-cheating-theory-input.md) · Layer 0, Step 2.**

## Inputs

- Only the [R0 theory, representation, and target-task input](R0-non-cheating-theory-input.md) for domain-specific derivation data.
- The [charter's definition of skill](../charter.md), [derived candidates and generators](../results/derived-candidates-and-generators.md), and [modeling boundaries](../results/modeling-boundaries.md).

## Core question and constraints

How does a constructor generate candidate heuristics whose application can become automatic? Give each candidate a precise identity, an applicability condition on available observations, and a checked effect. A candidate may make useful progress without solving the whole task. Complex solutions may compose derived heuristics. No candidate procedure, decomposition, or `Call` graph may be supplied by the domain author.

Account for what the settled constructions yield and where they stop:

- Finite Horn theories determine minimal-premise inference rules. A symmetry-invariant choice of a single minimal generating family can fail.
- Finitary equational theories characterize natural operations by terms. Extensional equality can erase different evaluation trees and their intermediate work.
- Finite universal relational theories admit exact recognition trees on supplied tuples for quantifier-free requests. That guarantee does not cover invention of new objects or unrestricted proof strategy.

Use these results where their hypotheses apply. State any generic generation bounds and what they exclude. Treat claims about routine effort, transfer, and human automaticity separately from logical soundness and candidate identity.

## Closing deliverable

A mathematical derivation procedure for a stated initial class, with soundness and exact claims about coverage and termination. Demonstrate it on a small R0 instance with generated candidates and a checked composition solving a target. State which synthesis guarantees are proved, where the procedure is only bounded, and what remains open.

## What the next milestone consumes

[R2a](R2a-peer-reversible-moves.md), [R2b](R2b-mastery-dependent-search.md), [R2c](R2c-propositions-vs-skills.md), and [R3](R3-backend-audit-and-reintegration.md) consume the candidate definition, derivation procedure, checked application semantics, and scope guarantees.

## Pass / fail gate

- **Pass:** Candidates and the demonstrated composition follow from admissible R0 data with the claimed proofs. The coverage claim states what search can miss.
- **Fail:** Any candidate or composition depends on a supplied solution plan, or the claimed derivation guarantee exceeds the proved scope.
