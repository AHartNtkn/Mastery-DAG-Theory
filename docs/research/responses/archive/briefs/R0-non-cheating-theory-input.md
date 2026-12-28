# R0. Non-cheating theory input

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 0, Step 1.** Working [tentative R0 solution](../construction/R0-non-cheating-theory-input.md) and [multi-domain verification audit](../construction/R0-domain-stress-test.md) are in place to build [R1](R1-deriving-skills-from-theory.md) on (subject to revision if R1-R3 expose defects).

## Inputs

- [Research charter](../../../charter.md) and [completion standard](../../../completion.md).
- [Modeling boundaries](../../../results/modeling-boundaries.md), [derived candidates and generators](../construction/results/derived-candidates-and-generators.md), and [E5 adversarial dossier](../../E5-euclid-zx-and-adversarial-domains.md).
- The [M1–M5 input model](../construction/results/unified-completion-theorem.md#2-unified-input-and-effort-m5) and its [`Presentation` and `Production` declarations](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/spec.py).

## Core question and constraints

What is the smallest formal input that lets a constructor derive skills and prerequisites from a theory? M1–M5 accepts hand-authored `Production` bodies with `For`, `While`, `If`, and `Call`. Those bodies can supply both the candidate skill inventory and its prerequisite call structure in advance. The charter requires the theory to supply the grounds for both.

Specify exactly three components:

- **Theory:** the signature and the mathematical axioms, laws, or inference/rewrite rules.
- **Representation/Format:** typed notation, decoding, and the interface for accessing represented data and applying the theory's individual rules.
- **Target Tasks:** givens, admissible instances, requested outputs, and acceptance relations or certificate contracts.

Skills are outputs. Allow zero hand-authored composite procedures, imperative control flow, subroutines, or `Call` trees. Enforce the boundary by what each declaration exposes. A reader, primitive, derived lemma, or checker must not act as an opaque solver, supply a worked route, or conceal a decomposition. Keep effort and optimizer parameters outside the theory input.

## Closing deliverable

A formal signature and admissibility conditions for a stated initial theory class, with accepted and rejected examples. Include a small arithmetic task whose represented givens and correct outputs are specified independently of any worked method. Show how the admissibility conditions exclude the same task's authored method, including when it is hidden behind an interface declaration.

## What the next milestone consumes

[R1](R1-deriving-skills-from-theory.md) consumes the formal input, its semantics, and admissibility conditions as the entire source of domain-specific derivation data.

## Pass / fail gate

- **Pass:** The initial task is fully specified, and the input rules exclude authored skills and decomposition even through opaque declarations.
- **Fail:** A candidate, route, or inter-skill dependency can enter through a permitted field, or a target cannot be specified without supplying its solution.
