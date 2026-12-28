# R1c. Identifiable complete subdomains and sampling-free synthesis

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative characterization · Layer 0, Step 2c.** Working [R1c characterization](../construction/R1c-identifiable-complete-subdomains.md) and [reconnaissance brief](../construction/R1c-recon.md) are in place (unapproved; exploratory boundary for R3).

## Inputs

Admissible R0 inputs $(T,R,Q)$ and the R1a skill interface and coupled objective. Candidate fragments include convergent representation-level rewriting, as in reduced $F_2$ words, and finite decidable fragments. State the fragment by hypotheses the constructor can recognize or verify from the declarations. [R0 baseline](../construction/R0-non-cheating-theory-input.md) · [Free-group testbed](../construction/R0-non-cheating-theory-input.md#reduced-free-group-words) · [R1a baseline](R1a-derived-skills-and-coupled-library-learning.md)

## Core question

When can the constructor derive a finite library of checked skills directly from a recognized fragment, without sampling target derivations? Where a decision or normalization procedure applies, show how its steps yield guarded, composable skills with checked R0 §2 replay. Test how far exact techniques extend beyond their published domains by identifying the hypotheses each technique uses and proving an extension or exhibiting a concrete obstruction. [R0 §2](../construction/R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) · [E6 completion and equality saturation](../construction/E6-deriving-skills-from-theories-and-tasks.md#4-completion-equality-saturation-and-theory-exploration)

## Closing deliverable

Give a recognizer or a verifiable fragment criterion and a sampling-free synthesis procedure. Prove that synthesis terminates and that an explicit application policy uses the resulting library to construct a checked answer for every admitted target instance in the fragment. Exact R1a library optimality requires a separate proof that the library and its factorization minimize the coupled objective over an explicitly stated search space with declared effort parameters. Specify which guarantees hold and the limits exposed by the transfer test.

## Downstream use

R3 can use the fragment criterion to select an exact synthesis method where it applies and carry forward its proved guarantees. [R3](R3-backend-audit-and-reintegration.md)
