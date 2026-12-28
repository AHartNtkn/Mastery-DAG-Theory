# R1. Deriving skills from theory

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Layer 0, Step 2 · Index for R1a–R1c.**

## Why start from target problems?

Bare $T$ leaves the public representation and target tasks unspecified. Forward
generate-and-filter up to an arbitrary theory-size cutoff lets that cutoff
determine the candidate inventory without showing which fragments help solve a
target or which shared work earlier mastery makes routine. R1 works backward
from $Q$ using the tentative [R0 input $(T,R,Q)$](../construction/R0-non-cheating-theory-input.md)
and the methods assessed in the [E6 dossier](../construction/E6-deriving-skills-from-theories-and-tasks.md).

## Milestones

1. [R1a. Derived skills and coupled library learning](R1a-derived-skills-and-coupled-library-learning.md)
   is the tentative baseline. From a finite corpus of checked target derivations,
   define reusable partial moves and jointly derive a skill library and its mastery DAG.
2. [R1b. Cold-start derivation discovery and wake–sleep bootstrapping](R1b-cold-start-discovery.md)
   is the active gate. Discover seed derivations from R0 alone and use the learned
   library to expand search reach under the same budget.
3. [R1c. Identifiable complete subdomains and sampling-free synthesis](R1c-identifiable-complete-subdomains.md)
   is an exploratory characterization gated on R1a. Identify fragments that
   admit sampling-free synthesis and establish the scope of the exact guarantees.

[R2a](R2a-peer-reversible-moves.md), [R2b](R2b-mastery-dependent-search.md),
[R2c](R2c-propositions-vs-skills.md), and [R3](R3-backend-audit-and-reintegration.md)
consume the checked skill interface and discovery procedure. R3 can also use
R1c's exact synthesis guarantees on recognized fragments.
