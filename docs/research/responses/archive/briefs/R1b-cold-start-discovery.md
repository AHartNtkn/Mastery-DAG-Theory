# R1b. Cold-start derivation discovery and wake–sleep bootstrapping

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 0, Step 2b.** Working [tentative R1b solution](../construction/R1b-cold-start-discovery.md), [production prototype](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01), and [empirical report](../construction/R1b-empirical-report.md) are in place (unapproved; subject to revision if downstream gates expose defects).

## Inputs

The entire domain input is the bare R0 triple $(T,R,Q)$. Start with an empty corpus and library. Declare instance selection or generation, search policy, and budget as constructor parameters. Use the fixed R0 actions for discovery and the R1a procedure for extraction and compression. [R0 baseline](../construction/R0-non-cheating-theory-input.md) · [R1a baseline](R1a-derived-skills-and-coupled-library-learning.md)

## Core question

Can target-directed search generate or select instances of requests in $Q$ and find derivations with reusable partial work? Use public representation access and explicit inference. Exclude supplied solution routes, admission or success verdict queries, naive unary `1 + 1 + … + 1` proofs, and brute-force enumeration of the term or proof space. In each wake phase, search for derivations using the current library alongside primitive moves. In each sleep phase, run R1a on the accumulated checked derivations and use the resulting library to guide the next search. [R0 §2](../construction/R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) · [E6 library learning](../construction/E6-deriving-skills-from-theories-and-tasks.md#2-library-learning-and-abstraction)

## Closing deliverable

Give a runnable constructor for a stated class. Exhibit seeds it discovers from scratch and a harder instance outside the seed corpus that it solves using extracted skills, with replayable R0 derivations throughout. Compare against primitive-only search on the same targets under the same search budget. Demonstrate increased reach and report the budget accounting, seed and later coverage, representation access, guard and choice work, extraction cost, and search limits.

## Downstream use

R1a receives the checked corpus. R2b uses the search procedure and reach comparison to study mastery-dependent search. R3 uses the resulting library and replayable derivations to audit the integrated constructor. [R1a](R1a-derived-skills-and-coupled-library-learning.md) · [R2b](R2b-mastery-dependent-search.md) · [R3](R3-backend-audit-and-reintegration.md)
