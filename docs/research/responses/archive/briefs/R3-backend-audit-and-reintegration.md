# R3. Back-end audit and reintegration

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 2.** Working [R3 audit and reintegration](../construction/R3-backend-audit-and-reintegration.md), [reintegrated prototype](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/reintegrated.py), and [verification audit](../construction/R3-verification-audit.md) are in place (unapproved; ready to re-open S1–S3).

## Inputs

- R0–R2 input, derivation, and trace semantics, including the peer-rewrite, search, and Euclid witnesses.
- [M2 prerequisites and preservation](../../../results/preservation-and-prerequisites.md), [M4 extensions](../construction/results/progressive-and-cross-representation-extensions.md), and the [Unified Completion Theorem and solver](../construction/results/unified-completion-theorem.md).

## Core question and constraints

Which M2–M5 guarantees still hold when candidates and traces come from R0–R2? Audit every settled component against its hypotheses. Retain components only where the new semantics satisfy those hypotheses or a new proof establishes transfer. Replace or exclude components that depend on authored `Production`/`Call` structure.

| Component | Required audit |
| --- | --- |
| (H), (F), $\omega_R r$ | Recheck genuine cover help at the actual predecessor state, whether a full certification warrants compulsory culmination, and what inherited restrictions the pair cost prices. |
| KST agreement | Reprove or delimit state recovery, reachability, and agreement of native preparation sets with ideals of a compulsory order. Test alternative preparations and mastery-dependent traces. |
| M4a-auto, M4a-transfer | Justify scope observables and practiced transition keys with derived events. Check that credited work corresponds to witnessed reuse. |
| M4a-load, M4a-domain | Recheck the fixed automatic reference and overload charge. Prove witness sufficiency for the quantities the new semantics require, including discovery, extrema, and population means. |
| M4b, M4c | Recheck view soundness, preparation credit, and separation or joint optimization under derived routes. |
| M3–M5 exact construction and CP-SAT | Recheck support, budgets, feasible orders, objective, and certificate semantics. Prove faithful encoding and compare exact results on small instances. |

## Closing deliverable

A component-by-component transfer audit with proofs, counterexamples, and scope statements. Provide a reintegrated exact construction and executable prototype on a stated finite class that starts from R0 data, derives R1 candidates, and constructs and independently checks an optimal DAG or certifies infeasibility. Use the R2 witnesses to check covered behaviors and demonstrate any proved exclusions.

## What the next milestone consumes

[S1](S1-scale-and-realism-grade4.md) and [S2](S2-adversarial-domain-boundaries.md) consume the reintegrated pipeline, validation criteria, and scope limits for full testbed runs.

## Pass / fail gate

- **Pass:** Every component has a justified disposition, and independent checks verify the end-to-end guarantee on theory-derived inputs.
- **Fail:** The constructor still needs authored procedures, or any retained constraint, charge, or solver encoding relies on an unproved transfer.
