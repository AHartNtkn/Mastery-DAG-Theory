# R2b. Mastery-dependent search

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 1, Step 2.** Working [R2b solution](../construction/R2b-mastery-dependent-search.md) is in place (unapproved; audited by orchestrator, ready for R3 integration).

## Inputs

- The R0 input contract and R1 derived heuristics with checked applicability and effects.
- [E5 §3](../../E5-euclid-zx-and-adversarial-domains.md#3-adversarial-audit-of-m5), including Euclidean proof planning, mixed integration, and Olympiad inequalities.

## Core question and constraints

How does mastering a derived heuristic change which moves or subgoals a learner can reach during solving or prompted practice? Define reachability and effort for prompted and open solving separately. A fixed prompted trace set with mastery-dependent prices cannot express a change in which traces are available. Account for subgoal proposal, matching, selection, and checking whenever they contribute to the required work. Keep the generative mechanism within the R0–R1 boundary.

Separate gains in reachable traces from policies that also discard alternatives. On fixed contexts, retaining all old traces at weakly lower cost suffices for antitonicity of the best-trace price. Trace loss can invalidate it. Specify the required state if certification sets alone cannot determine the search observations.

## Closing deliverable

A mastery-indexed model of reachability and effort for a stated effective class, with hypotheses for finite exploration and any claimed price monotonicity or state recovery. On a fixed prompt and acceptance contract, compare two mastery states and exhibit a changed reachable move or subgoal during prompted search. Report the corresponding open traces separately. Use Euclid, mixed integration, or an Olympiad inequality for the witness and state the scope for the other two domains.

## What the next milestone consumes

[R3](R3-backend-audit-and-reintegration.md) consumes the reachability and cost semantics, required state, and exact conditions for antitonicity, including a counterexample when the conditions fail.

## Pass / fail gate

- **Pass:** The witness changes trace availability, and the proofs or counterexamples establish which readiness guarantees apply.
- **Fail:** The model only reprices a fixed prompted search, assumes monotonicity despite losing essential routes, or supplies the search strategy as domain input.
