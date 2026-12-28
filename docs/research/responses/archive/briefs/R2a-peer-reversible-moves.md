# R2a. Peer-level reversible moves

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 1, Step 1.** Working [R2a solution](../construction/R2a-peer-reversible-moves.md) is in place (unapproved; audited by orchestrator, ready for R3 integration).

## Inputs

- The R0 input contract and R1 heuristic identity and application semantics.
- [E5 §§2–3](../../E5-euclid-zx-and-adversarial-domains.md#2-zx-calculus), especially ZX spider fusion/unfusion, bialgebra and its reverse, and two-way trigonometric and algebraic identities.

## Core question and constraints

How can derived peer-level heuristics support reversible, cyclic solving while a mastery DAG expresses only justified preparation? Both directions of a rule must be available wherever their own guards and matching conditions permit. Preserve meaningful expansion steps as well as contractions. State the observation and matching interface, and account for the work of finding matches and choosing parameters.

Keep a direction's identity tied to its operational contract. An exploration bound may restrict a run, but must never create one certification per fuel value. Reciprocal applications cannot be modeled by imposing a descending `Call` hierarchy between peers. A cycle of legal rewrites does not establish a cycle of compulsory learning prerequisites.

## Closing deliverable

A transition and skill identity model for reversible moves with a soundness and finite-exploration guarantee on a stated class. Give a small checked ZX instance, with declared phases and scalar convention, that exhibits both directions of fusion and bialgebra, including a growth step. Show how the model also covers a guarded two-way trigonometric or algebraic rewrite. Specify exactly what the exploration bound preserves.

## What the next milestone consumes

[R3](R3-backend-audit-and-reintegration.md) consumes the peer-transition model, skill identity rule, and bounded trace guarantees for auditing readiness, transfer, and optimization.

## Pass / fail gate

- **Pass:** The checked traces preserve both directions, and changing the exploration budget leaves the identity of a move common to both runs intact. Every claimed learning dependency has an independent readiness justification.
- **Fail:** The model loses a legal direction in its declared search scope, requires a rank decrease between peers, creates fuel-indexed skills, or infers a compulsory order from rewrite adjacency.
