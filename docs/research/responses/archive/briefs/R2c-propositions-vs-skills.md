# R2c. Propositions, tasks, and skills

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Layer 1, Step 3.** Working [R2c solution](../construction/R2c-propositions-vs-skills.md) is in place (unapproved; audited by orchestrator, ready for R3 integration).

## Inputs

- The R0 input contract and R1 heuristic derivation.
- [E5 §1](../../E5-euclid-zx-and-adversarial-domains.md#1-constructive-euclidean-geometry), including Euclid Book I construction contracts, alternative midpoint routes, and the citation graph as comparison evidence.

## Core question and constraints

What distinguishes a mathematical proposition, a task, and an operational skill? A proposition expresses a claim. A task specifies represented givens and acceptable proofs or constructions. A skill is a derived heuristic that can be applied under observable conditions. Formalize their relations so one goal may admit multiple routes and one heuristic may contribute to multiple goals.

Give the constructor geometric axioms and rules, a representation, and goal contracts. Keep textbook proof scripts, proposition order, and citation edges outside the derivation input. Check incidence, existence, betweenness, and side conditions where they matter. A citation describes a dependency in a particular proof. A compulsory mastery prerequisite requires a readiness argument.

## Closing deliverable

Formal definitions and a checked Euclid Book I slice with at least two goals and competing derived routes for a common goal. For example, test I.10 segment bisection with an angle-bisector route and a two-circle route when the declared compass interface permits it. Show that citing I.9 in one route does not by itself force angle bisection as a prerequisite, and demonstrate shared heuristic use across tasks.

## What the next milestone consumes

[R3](R3-backend-audit-and-reintegration.md) consumes the proposition/task/skill distinctions and Euclid witnesses for auditing vertex identity, preparation, and compulsory edges.

## Pass / fail gate

- **Pass:** The slice is derived from admissible R0 data, its routes satisfy the same target contract, and any claimed mastery dependency has a readiness justification independent of textbook citations.
- **Fail:** Proposition identifiers or citations determine the skill inventory or edges, or valid competing methods are collapsed solely because they prove the same proposition.
