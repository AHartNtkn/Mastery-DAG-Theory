# M2. Skills, prerequisites, and faithful mastery DAGs

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Milestone goal:** Using the general specification class $\mathcal{S}$, candidate heuristic family $\mathcal{H}(\mathcal{S})$, and residual-effort model $E_\theta(m \mid M)$ from [M1](M1-specification-and-effort-model.md), formulate the general definitions of **skills**, **skill equality**, **prerequisites**, and **admissible (faithful) mastery DAGs** for the whole class so that [M3](M3-optimality-and-construction.md) can prove an optimality and construction theorem. Concrete instances (such as the Grade 4 arithmetic probe) are used *only* to expose ambiguities and test the general definitions, never as an end in themselves.

**Settled results to build on:** Use the exact preservation test, nested-realization transitivity, finite poset/frontier duality ([preservation-and-prerequisites.md](../../../results/preservation-and-prerequisites.md)), and the compulsory-DAG boundary for disjunctive routes ([modeling-boundaries.md](../../../results/modeling-boundaries.md)).

## What M2 must deliver

1. **Skill qualification and skill equality.**
   - Define when a candidate heuristic $h \in \mathcal{H}(\mathcal{S})$ qualifies as an individual **skill** (e.g., independently usable, learnable under a step effort threshold $\tau$ once its prerequisites are mastered, and contributing genuine effort reduction or task coverage).
   - Define **skill equality** on $\mathcal{H}(\mathcal{S})$:
     - Must distinguish methods with different input/output representations or procedural structure (e.g., comparing fractions via common denominator vs. benchmark $1/2$; expanded form vs. standard algorithm), rather than collapsing by extensional input-output equality alone.
     - Must identify trivial instance variations belonging to one parameterized procedure (e.g., adding $347 + 286$ and $519 + 483$ belong to one multi-digit addition skill, rather than infinitely many per-number skills).

2. **Prerequisite relation and readiness.**
   - Define when skill $a$ is a **prerequisite** of skill $b$ ($a \prec b$) in terms of residual effort $E_\theta(b \mid M)$ and the step-learnability threshold $\tau$:
     - Specifically, characterize how mastering the prerequisites $\mathrm{pred}(b)$ brings the residual effort $E_\theta(b \mid \mathrm{pred}(b))$ within $\tau$, and why each direct prerequisite is needed (not redundant).
   - Resolve the two structural edge cases that arise directly in Grade 4 arithmetic:
     - **Alternative methods for the same task** (e.g., two different strategies for comparing fractions or multiplying two numbers): specify whether each method is its own skill vertex (keeping prerequisites conjunctive on a skill DAG) or when a task allows disjunctive mastery routes.
     - **Composites vs. constituents** (e.g., borrowing across zeros, multi-step word/fraction problems): specify when coordinating mastered sub-skills requires its own skill vertex.
   - Give conditions guaranteeing that $\prec$ is **acyclic** on any admissible skill set $V$.

3. **Admissible (faithful) mastery DAGs.**
   - Define the exact admissibility criteria for a finite DAG $G = (V, E)$ on a specification $\mathcal{S}$ and effort budget $\tau$:
     1. **Acyclicity & finite reachability** from foundational skills (minimal elements of $G$, learnable at $M = \varnothing$ with effort $\le \tau$).
     2. **Step-wise learnability (frontier soundness):** At every attainable mastery state $M$ (downward-closed subset of $V$) and every frontier skill $s \in F(M)$, the residual effort $E_\theta(s \mid M) \le \tau$.
     3. **Target task coverage (faithfulness):** Once all skills in $V$ (or the relevant sub-DAG) are mastered, every target task $q \in \mathcal{Q}$ is solvable by a method whose residual effort given $V$ is within the target fluency bound $\tau_{\mathrm{target}}$ (preserving required representations and canonical forms).
   - State what information the DAG preserves and what it intentionally collapses, and verify equivalence up to transitive reduction (Hasse diagram).

4. **Targeted rival checks (only where the DAG changes).**
   - Compare alternative design choices *only* when they produce genuinely different admissible DAGs on the Grade 4 reference specification (for example: strict cover-edge prerequisites vs. allowing optional helpful precursors; strict single-skill-per-task vs. allowing multiple complementary heuristics for the same task).

## What counts as done for M2

- A concise mathematical specification in `docs/research/responses/M2-skills-prerequisites-and-dag.md` giving unambiguous definitions of skill, skill equality, prerequisite, and admissible finite mastery DAGs over any M1 specification $\mathcal{S}$, together with proofs of frontier monotonicity, finite reachability, order-ideal equivalence, and preservation of target-task coverage.
- A Python validator added to `src/mastery_dag/` (tested by `scripts/verify_m2.py`) that takes an M1 specification $\mathcal{S}$ and any candidate finite DAG $G = (V, E)$ and automatically checks admissibility (acyclicity, foundations, step-wise learnability $E_\theta(s \mid \mathrm{pred}(s)) \le \tau$, and target coverage).
- Clear handoff to [M3](M3-optimality-and-construction.md): M3 receives a well-defined feasible set $\mathcal{F}(\mathcal{S}, \theta, \tau)$ of finite mastery DAGs and an executable admissibility checker.
