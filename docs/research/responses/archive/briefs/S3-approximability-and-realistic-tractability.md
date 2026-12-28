# S3. Approximability and realistic-instance tractability

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Gated investigation.** Deferred until [R0](R0-non-cheating-theory-input.md) through [R3](R3-backend-audit-and-reintegration.md) close and the theory-derived [S1](S1-scale-and-realism-grade4.md) and [S2](S2-adversarial-domain-boundaries.md) testbeds pass.

## Objective

Investigate **approximability** and **realistic-instance tractability** of the unified mastery-DAG optimization problem ([unified-completion-theorem.md](../construction/results/unified-completion-theorem.md)). Exact minimization is NP-hard in the worst case (via Set Cover, M3 Theorem 3), much like the Traveling Salesman Problem—yet on realistic curriculum graphs, near-optimal (or even exact) DAGs may be efficiently computable. Establish both the **worst-case inapproximability boundaries** and the **positive structural conditions** under which efficient exact or provably near-optimal construction exists.

## Inputs

- Settled M3/M5 complexity results ([unified-completion-theorem.md](../construction/results/unified-completion-theorem.md)) and realistic structural statistics observed on the full Grade 4 graph in [S1](S1-scale-and-realism-grade4.md) and non-arithmetic domains in [S2](S2-adversarial-domain-boundaries.md) (cue-support sizes $|B_q|$, help-graph in-degrees $|A_s^+|$, component treewidth, cycle sizes, and MIP/CP-SAT integrality gaps).

## Required deliverables

1. **Worst-case approximability & feasibility barriers (`docs/research/responses/S3-approximability-and-realistic-tractability.md`):**
   - Prove the exact worst-case inapproximability bounds on $J_\omega$ inherited from Set Cover (e.g., $(1-o(1))\ln|\mathcal{Q}|$-inapproximability of vertex minimization unless $\mathrm{P}=\mathrm{NP}$) and analyze whether positive cue-fan ($\lambda > 0$) or step-budget constraints make even **finding a feasible admissible DAG** NP-hard (blocking any finite multiplicative approximation ratio in the general worst case!).
2. **Realistic-instance tractability theorems (positive results):**
   - Identify structural parameters typical of real mastery domains (as measured in S1 and S2)—such as bounded task cue-support $|B_q| \le k$, bounded help in-degree $|A_s^+| \le d$, acyclic or bounded-SCC help graphs, and bounded treewidth / sparse inter-module coupling of the combined task-and-help hypergraph—and prove:
     - **FPT / polynomial-time exact algorithms** under bounded structural parameters, and/or
     - **Approximation guarantees** (e.g., $O(\log \Delta)$ greedy/primal-dual or LP-rounding / $(1+\varepsilon)$ PTAS on bounded-coupling / $\lambda=0$ subclasses),
     - Explicit characterization of when the MILP / CP-SAT formulation from S1 has tight LP relaxations vs. bad integrality gaps.
3. **Empirical benchmark (`scripts/verify_s3.py`):**
   - Benchmark our exact solver, MILP/CP-SAT relaxation, and provable approximation/local-search heuristics on the S1 Grade 4 instance, S2 instances, and synthetic hard vs. realistic instances—reporting exact optimality gaps and wall-clock scaling.

## Completion criterion

S3 closes when worst-case inapproximability limits, realistic-structure tractability/approximation theorems, and empirical optimality-gap benchmarks on S1–S2 graphs are proved, verified by `scripts/verify_s3.py`, and consolidated into `docs/research/results/`.
