# M3. Optimality criterion, construction algorithm, proof, and prototype

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Milestone goal:** Complete the first vertical slice of the **general theory** by defining a justified **optimality criterion** over the admissible finite mastery DAGs $\mathcal{F}(\mathcal{S}, \theta, \tau)$ from [M2](M2-skills-prerequisites-and-dag.md), giving a **general construction algorithm**, and proving its **optimality, complexity, and scope** over the M1 class. Running the constructor on concrete probes (Grade 4 arithmetic and control instances) serves strictly to test, falsify, and clarify the general theorem—never to build a subject-specific DAG for its own sake.

## What M3 must deliver

1. **Justified optimality criterion.**
   - Define a formal preference / cost objective $J(G)$ on admissible finite mastery DAGs $G = (V, E) \in \mathcal{F}(\mathcal{S}, \theta, \tau)$.
   - Compare the most plausible practical criteria on the M1 class:
     - **Lexicographic size:** minimize $(|V|, |E_{\mathrm{cov}}|)$ (fewest skills, then fewest cover prerequisite edges) subject to M2 admissibility (step learnability $\le \tau$ and target coverage);
     - **Total residual learning effort:** minimize $\sum_{s \in V} E_\theta(s \mid \mathrm{pred}(s))$ (or weighted sum with $|V|$);
     - **Encoding / description length:** minimize total compressed representation length of the skill definitions + cover edges.
   - Justify the primary objective chosen for the construction in terms of the [charter](../../../charter.md) (compressing the theory while keeping every new skill as easy as possible given its prerequisites), and characterize structurally when the criteria agree or trade off.

2. **Existence and general construction algorithm.**
   - Characterize in general terms when $\mathcal{F}(\mathcal{S}, \theta, \tau)$ is nonempty (feasibility conditions on $\mathcal{S}$ and $\tau$) and prove existence of an optimum.
   - Give a concrete, terminating **general construction algorithm** that takes any admissible specification $\mathcal{S}$ in the M1 class (and parameters $\theta, \tau$) and outputs an optimal finite mastery DAG $G^*$ (or a provably near-optimal DAG if exact minimization is computationally hard, in which case prove the hardness and approximation guarantee separately).
   - Clearly handle tie-breaking and symmetry (when two optimal DAGs are isomorphic or tied in cost).

3. **End-to-end theorem (within the M1 class).**
   - State and prove a single composed theorem showing that for every specification $\mathcal{S}$ in the stated class satisfying explicit mathematical hypotheses:
     1. The algorithm terminates and outputs a finite mastery DAG $G^* = (V^*, E^*)$;
     2. $G^*$ satisfies every M2 admissibility requirement (acyclicity, foundations, step-wise learnability, target task coverage);
     3. $G^*$ is optimal under the justified objective $J$ among all admissible finite mastery DAGs in $\mathcal{F}(\mathcal{S}, \theta, \tau)$.
   - Explicitly state the scope and limits of the theorem (which structural hypotheses on $\mathcal{S}$, $\theta$, and $\tau$ are required, and what fails outside them).

4. **Diagnostic prototype & theoretical audit.**
   - Implement the general construction algorithm in `src/mastery_dag/` and run it unmodified on both the Grade 4 arithmetic probe and the non-Grade-4 control specification from M1.
   - Use qualitative comparison against a realistic hand-crafted reference (such as Math Academy's Grade 4 progression) strictly as a **diagnostic on the general theory**: every discrepancy must be classified as (a) a genuine compression improvement by the theory, (b) a missing general structural ingredient in M1–M2 (to be formulated in general terms, not patched for arithmetic), or (c) an external pedagogical convention outside the theory.

## What counts as done for M3

- A complete proof of the end-to-end optimality and construction theorem on the M1 class in `docs/research/responses/M3-optimality-and-construction.md` (with settled theorems ready to promote into `docs/research/results/`).
- A clean, reproducible Python constructor in `src/mastery_dag/` (verified via `scripts/verify_m3.py`) that runs unmodified on both the Grade 4 probe and the non-Grade-4 control instance and passes the M2 validator.
- A short diagnostic audit extracting the **general theoretical lessons** for [M4](M4-extensions-and-generalization.md) from where the constructed DAG agrees with or diverges from hand-crafted curricula.
