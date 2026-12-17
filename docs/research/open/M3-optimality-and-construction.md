# M3. Optimality criterion, construction algorithm, proof, and prototype

**Milestone goal:** Complete the first end-to-end vertical slice by defining a justified **optimality criterion** over the admissible finite mastery DAGs $\mathcal{F}(\mathcal{S}, \theta, \tau)$ from [M2](M2-skills-prerequisites-and-dag.md), giving an **explicit construction algorithm**, proving its **optimality and scope**, and running a **working prototype on the Grade 4 arithmetic specification**.

## What M3 must deliver

1. **Justified optimality criterion.**
   - Define a formal preference / cost objective $J(G)$ on admissible finite mastery DAGs $G = (V, E) \in \mathcal{F}(\mathcal{S}, \theta, \tau)$.
   - Compare the most plausible practical criteria on actual instances from the M1 class:
     - **Lexicographic size:** minimize $(|V|, |E_{\mathrm{cov}}|)$ (fewest skills, then fewest cover prerequisite edges) subject to M2 admissibility (step learnability $\le \tau$ and target coverage);
     - **Total residual learning effort:** minimize $\sum_{s \in V} E_\theta(s \mid \mathrm{pred}(s))$ (or weighted sum with $|V|$);
     - **Encoding / description length:** minimize total compressed representation length of the skill definitions + cover edges.
   - Justify the primary objective chosen for the construction in terms of the [charter](../charter.md) (compressing the theory while keeping every new skill as easy as possible given its prerequisites), and show where the criteria agree or trade off on concrete instances.

2. **Existence and construction algorithm.**
   - Characterize when $\mathcal{F}(\mathcal{S}, \theta, \tau)$ is nonempty (feasibility conditions on $\mathcal{S}$ and $\tau$) and prove existence of an optimum.
   - Give a concrete, terminating **construction algorithm** that takes any admissible specification $\mathcal{S}$ in the M1 class (and parameters $\theta, \tau$) and outputs an optimal finite mastery DAG $G^*$ (or a provably near-optimal DAG if exact minimization is computationally hard, in which case prove the hardness and approximation guarantee separately).
   - Clearly handle tie-breaking and symmetry (when two optimal DAGs are isomorphic or tied in cost).

3. **End-to-end theorem (within the M1 class).**
   - State and prove a single composed theorem showing that for every specification $\mathcal{S}$ in the stated class satisfying explicit mathematical hypotheses:
     1. The algorithm terminates and outputs a finite mastery DAG $G^* = (V^*, E^*)$;
     2. $G^*$ satisfies every M2 admissibility requirement (acyclicity, foundations, step-wise learnability, target task coverage);
     3. $G^*$ is optimal under the justified objective $J$ among all admissible finite mastery DAGs in $\mathcal{F}(\mathcal{S}, \theta, \tau)$.
   - Explicitly state the scope and limits of the theorem (which assumptions on $\mathcal{S}$, $\theta$, and $\tau$ are required, and what fails outside them).

4. **Working Python prototype & Grade 4 empirical check.**
   - Implement the construction algorithm in Python and run it on the M1 **Grade 4 arithmetic reference specification**.
   - Export and inspect the resulting mastery DAG (vertices, cover edges, foundations, residual efforts at each step, sensitivity to $\tau$).
   - Compare the constructed DAG qualitatively against a realistic hand-crafted reference (such as Math Academy's Grade 4 Math topic progression):
     - Where does the purely mathematical construction recover the same skill granularity and prerequisite structure?
     - Where does it differ—and do the differences reveal a better compression, a genuine modeling gap in M1–M2, or an intentional pedagogical convention outside the theory?

## What counts as done for M3

- A complete proof of the end-to-end optimality and construction theorem on the M1 class in `docs/research/responses/M3-optimality-and-construction.md` (with settled theorems ready to promote into `docs/research/results/`).
- A clean, reproducible Python constructor in `src/mastery_dag/` (run via `scripts/build_grade4_dag.py`) that builds the optimal DAG from the formal Grade 4 arithmetic specification (and the non-Grade-4 test instance from M1) and passes the M2 validator.
- A short diagnostic comparison against a realistic hand-crafted reference (e.g., Math Academy's Grade 4 progression) recording where the formal construction agrees and any modeling lessons for [M4](M4-extensions-and-generalization.md).
