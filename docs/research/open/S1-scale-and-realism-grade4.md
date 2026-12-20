# S1. Scale and realism stress-test: Full Grade 4 mathematics

**Active stress-test gate (paused pending `M4a-auto` automatic difficulty-class discovery).** Do **not** proceed to [S2](S2-adversarial-domain-boundaries.md) or [S3](S3-approximability-and-realistic-tractability.md) until S1 either passes cleanly or diagnoses and resolves any structural failure it uncovers.

## Objective

Stress-test the [Unified Completion Theorem](../results/unified-completion-theorem.md) (M1–M5 + automatic difficulty-class discovery `M4a-auto`) at realistic curriculum scale by encoding the **symbolic/non-visual mathematical core of Grade 4 mathematics** (matching the non-visual, non-verbal scope of Math Academy's *4th Grade Math* course, cataloged in `E3-grade4-math-academy-syllabus.md`) in the unified schema—with **zero hardcoded skill partitions, zero hand-authored difficulty classes $\mathcal{D}_h$, and zero hardcoded prerequisite edges**—optimizing it (using an off-the-shelf combinatorial solver such as OR-Tools CP-SAT or SciPy HiGHS MILP where exact exponential enumeration does not scale), and auditing whether the constructed mastery DAG actually looks reasonable compared to Math Academy's real-world progression.

**Scope boundaries (per project lead):**
- **Out of scope (excluded honestly):** Verbal story-problem / natural-language modeling (~14 topics) is not part of a mathematical theory.
- **Deferred to [F1](F1-automatic-visual-representation-generation.md):** Visual/diagrammatic representations and visual-bridge credits are excluded from the S1 Grade 4 comparison so we are not hardcoding visual pedagogy before automatic visual generation is researched. Compare against the symbolic/non-visual core of E3 cleanly.

**Core question:** This is *not* primarily a test of algorithmic speed (an exact MIP/CP-SAT or provably near-optimal solution is fine). It is a **structural realism test**: once we pose a full-grade domain honestly in our formalism and optimize it, do we get a reasonable ~100+ skill mastery DAG, or does the formalism grossly under-split, grossly over-split, or miss entire structural categories of real skills?

## Inputs

- Settled M1–M5 framework: [representational-move-slice.md](../results/representational-move-slice.md), [progressive-and-cross-representation-extensions.md](../results/progressive-and-cross-representation-extensions.md), [unified-completion-theorem.md](../results/unified-completion-theorem.md), and `src/mastery_dag/`.
- Empirical reference syllabus: `docs/research/responses/E3-grade4-math-academy-syllabus.md` (complete verified Math Academy *4th Grade Math* unit and topic breakdown).

## Required deliverables

1. **Full-scope Grade 4 specification (`src/mastery_dag/probes/grade4_full.py`):**
   - Encode the symbolic/non-visual mathematical domain of Grade 4 mathematics (place value, multi-digit arithmetic, factors/multiples/patterns, fractions & mixed numbers, decimals, measurement/unit conversions, and symbolic 2D geometry/angles/perimeter/area) strictly via $\mathcal{T}, \mathcal{R}, \mathcal{Q}$—with **zero** hardcoded lesson names, **zero** hand-authored difficulty classes $\mathcal{D}_h$ (using `M4a-auto` automatic discovery instead), and **zero** hardcoded prerequisite edges.
   - Explicitly exclude verbal story-problem modeling (out of scope) and visual/diagrammatic representations (deferred to [F1](F1-automatic-visual-representation-generation.md)) rather than faking or hardcoding them.
2. **Scalable solver integration (`src/mastery_dag/solver_mip.py` or equivalent):**
   - Formulate the unified M5 optimization problem over 100+ scoped skills cleanly for an off-the-shelf solver (OR-Tools CP-SAT / SciPy HiGHS MILP) and verify exact agreement with `construct_optimal_unified_dag` on the existing small M3–M5 benchmarks before running on full Grade 4.
3. **Quantitative & qualitative realism audit (`docs/research/responses/S1-scale-and-realism-grade4.md` + `scripts/verify_s1.py`):**
   - Report the constructed DAG's skill count, cover count, depth, connected structure, automatically discovered progressive splits, and augmenting heuristics across representative weight regimes.
   - Compare unit-by-unit against the symbolic/non-visual core of Math Academy's *4th Grade Math* (`E3`), classifying every major discrepancy honestly as:
     - **(a)** justifiable compression / granularity parameter difference,
     - **(b)** genuine blind spot or structural failure in M1–M5 / `M4a-auto` requiring revision before S2, or
     - **(c)** genuinely non-mathematical / external pedagogical convention.

## Pass / fail gate

- **Pass:** The constructed full Grade 4 DAG is structurally reasonable, verified admissible by `validate_unified_dag`, and every major divergence from Math Academy is cleanly explained without exposing an unresolved structural flaw in M1–M5. Proceed to [S2](S2-adversarial-domain-boundaries.md).
- **Fail (stop & fix):** The formalism cannot reasonably represent major mathematical parts of Grade 4, or optimization collapses/explodes into a manifestly broken curriculum DAG. Stop here, report the failure mechanism to the project lead, and revise the theory before moving on.
