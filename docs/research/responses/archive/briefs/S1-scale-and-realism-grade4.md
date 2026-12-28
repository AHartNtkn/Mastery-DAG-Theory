# S1. Scale and realism stress-test: Full Grade 4 mathematics

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Front-end scope caveat.** The finite symbolic Grade 4 run passed only relative to M1–M5's hand-authored `Production`/`Call` input. [grade4_full.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py) hand-factored 90 procedures and their `Call` links. The [S1 audit](../construction/S1-scale-and-realism-grade4.md) validated the back-end optimizer and certification scoping on that input. It did not derive Grade 4's skills or their decomposition from raw arithmetic axioms.

**Status.** The theory-derived Grade 4 run is gated on [R0](R0-non-cheating-theory-input.md) through [R3](R3-backend-audit-and-reintegration.md).

## Objective

Stress-test the R3 construction at curriculum scale on the **symbolic, non-visual mathematical core of Grade 4**. Derive and optimize a DAG from the arithmetic theory, representation, and target tasks, then compare it with the progression in Math Academy's *4th Grade Math* course.

**Scope boundaries (per project lead):**
- **Out of scope (excluded honestly):** Verbal story-problem / natural-language modeling (~14 topics) is not part of a mathematical theory.
- **Deferred to [F1](F1-automatic-visual-representation-generation.md):** Visual/diagrammatic representations and visual-bridge credits are excluded from the S1 Grade 4 comparison so we are not hardcoding visual pedagogy before automatic visual generation is researched. Compare against the symbolic/non-visual core of E3 cleanly.

**Core question:** This is *not* primarily a test of algorithmic speed (an exact MIP/CP-SAT or provably near-optimal solution is fine). It is a **structural realism test**: once we pose a full-grade domain honestly in our formalism and optimize it, do we get a reasonable ~100+ skill mastery DAG, or does the formalism grossly under-split, grossly over-split, or miss entire structural categories of real skills?

## Inputs

- The R0 input specification and R3 construction. Use the [M1–M5 Grade 4 audit](../construction/S1-scale-and-realism-grade4.md) as a procedural benchmark.
- The [E3 reference syllabus](../../E3-grade4-math-academy-syllabus.md) gives the Math Academy *4th Grade Math* unit and topic breakdown.

## Required deliverables

1. **Full-scope R0 Grade 4 specification:**
   - Encode place value, multi-digit arithmetic, factors/multiples/patterns, fractions and mixed numbers, decimals, measurement and unit conversions, and symbolic 2D geometry. Supply no procedures, `Call` trees, curriculum lesson names, skill partitions, difficulty classes, or prerequisite edges.
   - Explicitly exclude verbal story-problem modeling (out of scope) and visual/diagrammatic representations (deferred to [F1](F1-automatic-visual-representation-generation.md)) rather than faking or hardcoding them.
2. **Scalable solver integration (`src/mastery_dag/solver_mip.py` or equivalent):**
   - Use the R3 optimizer on the derived Grade 4 candidates. Verify exact solver agreement with the R3 reference constructor on small theory-derived benchmarks before the full run.
3. **Quantitative & qualitative realism audit (`docs/research/responses/S1-scale-and-realism-grade4.md` + `scripts/verify_s1.py`):**
   - Report the constructed DAG's skill count, cover count, depth, connected structure, automatically discovered progressive splits, and augmenting heuristics across representative weight regimes.
   - Compare unit-by-unit against the symbolic/non-visual core of Math Academy's *4th Grade Math* (`E3`), classifying every major discrepancy honestly as:
     - **(a)** justifiable compression / granularity parameter difference,
     - **(b)** genuine blind spot or structural failure in the R3 construction requiring revision before S1 can pass, or
     - **(c)** genuinely non-mathematical / external pedagogical convention.

## Pass / fail gate

- **Pass:** The full Grade 4 DAG is derived from admissible R0 data, passes independent R3 admissibility checks, and has no major divergence from Math Academy that exposes an unresolved structural flaw. Its results are inputs to [S3](S3-approximability-and-realistic-tractability.md) once [S2](S2-adversarial-domain-boundaries.md) also passes.
- **Fail (stop & fix):** The formalism cannot reasonably represent major mathematical parts of Grade 4, or optimization collapses/explodes into a manifestly broken curriculum DAG. Stop here, report the failure mechanism to the project lead, and revise the theory before moving on.
