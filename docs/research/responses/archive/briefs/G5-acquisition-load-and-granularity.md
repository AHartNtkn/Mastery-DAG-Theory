# G5. Domain-Agnostic Acquisition-Load Scaling and Stage Granularity

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone G5 — Problem 2 from the `G3` full Grade 4 DAG audit; data-collection phase prior to unified design decision).

## Objective failures observed in `G3` and `G4`

In the 58-skill Grade 4 benchmark ([G3](../construction/G3-apex-grade4-vs-math-academy.md), [G4](../construction/G4-reuse-duplication-and-identity.md)), using `A1`'s linear tick-sum acquisition load (`N_s(M) <= H`) across skills spanning four orders of magnitude in execution ticks (from ~40 ticks to ~100,000+ ticks) caused three concrete, objective failures:

1. **Beginner-stage collapse on foundational skills:** Setting `H = 450` (high enough so deep nested loops remained feasible) allowed `Whole-number addition` (load `352`), `Whole-number subtraction` (`241`), `Compare` (`191`), and `Round to tens` (`179`) to be absorbed cold in a single jump with zero beginner-to-advanced progression, yielding only `63` stages (`15` progressive) across `58` tasks.
2. **Cold bypass of foundational prerequisites:** `G4` measured that `Multiplication` calling `Addition` drops peak load from `386` down to `176` (or `55, 46` with one progressive tier), yet at `H = 450` the standalone inline version (`386 <= 450`) squeezed through cold and won on execution ticks—erasing `Addition → Multiplication` and `Subtraction → Division/Remainder`.
3. **Linear repetition penalty on loops vs. awkward multi-predicate splits:** Under linear `eta * ticks` familiarity, repeating an already-familiar loop body `100` times inflates acquisition load `10×` more than repeating it `10` times, forcing tight ceilings to either go infeasible on iterative tasks or split them into artificial multi-predicate stages (e.g., `Primes up to`'s 15-predicate stage).

## Non-negotiable constraints

- **Strictly domain-agnostic:** ZERO Grade-4-specific rules, thresholds, or task assumptions. Every rival load definition must be formulated purely over general `(C1, C2, A1)` executions and scopes.
- **Test genuinely distinct rival designs and expose failure modes:** Compare 4–5 distinct domain-agnostic designs side by side. Actively try to **break** each design with concrete adversarial counterexamples (e.g., collapsing multi-digit progression into one stage, or making brute-force loops look cognitively free).
- **Plain, clear prose:** Present curriculum consequences in plain terms (skills, prerequisites, beginner-to-advanced tiers, load, feasibility)—avoid obscure internal jargon.
- **Data collection only (no repo code changes):** Do NOT edit `src/` or `scripts/`. Keep all experiments in `/tmp/`, use `relative_gap = 1%` stopping (never chase `0.00%` proofs), and stay strictly under `4 GiB` RSS.

## Inputs

- [G3 Grade 4 DAG Benchmark](../construction/G3-apex-grade4-vs-math-academy.md)
- [G4 Reuse & Identity Study](../construction/G4-reuse-duplication-and-identity.md)
- [A1 Rev 2](../construction/A1-apex-unified-mastery-dag.md), [M4a Load/Transfer](../construction/M4a-transfer-parameterized-and-coordination.md)
- Current production code in `src/mastery_dag/apex/` and `scripts/run_apex_grade4_full.py`.

## Required deliverables

Write a concise, evidence-backed comparative report at `docs/research/responses/G5-acquisition-load-and-granularity.md` with reproducible `/tmp` scripts delivering:

1. **Measured Scale Anatomy Across the 58-Skill Corpus:**
   - Measure the exact distribution of cold ticks, distinct keys/transitions/probes, loop repetitions, and call-covered vs. uncovered ticks across the 58-skill `G3` corpus (identifying which tasks are short vs. loop-heavy and exactly what hits `H` as `H` tightens from `450` down to `250`, `190`, `150`, `100`).
2. **Comparison of 4–5 Distinct Domain-Agnostic Acquisition-Load Designs:**
   - Evaluate genuinely distinct domain-agnostic formulations, such as:
     * **Design L0 (Baseline `A1` linear tick-sum at tighter `H` and varied learning-vs-execution price balance):** Establish what parameter scaling alone can and cannot achieve (exact infeasibility cliff vs. beginner-tier emergence vs. `Addition → Multiplication` / `Subtraction → Division` emergence).
     * **Design L1 (Distinct-key / type-level acquisition load):** Count each *distinct* uncovered execution key / probe cell once per assessment (or per stage) with novelty `1` vs. familiarity `eta`, separating learning novelty from repeated loop iterations. Stress-test rigorously: does this collapse multi-digit progression or hide loop complexity?
     * **Design L2 (Sublinear / logarithmic repetition weight):** First visit to an uncovered key costs `1` (or `eta` if familiar), while `m` repeated visits to the same key within an assessment add sublinear cognitive load (e.g., `1 + c * floor(log2(m))` or `eta * (1 + floor(log2(m)))`), preserving sensitivity to scale growth (1-digit vs. 3-digit vs. 6-digit!) without blowing up linearly on 100-iteration loops!
     * **Design L3 (Two-factor acquisition load: distinct novel steps + bounded working-state / peak complexity, OR normalized per-iteration / call-amortized load):** Test whether separating novel rule acquisition from execution scale gives coherent beginner-to-advanced tiers across both short and long tasks.
     * Include any cleaner mathematically principled rival if Astra discovers a sharper formulation!
3. **Empirical Side-by-Side Results on Grade 4 AND a Non-Arithmetic Control Domain:**
   - Run EVERY rival design in `/tmp` on:
     * The `G3` 58-skill Grade 4 benchmark (`relative_gap = 1%`, `< 4 GiB` RSS, every winning curriculum independently checked with `solver.verify()` — and also inspect how each design interacts with `G4`'s structural-agreement starting curriculum!), AND
     * A clean **non-arithmetic control domain** containing BOTH short direct symbolic/graph tasks AND long iterative loops spanning 3+ orders of magnitude in tick count!
   - Present a side-by-side table showing for EVERY design: feasibility, total stages, progressive stages (specifically checking `Addition`, `Subtraction`, `Compare`, `Rounding`, `Multiplication`, `Division`, `Divisors`, `Primes up to`), stage-predicate cleanliness, whether `Addition → Multiplication` and `Subtraction → Division/Remainder` connect naturally, isolates, real execution ticks & storage bits, and concrete counterexamples / failure modes on both domains.
