# A3. Scalable Exact CP-SAT Encoding for the Apex Mastery DAG Constructor

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone A3 — directly unblocks full 8-regime 31-family validation and scaling to ~102 symbolic Grade 4 topics).

## Problem statement & measured bottleneck

Milestone A2 ([A2-apex-grade4-31-audit.md](../construction/A2-apex-grade4-31-audit.md)) proved that the unified Apex formalism ([A1 Rev 2](../construction/A1-apex-unified-mastery-dag.md)) produces genuinely reasonable, connected, depth-6 Grade 4 Mastery DAGs without hints (`29–31` vertices, `26/30` in one connected component, automatic progressive stages, native `Add -> Mul -> Hours/Metres`, `Sub -> Order`, `Sub -> Prime`, derived head merges).

However, the current exact CP-SAT encoding in [solver.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/solver.py) hits a **hard scaling wall at only 30 families**, making expansion to ~102 symbolic Grade 4 topics infeasible:

- **Exact phase profile on Balanced N=100 compulsory (`311` potential scope labels, `37` full heads, `225` surviving proper stages):**
  - `_installation` + `_stages` + `_histograms` + `_prune`: `330` vars, `436` constraints (`12.7 s`)
  - **`_order`**: explodes to **`81,924` vars, `307,752` constraints** (`+81,594` vars, `+307,316` cons) from only `5,463` cover vars and `5,990` order vars — driven by ~`70,000+` cubic path-witness variables `witness = order[u, j] AND cover[j, s]`!
  - **`_rehearsal`**: adds another **`+34,280` vars, `+160,093` constraints** (reaching `116,204` vars, `467,845` constraints) due to reifying `(held & guard)` / `(key_hit & ~coverage)` across `225` surviving proper stages (e.g., `lcm` has `73` incoming donors, `hr_to_min` and `m_to_cm` have `50` each, `exact_divide` has `36`, `prime100` retains `16` proper stages from its losing `C3b/inverse` rival).
- **Measured solver wall times at 30 families (OR-Tools CP-SAT 9.8):**
  - Balanced N=100 compulsory: `341 s` (`105 s` compile, `233 s` solve)
  - Balanced N=120 compulsory: `1,671 s` (`136 s` compile, `1,529 s` solve)
  - High shortcut exposure N=100 compulsory: `626 s` (`141 s` compile, `482 s` solve)
  - All 4 **faithful** regimes and **low-`λ` scaffolding** failed to close `0.02%–1.4%` proof gaps even after `2,400–3,600 s`!

## Objective

Redesign the **exact** CP-SAT formulation (and any exact structural/decomposition reductions preserving `A1` Rev 2's exact admissible set and exact rational objective $J$ — zero cheating, zero heuristic approximations!) so that:

1. **Order/cover encoding eliminates the `70,000+` cubic witness-variable explosion** (e.g., lazy reachability/transitivity/cover-reduction separation, poset-only formulation without redundant upfront cover-witness triples, or equivalent provably exact $O(h^2)$ / sparse representation).
2. **Rehearsal & donor-class encoding eliminates the `+34,280` variable / `+160,093` constraint bloat and tightens the LP relaxation** (e.g., eliminating weak big-M `load >= row - total*(2 - live - selected)`, exact schedule-level dominance / lower-bound pruning of losing rivals like `C3b/inverse` at N=100 or non-beneficial cross-head proper-stage donors, factoring shared donor-class disjunctions, and exploiting the fact that a proper stage `s` of head `u` is dominated on downstream targets whenever full head `F_u` is mandatory!).
3. **Faithful mode & low-`λ` scaffolding close their `0.02%–1.4%` proof gaps cleanly and rapidly** (e.g., stronger valid inequalities / cuts for faithful avoiding-ideal obstructions such as the `Batch_small` Prime/Sub incomparable-donor diamond, symmetry breaking among equal-cost proper stages, or exact decomposition between schedule selection and order/stage selection).
4. **Target performance bar:**
   - All **8 regimes** of the 31-family Grade 4 test (`Balanced N=100`, `Balanced N=120`, `Shortcut N=100`, `Scaffolding N=100`, BOTH compulsory AND faithful) solve to **proven exact optimality** (verified by `apex.solver.verify()`) in **seconds (target <= 10–30 s per regime, not 5–60 minutes!)**.
   - Demonstrates clean scaling headroom for **~102 symbolic Grade 4 topics** (`~3.4×` larger curriculum).

## Inputs

- [A1-apex-unified-mastery-dag.md](../construction/A1-apex-unified-mastery-dag.md)
- [A2-apex-grade4-31-audit.md](../construction/A2-apex-grade4-31-audit.md)
- [src/mastery_dag/apex/solver.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/solver.py)
- [src/mastery_dag/apex/practice.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/practice.py)
- [scripts/run_apex_grade4_31.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_31.py)
- [scripts/verify_apex.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_apex.py)

## Required deliverables

Write a concise, rigorous, self-contained mathematical & algorithmic specification at `docs/research/responses/A3-scalable-apex-cpsat-encoding.md` delivering:

1. **Exact reformulation theorems (with complete proofs of equivalence to `A1` Rev 2):**
   - Exact elimination of cubic path-witness variables in `_order` (proving exactness of the lazy/compact encoding in both compulsory and faithful modes).
   - Exact tightening of `_rehearsal` (eliminating weak big-M slack, compressing/sharing donor-class terms, exact dominance/symmetry reductions on proper stages and cross-head donors, and exact schedule-block dominance / Benders-style or valid-inequality lower bounds).
   - Exact faithful-mode cuts (exploiting `_native_order` determinism and minimal blocking-set / diamond cuts so faithful mode closes its 0.02% gap cleanly instead of stalling).
2. **Complexity & size analysis:** Exact variable/constraint counts before vs. after on the actual 31-family Grade 4 benchmark (`run_apex_grade4_31.py`), plus projected scaling at ~102 symbolic Grade 4 topics.
3. **Empirically verified prototype check:** Validate every theorem in Python on the actual `run_apex_grade4_31.py` catalogue (checking exact agreement with the 3 known `A2` optima `51978733/270`, `124190803/630`, `86475557/360`, exact `brute_force()` agreement in both modes, AND measured speedups across compulsory, faithful, and scaffolding regimes) before handing off to Sol for production integration.
