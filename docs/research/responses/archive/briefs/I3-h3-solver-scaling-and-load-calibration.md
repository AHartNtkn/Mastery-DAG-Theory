# I3. H3 Coupled Solver Acceleration and Cognitive Load / Progressive Cut Calibration

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open research brief (strictly domain-agnostic; builds on settled [H3](../construction/H3-coupled-mastery-dag-over-h1-h2.md) and `src/mastery_dag/h3/`).

## Motivation

An isolated empirical run of the frozen `H3` engine (`src/mastery_dag/h3/`) on a 7-task, 24-image candidate pool (454 training occurrences per image) exposed two concrete, domain-agnostic problems — one algorithmic/practical and one theoretical/calibration-related:

1. **Algorithmic bottleneck (180 s timeout, 12.96% gap on a 7-task pool):**
   - **52.67 s in §1 preparation:** `solve()` (`src/mastery_dag/h3/engine.py:298-309`) ran *both* packed replay AND full raw replay of all 24 images up front (plus per-occurrence trace equality assertions inside `solve()`), even though `certify()` and `verify()` already independently perform raw replay.
   - **127.33 s in §5 search & snapshots (71.50 s search + 55.14 s snapshot checks):**
     - `71` components of size $\le 12$ ran exact enumeration (`small_batches`) and left their lower bound at `"zero"` (`0`) until exact enumeration terminated.
     - Only `2` components (size 14) ran the `§5.1` LP relaxation — taking **0.19 s combined** and immediately proving their images' lower bounds strictly exceeded the winning image's upper bound (`1123.585 > 1104.026`).
     - Meanwhile, `12` components of size 10–12 on strictly dominated competing images never ran LP, burned 127 s in brute-force enumeration and repeated raw `small_batches` re-verification inside `snapshot()`, and left the pool lower bound stuck at `960.935` (`12.96%` gap) when a `< 0.1 s` LP pass per component would have closed the pool to `0.00%` gap in seconds!
2. **Semantic load calibration & progressive cut emergence:**
   - Under unit event weights (`w_j = 1`), an $R$-row table lookup charges $R + 4$ cognitive load (e.g., `84` for an 80-row table), dwarfing multi-step compositional procedures (load `8–20`).
   - Consequently, a single uniform ceiling `H` either leaves everything trivially unprepared (if `H >= 84`) or forces table preparation only when hand-tuned right below `R + 4`, while multi-step recursive procedures produce few or zero progressive depth cuts unless their load scale is properly balanced against fact retrieval and perceptual scanning.

## Inputs

- Settled [H3](../construction/H3-coupled-mastery-dag-over-h1-h2.md) and `src/mastery_dag/h3/` (`bounds.py`, `engine.py`, `exact.py`, `graph.py`, `incumbent.py`, `pricing.py`, `problem.py`, `trace.py`).
- `AGENTS.md` Rules 1–13 and [research charter](../../../charter.md).

## Required Deliverables (write to `docs/research/responses/I3-h3-solver-scaling-and-load-calibration.md`)

1. **LP-First / Hybrid Component & Pool Scheduling Strategy (Zero Loss of Exactness or Soundness):**
   - Redesign `H3 §5` component & pool scheduling so fast LP lower bounds (`§5.1`) run **first** on all nontrivial components (determine the exact threshold, e.g. $|V_c| \ge 6$ or $\ge 5$, or after a tiny $k$-node cap on exact enumeration), immediately pruning dominated pool images (`D_I + sum(lower_c) >= best_upper`) without ever wasting time on brute-force enumeration of dominated images!
   - Eliminate redundant raw-replay & snapshot re-verification overhead during `solve()` (while keeping `certify()` and `verify()` 100% independent raw-replay checks that trust zero optimizer summaries!).
   - Analyze where `§1` preparation (replay, catalogue, component construction) spends 20–30 s on 24 images × 454 runs, and propose clean, exact algorithmic optimizations (e.g., deduplicating identical prompts/traces across images, lazy raw replay only on final certification, faster DP/component graph indexing) that preserve bit-for-bit identical outputs.
   - Ensure `verify()` does not become a bottleneck on `"small"` proofs either (e.g., preferring `"dual"` proofs in certificates whenever LP already meets the gap or dominates an image, so `verify()` checks $O(\text{nnz})$ exact rational inequalities instead of re-running exponential `small_batches`!).
2. **Cognitive Load Weighting, Table Retrieval, & Progressive Cut Calibration:**
   - Analyze the relative load scales of `ENTRY`, `CALL`, `CONSTRUCTOR`, `LINK`/`LABEL`, `SPLIT`, and `ROW` events under `H3`'s existing `w_j` and `alpha` mechanisms (and identify any clean theoretical refinement needed beyond `w_j` — e.g., table-lookup event accounting or `alpha` sublinear row-scan decay — coordinating cleanly with `I1`).
   - Diagnose exact mathematical conditions under which `H3 §2`'s progressive cuts (`2^i - 1 < K`) are generated and selected, and check whether any structural flaw prevents natural progressive staging on recursive/iterative procedures.
3. **Quantitative Complexity & Verification Targets:**
   - State exact expected wall-clock & gap targets on: (a) 24-image, 7–15 task pools with size 10–14 components, and (b) 60–100 vertex multi-layer connected components, plus exact invariants `verify()` must still enforce.

## Downstream Consumer

- Directly guides surgical upgrades to `H3` (`src/mastery_dag/h3/`) after fresh adversarial audit.
