# G2. Exact End-to-End Scaling Without Lies

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone G2 — exact, sound optimization of G1 replay/checking, rival pruning, and high-fanin A3 solving with zero approximations, zero instance-specific cuts, and zero weakened verification).

## Why this milestone exists

Integrating `G1` Rev 2 into production `src/mastery_dag/apex/` exposed three real, measured runtime blowups on the 31-family Grade 4 benchmark (`run_apex_grade4_31.py`):

1. **2-million-tick pure-Python replay & checking (`c2.py` + `practice.py`):**
   - Nested `CALL`-verified loops (`primes_up_to(100) -> Prime -> DivRem`) reach `1.96M` ticks on a single prompt.
   - Materializing Python `TraceEvent` tuples per tick and re-simulating identical closed `(entry, binding)` activations across prompts took `2,051 s` (34 min) just to certify 36 `primes_up_to` candidates.
2. **Cartesian rival explosion (`400+` schedules → `8,313` traces, `3,912` scope labels):**
   - Multiplying callee variants × outer expressions bloated 27 blocks to up to `46` rivals per block (`improper_to_mixed: 46`, `exact_divide: 42`, `multiplicative_comparison: 42`, `fraction_times_whole: 40`), expanding `freeze()` and CP-SAT by `12.5×` over `A2` (`311` scope labels) and `50×` over `G1 §6` (`76` scope labels).
3. **`G1 §4` monolithic CP-SAT histogram-gate blowup (`solver.py`):**
   - `A3` originally solved `311` scope labels in `0.05 s` using a `75`-variable master with exact bitmask DP computed outside CP-SAT.
   - Moving full guarded histogram gates for every stage × every active record *inside* CP-SAT caused `_ScheduleMaster` to stall on `3,912` scope labels (and even on `76` scope labels in `G1 §6` without instance-specific cuts).

## Non-negotiable constraints (ZERO lies!)

- **100% exactness:** Every reported optimum, lower bound, tick count, paper count, key histogram, probe witness, and checked invocation interval MUST remain mathematically exact (bit-for-bit identical semantics to full blank-start `C2` execution and exact `A1`/`A3` objective).
- **ZERO instance-specific cuts or magic constants:** Every solver optimization MUST be 100% general across all valid `Catalogue` inputs.
- **ZERO task templates, ZERO heuristics disguised as exact proofs, ZERO weakened verification:** Every winning linked binary must still pass full relocated decode and exact verification.

## Inputs

- [A1 Rev 2](../construction/A1-apex-unified-mastery-dag.md)
- [A3 Exact CP-SAT Encoding](../construction/A3-scalable-apex-cpsat-encoding.md)
- [G1 Rev 2](../construction/G1-universal-non-template-synthesis.md)
- Current production code in `src/mastery_dag/apex/{discovery,practice,solver,synthesis/}` and `src/mastery_dag/c123/c2.py`.

## Required deliverables

Write a concise, rigorous specification at `docs/research/responses/G2-exact-scaling-without-lies.md` backed by verified `/tmp` benchmarks delivering:

1. **Exact Verified-Activation Memoization & Streaming §3 Checking (for `c2.py` / `practice.py`):**
   - Using `G1 §3`'s Soundness Theorem (every statically confined activation is observationally identical to an isolated run on its canonical BFS snapshot `(entry, binding)`), prove an **exact, sound activation-summary theorem**: once `(entry, binding)` is verified by a full isolated blank-start trace, any subsequent call to the same `(entry, binding)` in the same linked image produces the exact same `(submission, ticks, paper_delta, probe_events, key_multiset, nested_invocations)` — AND streaming checking without allocating millions of `TraceEvent` objects when full per-tick trace lists are unneeded.
   - Prove exact bit-for-bit equivalence against naive full-trace replay (and verify directly on `primes_up_to`, `divisors`, `prime120`, and adversarial spoofing tests).
2. **Exact, Sound Rival Dominance & Sharing-Aware Pruning (for `synthesis/` / `discovery.py`):**
   - Formalize exact conditions under which a synthesized rival schedule is provably redundant or safely pruned BEFORE `freeze()` and CP-SAT (respecting module/head sharing, callee dependency sets, bit footprints, ticks, paper, and scope observables) so blocks carry only genuinely distinct Pareto rivals (~2–6 instead of 46) without losing optimal DAG edges or sharing opportunities.
3. **Fast, General, Exact High-Fanin `A3` Master Decomposition (replacing `G1 §4`'s in-CP-SAT histogram circuit):**
   - Exploit `G1 §4`'s own presence-mask theorem cleanly **outside** CP-SAT: for each head $v$, the sufficient schedule statistic for the exact local relaxation is `(local_block_choice, incoming_head_presence_mask)` — which has only $2^{|G_v|}$ states (e.g., 64 states even when upstream block-choice products are $2^{42}$!), NOT a giant in-CP-SAT histogram circuit!
   - Design and prove a general, exact outer master (exact presence-mask table / lazy Benders / supermodular cuts for large $|G_v|$ + exact `A3` residual ideal search + fast certified anytime warm-start) that:
     * Has **ZERO** instance-specific cuts,
     * Solves `G1 §6`'s 72-block variable-proper-stage benchmark **without** `/tmp/revbound.py`'s instance-specific cuts in seconds (not timing out at 60 s!), AND
     * Solves both the 31-family Grade 4 `G1` benchmark (`H=170/190`) AND a realistic 70–80-block curriculum rapidly (returning exact optimum or certified tight-gap incumbent cleanly).
4. **End-to-End `/tmp` Benchmarks & Exactness Proofs:**
   - Benchmark all three optimizations together in `/tmp` on:
     * `G1 §6`'s 72-block variable-proper-stage benchmark (with ZERO instance-specific cuts!),
     * The full 31-family `G1` Grade 4 benchmark (`N=100` & `N=120`, `H=170/190`), verifying exact agreement with naive replay on sampled records and exact `brute_force()` oracle agreement on small fixtures!
   - Report exact before/after wall-clock times honestly, including any remaining regime where exact optimality still takes >30 s vs. certified anytime gap.
