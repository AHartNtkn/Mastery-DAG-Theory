# H3. Coupled Mastery DAG Construction Over Learned H1/H2 Libraries

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

## Goal

Define a clean, mathematically sound, strictly domain-agnostic **coupled Mastery DAG construction and certification engine** directly over verified [H1](../construction/H1-weak-constraint-relational-language.md) / [H2](../construction/H2-uniform-library-learning.md) relational libraries — pricing **100% of the finite exercise corpus** (zero exercise subsampling), honoring **all configured cognitive parameters**, deriving stages and prerequisites from **H1's actual relational & structural execution** (no arbitrary power-of-two raw VM-step counter hacks), and accepting verified near-optimal solutions cleanly without wasting compute chasing `0.00%` exact global optimality proofs.

## Inputs

- Settled [H1](../construction/H1-weak-constraint-relational-language.md) and [H2](../construction/H2-uniform-library-learning.md) specifications plus their audited implementations in `src/mastery_dag/h1/` and `src/mastery_dag/h2/`.
- [Research charter](../../../charter.md) and [AGENTS.md](../../../../../AGENTS.md) (Orchestration Rules 1–13).
- A finite candidate pool of verified `H1` libraries (e.g., `H2`'s full-coverage ledger and Sleep variants) covering a finite set of tasks with **100% of their finite exercise corpus** (no subsampling), plus explicit modeling parameters: lesson cognitive-load ceiling $H$, repetition exponent $\alpha \in [0, 1)$, familiarity factor $\rho \in (0, 1]$, per-mode automaticity caps `auto_cap`, event-class weights $w_j$, stage overhead $w_{\text{stage}}$, prerequisite-edge weight $w_{\text{edge}}$, overload hinge $c$ and slope $\gamma$, and library/execution weights $(c_B, c_T, c_P)$.

## Required deliverable (`docs/research/responses/H3-coupled-mastery-dag-over-h1-h2.md`)

A crisp, directly implementable formal specification covering five core pieces:

1. **Structural skills and progressive stages from `H1` execution.**
   - Define what a **masterable skill** is in a verified `H1` library (canonical `(def, mode)` invocations, canonical `(table, mode)` uses, and top-level task slices).
   - Define how **progressive (introductory → full) stages** of a skill are formed cleanly from **observable `H1` structural features** of an exercise's execution (e.g., activated guard-arm / branch subsets, bounded recursion depth, or distinct table-row / sub-skill subsets) rather than arbitrary power-of-two VM step counters — with concise, canonical structural scope descriptions and explicit protection against degenerate 1-exercise fragmentation when a stage adds no meaningful structural simplification.

2. **Exact preparation semantics & compact full-corpus trace summaries.**
   - Given a mastered stage set $M$, define the exact lesson cognitive load $\mathrm{Load}(s \mid M)$ over **every exercise in stage $s$** directly from `H1`'s invocation-owned event trace (`runtime.py` `events` + `invocations`), accounting cleanly for:
     * within-exercise repetition discounting ($k_j^{-\alpha}$),
     * sub-skill / invocation mastery credit (discounting or covering invocations of already-mastered `(def, mode)` or `(table, mode)` skills within `auto_cap`),
     * cross-mode & shared-fact familiarity credit (e.g., mastering a relational table or definition in one mode supplying familiarity for shared rows/sites in another mode or caller!),
     * strict monotonicity in $M$ (adding a mastered prerequisite never increases load) and **zero silent parameter overrides**.
   - Define a **compact, exact trace summary** per `(library, exercise)` (storing only the minimal invocation tree + per-invocation event/row histograms needed to reproduce $\mathrm{Load}(s \mid M)$ bit-for-bit!) so 100% of thousands of exercises fit in small RAM without ever subsampling.

3. **Coupled library + DAG optimization problem and tractable solver.**
   - Formalize the exact coupled objective combining library/deployment cost and curriculum DAG cost (stages, prerequisites, overload penalty above $c$, worst-case lesson load $\le H$ across **100%** of exercises in every stage, strict marginal helpfulness of every cover edge, and acyclicity).
   - Design a clean, tractable, deterministic solver (e.g., CP-SAT / exact component-decomposed order polish with a configurable `relative_gap` stopping target like `1%` and bounded wall-clock/memory budgets — zero chasing `0.00%` global proofs, zero 65-bit ripple-carry overflow under rational weights, and clean separation of library selection vs. per-component DAG optimization).
   - Specify an **independent certifier** (`certify` / `verify`) that checks every constraint and exact lesson load directly from raw `H1` execution traces on 100% of exercises!

4. **Anti-cheating & sound scope boundaries.**
   - Verify that prerequisites cannot be smuggled in via inputs, that trivial no-op stages or zero-benefit cover edges are rejected by strict marginal helpfulness, and state honestly what the coupled optimizer guarantees (exact conditional / bounded-gap optimality over the candidate library pool, with no claim of global optimality over all $2^{32768}$ libraries).

5. **Two concrete worked walkthroughs on `H2`'s actual frozen abstract libraries.**
   - Trace `H3` end-to-end on the exact `H1` libraries learned by `H2` in:
     1. **`H2 §6A` (53-byte asymmetric bidirectional table):** Show how mastering `Give` (forward mode) prepares `Find` (inverse mode) via shared table rows, producing a clean prerequisite edge when load/prices warrant it.
     2. **`H2 §6B` (202 B inline vs. 191 B factored recursive + `split` library):** Show how coupled selection trades library/stage/load costs across the inline and factored candidates, and how `H3` extracts clean structural progression (`Q` → `F` → base/recursive `entry`) with exact verified loads on all 16 exercises.

## Acceptance standard (adversarial gate)

`H3` will be **rejected on sight** if:
- It subsamples exercises or checks `H` on only a subset of the corpus;
- It silently ignores any configured cognitive parameter (`alpha`, `rho`, `auto_cap`, `w_j`, etc.);
- It relies on arbitrary power-of-two raw VM tick counters or opaque jargon instead of `H1`'s actual relational/structural execution;
- Its solver or certifier is vague/unimplementable on `src/mastery_dag/h1/` + `src/mastery_dag/h2/`.

## Consumed by

- **H3b:** Clean Python implementation (`src/mastery_dag/h3/` + `scripts/verify_h3.py`) built under strict need-to-know isolation and verified on abstract multi-task benchmarks.
- **H4 (Isolated Evaluation):** Separate read-only evaluation of the frozen `H1 + H2 + H3` stack against real-world reference curricula — with zero domain-specific edits to `src/`.
