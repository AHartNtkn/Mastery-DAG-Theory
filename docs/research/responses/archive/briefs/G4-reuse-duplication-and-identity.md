# G4. Domain-Agnostic Designs for Skill Reuse, Inlining, and Shared Identity

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone G4 — Problem 1 from the `G3` full Grade 4 DAG audit).

## Objective failures observed in the `G3` DAG

In the certified 58-skill Grade 4 run ([G3](../construction/G3-apex-grade4-vs-math-academy.md)), three concrete, objective structural failures appeared in the final Mastery DAG even among skills that were already successfully synthesized:

1. **Inlining defeated skill reuse on foundational chains:** Even though `G1` synthesized verified `CALL`-emitting implementations of multiplication (calling addition) and division/remainder (calling subtraction), the optimizer selected standalone implementations that duplicated addition/subtraction transition tables inline—producing **zero** prerequisite edges `Addition → Multiplication` and `Subtraction → Division/Remainder`.
2. **Variant fragmentation broke an active runtime dependency:** `Exact divide` invoked a `Multiplicative comparison` implementation `344` times at runtime, yet earned **zero** prerequisite edge from the `Multiplicative comparison` node in the DAG because the caller bound a different compiled variant (`[5bf2ebe1]`) than the one selected for the public task (`[34286f53]`).
3. **Nine isolated single-node skills:** `Fraction to decimal`, `Decimal to fraction`, `Decimal Compare`, `Decimal Hundredths`, `Digit Value`, `Round to hundreds`, `M to cm`, `Km to m`, and `Fraction As Quotient` appeared as completely disconnected single-node components.

## Non-negotiable constraints

- **Strictly domain-agnostic:** ZERO Grade-4-specific rules, heuristics, constants, or task assumptions. Every rival design must be formulated purely in terms of the general `(C1, C2, A1)` framework.
- **Compare genuine rival designs and show their actual consequences:** Do NOT pitch a single guessed fix. Measure the exact root cause in `G3`, formulate **3–4 genuinely distinct domain-agnostic designs**, stress-test each against cheating/counterexamples, and run each on **both** the `G3` Grade 4 catalogue **and** a non-arithmetic control domain so the project lead can see the concrete DAG consequences side by side.
- **Plain, clear presentation:** Present DAGs and tradeoffs in terms of skills, prerequisites, cognitive load, and curriculum structure—not obscure internal jargon.
- **Memory & time safety:** Do NOT chase `0.00%` optimality proofs (use `relative_gap = 1%`, compact assessment sampling, hard memory safety `< 4 GiB` RSS). Do NOT modify `src/` or `scripts/`—keep all experiments in `/tmp/`.

## Inputs

- [G3 Grade 4 DAG Benchmark](../construction/G3-apex-grade4-vs-math-academy.md)
- [A1 Rev 2](../construction/A1-apex-unified-mastery-dag.md), [G1 Rev 2](../construction/G1-universal-non-template-synthesis.md), [G2 Exact Scaling](../construction/G2-exact-scaling-without-lies.md)
- Current production code in `src/mastery_dag/apex/` and `scripts/run_apex_grade4_full.py`.

## Required deliverables

Write a concise, evidence-backed comparative report at `docs/research/responses/G4-reuse-duplication-and-identity.md` containing:

1. **Exact Root-Cause Anatomy of All Three `G3` Failures (Measured, Not Guessed):**
   - Exact cost breakdown comparing the winning inline implementations vs. the losing `CALL`-emitting implementations of `Multiplication`, `Division with remainder`, and `Remainder` (deployment ticks, call-marshaling overhead, storage bits, acquisition load, overload penalty).
   - Exact anatomy of why `Exact divide` bound `[5bf2ebe1]` while `Multiplicative comparison` chose `[34286f53]` (did `Exact divide` even have a rival bound to `[34286f53]`, or did synthesis lock callers onto one variant?).
   - Honest classification of all **9 isolates**: for each isolate, report whether a compositional skill calling another task existed in the `G1` catalogue and lost on cost (Problem 1) vs. did not exist in the `G1` catalogue at all (Problem 3).
2. **Competing Domain-Agnostic Designs (3–4 Distinct Rivals):**
   - Formulate distinct, strictly domain-agnostic designs addressing:
     * **Reuse vs. inlining** (e.g., how `C2` call-envelope marshaling overhead vs. body work is metered, how storage-bit / duplicated-table acquisition cost is weighted relative to execution ticks, or whether/how shared physical tables or chunked skill-invocation costs should be modeled—explicitly testing each design against accidental-credit/cheating counterexamples!).
     * **Shared skill identity across callers and public tasks** (e.g., co-selecting compatible callee variants across blocks vs. structural canonicalization vs. behavioral equivalence—explicitly testing each for soundness and cheating loopholes!).
3. **Empirical Side-by-Side Consequences on Grade 4 AND a Non-Arithmetic Control Domain:**
   - Run every rival design in `/tmp` on both:
     * The `G3` 58-skill Grade 4 catalogue (using `relative_gap = 1%`, staying well under `4 GiB` RSS), AND
     * A clean **non-arithmetic control domain** (multi-step symbolic/graph tasks with both inlined and called implementations plus multi-variant callees).
   - Report side-by-side for every design: resulting DAG stages, progressive stages, covers, weak components, isolates, whether `Addition → Multiplication`, `Subtraction → Division/Remainder`, and `Exact divide` connect, whether any perverse edges or cheating loopholes appear, and exact consequences on the non-arithmetic control.
4. **Clear Decision Matrix for the Project Lead:**
   - Summarize the exact mathematical tradeoffs, strengths, and failure modes of each domain-agnostic design so the lead can choose which design (or combination) to adopt.
