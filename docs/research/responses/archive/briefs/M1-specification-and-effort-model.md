# M1. Formal specification of representational rewrite theories and routine effort

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.
>
> The model of a skill in this note is a source for the one now being restored. [What is being replaced, and why](../../../results/ink-cognitive-control.md#this-model-is-being-replaced).

**Active researcher task when written.** Read [AGENTS.md](../../../../../AGENTS.md), the [research charter](../../../charter.md), and the three settled summaries in [docs/research/results/](../../../results/) before writing code or proofs. Do **not** reopen the archived A1–A2 debates in `docs/research/responses/archive/`.

## Objective

Define the mathematical interface $\bigl(\mathcal{S}, \mathcal{H}(\mathcal{S}), E_\theta(\cdot \mid \cdot)\bigr)$ for a clean, general class of **representational rewrite / algorithmic theories**, using a compact **Grade 4 arithmetic** probe (plus a non-arithmetic or non-base-10 control instance) strictly to **clarify and stress-test the general theory** before [M2](M2-skills-prerequisites-and-dag.md) and [M3](M3-optimality-and-construction.md) derive the general DAG construction and optimality theorem.

**Core principle:** Constructing a mastery DAG for Grade 4 arithmetic (or any single subject) has **no value for its own sake**. The Grade 4 probe exists *only* because elementary arithmetic cleanly concentrates the core conceptual problems any general theory of mastery-DAG constructions must handle—notation vs. value, working-memory load, parameterized procedures vs. special cases, alternative heuristics for one task, recognition vs. computation, and interacting sub-theories—while offering real hand-crafted curricula (such as Math Academy's) to expose hidden assumptions in our general definitions.

## Core design constraints (avoid these traps)

- **General theory first; small, targeted probes.** Do not spend effort exhaustively encoding an entire Grade 4 curriculum. Encode only the **minimal set of representative phenomena** (roughly 6–10 task families) needed to test every structural feature of the general formalism. Every modeling choice must be justified as a *general* theoretical principle, never an arithmetic-specific hack.
- **No hardcoded curriculum graphs.** A test specification may only state mathematical operations, syntactic representations, and target task families—never hand-coded lesson names, skill partitions, or prerequisite edges.
- **Executable methods, not cost-only stubs.** Candidate heuristics in the Python prototype must actually execute on concrete problem instances and verify mathematical correctness against the underlying theory.
- **Class-general formalism.** The schema, candidate generator, and effort evaluator must run unmodified on any specification in the stated class (verified on at least one non-Grade-4 control instance).

## Required deliverables

### 1. Formal mathematical specification (`docs/research/responses/M1-specification-and-effort-model.md`)

1. **General input class $\mathcal{S} = (\mathcal{T}, \mathcal{R}, \mathcal{Q})$.** Formally define a *representational rewrite/algorithmic specification*:
   - **Theory $\mathcal{T}$:** Typed value domains, mathematical operations/relations, and equational/rewrite laws.
   - **Representations $\mathcal{R}$:** Explicit syntactic formats/grammars (e.g., positional digit strings, fraction pairs, normal forms, term trees) and primitive syntax operations.
   - **Target task family $\mathcal{Q}$:** Problem types the eventual DAG must support, each specifying input representation, required output representation/canonical form, and semantic correctness condition.
2. **Candidate heuristic space $\mathcal{H}(\mathcal{S})$.** Define in general terms how $\mathcal{S}$ generates a structured family of candidate heuristics—covering (a) elementary fact recalls / primitive rewrites, (b) pattern-guarded shortcuts / recognition rules, and (c) bounded multi-step procedures / control templates—so that a parameterized procedure is one reusable candidate rather than infinitely many per-instance rules.
3. **Parameterized residual-effort model $E_\theta(m \mid M)$.** Given explicit effort parameters $\theta$ and a finite set of already-mastered skills $M \subseteq \mathcal{H}(\mathcal{S})$, define the residual effort of recognizing, coordinating, and executing $m \in \mathcal{H}(\mathcal{S})$. Account explicitly for:
   - primitive step / fact-recall effort,
   - working-memory / intermediate state load,
   - control / coordination and branching / recognition effort,
   - how mastering a skill $s \in M$ reduces effort when $s$ is invoked inside $m$ (without collapsing multi-step coordination to zero by fiat).
4. **Theoretical lessons & parameter accounting.** Explicitly separate (a) what is determined purely by $\mathcal{T}$, (b) what is supplied by $(\mathcal{R}, \mathcal{Q})$, and (c) what is controlled by $\theta$, and state what structural properties of $\mathcal{H}(\mathcal{S})$ and $E_\theta$ (e.g., monotonicity, submodularity/supermodularity, finiteness of candidate space) downstream theorems in M2–M3 can rely on.

### 2. Executable Python library (`src/mastery_dag/`)

Implement a clean, standard-library Python package containing:
- The general schema for $\mathcal{S} = (\mathcal{T}, \mathcal{R}, \mathcal{Q})$, executable methods in $\mathcal{H}(\mathcal{S})$, and the residual-effort evaluator $E_\theta(m \mid M)$.
- **Compact Grade 4 arithmetic probe** encoded in the general schema (without curriculum labels), limited to a minimal representative core (~6–10 task families) chosen specifically to exercise each general theoretical issue:
  - *Positional & working-memory algorithms:* multi-digit addition with carries, multi-digit subtraction with single borrow vs. borrowing across zeros, and multi-digit multiplication (partial products vs. standard algorithm) or division with remainders;
  - *Recognition/search & equivalence classes:* factor/divisibility recognition, equivalent fractions & lowest-terms simplification;
  - *Alternative heuristics & cross-representation tasks:* comparing fractions (e.g., common denominator vs. benchmark $1/2$), unlike-denominator fraction addition, and representation conversion (e.g., improper fraction ↔ mixed number or decimal ↔ fraction).
- **At least one non-Grade-4 control specification** in the exact same schema (e.g., base-5 positional arithmetic or small univariate polynomial / modular rewrite arithmetic) to verify that nothing in the formalism depends on Grade 4 or base-10.

### 3. Verification & theoretical stress-test script (`scripts/verify_m1.py`)

A runnable verification script that executes all methods on concrete inputs, verifies semantic correctness, and tests six general properties that M2 and M3 require:

1. **Monotonicity & genuine reduction:** Mastering used sub-methods strictly reduces residual effort on dependent multi-step procedures.
2. **Working-memory / edge-case sensitivity:** Higher intermediate-state chains (e.g., borrowing across zeros `403 - 157` vs. single borrow `453 - 127`) yield measurably higher residual effort until the relevant pattern is mastered.
3. **Representation sensitivity:** Tasks with identical mathematical denotation but different required syntactic forms (e.g., `7/4` vs. `1 3/4`, or `0.3` vs. `3/10`) are not collapsed and carry distinct interfaces/effort profiles.
4. **Alternative-heuristic separation:** Competing valid methods for one target task (e.g., common denominator vs. benchmark `1/2` fraction comparison; partial products vs. standard multiplication) exhibit distinct applicability guards, sub-method dependencies, and effort profiles.
5. **Composition vs. constituent separation:** Mastering every constituent sub-method still leaves nonzero coordination effort on a multi-step composite, allowing M2 to treat composite qualification as a nontrivial mathematical decision.
6. **Class-generality check:** The exact same engine and effort evaluator run unmodified on the non-Grade-4 control specification and satisfy all general structural invariants there.

## Handoff to M2

M1 is complete when `python3 scripts/verify_m1.py` passes cleanly, `docs/research/responses/M1-specification-and-effort-model.md` states the exact general definitions and structural properties of $(\mathcal{S}, \mathcal{H}(\mathcal{S}), E_\theta)$, and [M2](M2-skills-prerequisites-and-dag.md) can import `src/mastery_dag/` directly to formulate and prove general results on skills, prerequisites, and admissible DAGs.
