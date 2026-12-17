# M1. Formal specification of representational arithmetic theories and routine effort

**Active researcher task.** Start here. Read [AGENTS.md](../../../AGENTS.md), the [research charter](../charter.md), and the three settled summaries in [docs/research/results/](../results/) before writing code or proofs. Do **not** reopen the archived A1–A2 debates in `docs/research/responses/archive/`.

## Objective

Define and implement the mathematical foundation for our first end-to-end vertical slice: **representational arithmetic / algorithmic-rewrite theories**, validated against a formal **Grade 4 arithmetic** reference instance.

Prior results prove that bare logical axioms do not uniquely determine syntactic notation, task interfaces, or cognitive effort ([modeling-boundaries.md](../results/modeling-boundaries.md)). M1 turns those findings into a clean, executable mathematical interface $\bigl(\mathcal{S}, \mathcal{H}(\mathcal{S}), E_\theta(\cdot \mid \cdot)\bigr)$ that [M2](M2-skills-prerequisites-and-dag.md) and [M3](M3-optimality-and-construction.md) can directly build and optimize mastery DAGs on top of.

## Core design constraints (avoid these traps)

- **No hardcoded curriculum graphs.** The Grade 4 reference specification may only state mathematical operations, syntactic representations, and target task families—never hand-coded lesson names, skill partitions, or prerequisite edges.
- **Executable methods, not cost-only stubs.** Candidate heuristics in the Python prototype must actually execute on concrete problem instances (e.g., `403 - 157`, `24 * 36`, `74 // 6` with remainder, simplifying `12/18`, comparing `3/8` vs. `5/12`, adding `1/4 + 2/3`) and check mathematical correctness against the underlying theory.
- **Class-general formalism.** The schema, candidate generator, and effort evaluator must work unchanged on any specification in the stated class—not just base-10 Grade 4 arithmetic.

## Required deliverables

### 1. Formal mathematical specification (`docs/research/responses/M1-specification-and-effort-model.md`)

1. **Input class $\mathcal{S} = (\mathcal{T}, \mathcal{R}, \mathcal{Q})$.** Formally define a *representational rewrite/algorithmic specification*:
   - **Theory $\mathcal{T}$:** Typed value domains, mathematical operations/relations, and equational/rewrite laws.
   - **Representations $\mathcal{R}$:** Explicit syntactic formats/grammars (e.g., base-$b$ positional digit strings, expanded form, fraction pairs $(n, d)$, mixed numbers, terminating decimals) and primitive syntax operations (reading/writing digits, place shifts, grouping).
   - **Target task family $\mathcal{Q}$:** Problem types the eventual DAG must support, each specifying input representation, required output representation/canonical form, and semantic correctness condition.
2. **Candidate heuristic space $\mathcal{H}(\mathcal{S})$.** Define how $\mathcal{S}$ generates a structured family of candidate heuristics—covering (a) elementary fact recalls / primitive rewrites, (b) pattern-guarded shortcuts / recognition rules, and (c) bounded multi-step procedures / control templates—such that parameterized methods represent one reusable method across instances (e.g., multi-digit addition, not one method per number pair).
3. **Parameterized residual-effort model $E_\theta(m \mid M)$.** Given explicit effort parameters $\theta$ and a finite set of already-mastered skills $M \subseteq \mathcal{H}(\mathcal{S})$, define the residual effort of recognizing, coordinating, and executing $m \in \mathcal{H}(\mathcal{S})$. Account explicitly for:
   - primitive step / fact-recall effort,
   - working-memory / intermediate state load (e.g., carries, borrow chains across zeros, partial products, intermediate remainders),
   - control / coordination and branching / recognition effort,
   - how mastering a skill $s \in M$ reduces effort when $s$ is invoked inside $m$ (without collapsing coordination of multiple mastered steps to zero by fiat).
4. **Parameter accounting table.** Explicitly list (a) what is determined purely by $\mathcal{T}$, (b) what is supplied by $(\mathcal{R}, \mathcal{Q})$, and (c) what is controlled by $\theta$.

### 2. Executable Python library (`src/mastery_dag/`)

Implement a clean, standard-library Python package containing:
- The general schema for $\mathcal{S} = (\mathcal{T}, \mathcal{R}, \mathcal{Q})$, executable methods in $\mathcal{H}(\mathcal{S})$, and the residual-effort evaluator $E_\theta(m \mid M)$.
- **Grade 4 arithmetic reference specification** encoded in the general schema (without curriculum labels), covering a compact, realistic core (~15–25 target task families) across two interacting sub-domains:
  - *Base-10 whole numbers:* place value, expanded form, rounding, multi-digit comparison, multi-digit addition with carries, multi-digit subtraction with borrowing (including borrowing across zeros), multiplying by powers of 10, multi-digit multiplication (partial products and standard algorithm), and division with remainders / long division.
  - *Factors, fractions, and decimals:* factors/multiples/prime-vs-composite recognition, equivalent fractions and lowest-terms simplification, comparing fractions (common denominator, common numerator, and benchmark $1/2$ heuristics), adding/subtracting fractions (like and unlike denominators), mixed numbers ↔ improper fractions, fraction × whole number, and decimal tenths/hundredths ↔ fractions.
- **One small non-Grade-4 test specification** (e.g., base-5 positional addition/subtraction with carries/borrows, or small modular/polynomial arithmetic) encoded in the exact same schema.

### 3. Verification & conceptual stress-test script (`scripts/verify_m1.py`)

A runnable verification script that executes all methods on concrete inputs, checks semantic correctness, and demonstrates six properties that M2 and M3 require:

1. **Monotonicity & genuine reduction:** Mastering used sub-methods strictly reduces residual effort on multi-step procedures (e.g., mastering single-digit facts + regrouping reduces effort on multi-digit subtraction; mastering equivalent fractions reduces effort on unlike-denominator addition).
2. **Working-memory / edge-case sensitivity:** Subtracting with borrowing across zeros (e.g., `403 - 157`) has measurably higher working-memory/coordination effort than single-borrow subtraction (e.g., `453 - 127`) until the zero-borrow pattern is mastered.
3. **Representation sensitivity:** Tasks with identical mathematical denotation but different required representations (e.g., `7/4` vs. `1 3/4`, or `0.3` vs. `3/10`) have distinct interfaces and effort profiles.
4. **Alternative-heuristic separation:** Competing valid methods for the same target task (e.g., comparing fractions via common denominator vs. benchmark `1/2`; multiplying via partial products vs. standard algorithm) exhibit distinct applicability guards, sub-method dependencies, and effort profiles.
5. **Composition vs. constituent separation:** Mastering every constituent sub-method leaves nonzero coordination effort on a multi-step composite (such as long division or unlike-denominator fraction addition), so M2 can evaluate whether the composite qualifies as its own skill.
6. **Class-generality check:** The exact same engine and effort evaluator run unmodified on the non-Grade-4 test specification and pass correctness and monotonicity checks there too.

## Handoff to M2

M1 is complete when `python3 scripts/verify_m1.py` passes cleanly, `docs/research/responses/M1-specification-and-effort-model.md` states the exact definitions and scope, and [M2](M2-skills-prerequisites-and-dag.md) can import `src/mastery_dag/` directly to define skill qualification, skill equality, prerequisites, and admissible DAGs without inventing new primitives.
