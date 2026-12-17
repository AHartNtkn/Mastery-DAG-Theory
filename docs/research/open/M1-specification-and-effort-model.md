# M1. Formal specification of representational arithmetic theories and routine effort

**Milestone goal:** Define the mathematical input class and parameterized routine-work model for our first end-to-end vertical slice: **representational arithmetic / algorithmic-rewrite theories**, using **Grade 4 arithmetic** as the primary reference testbed.

**Context & settled boundaries:** Prior results show that a bare equational or logical theory does not uniquely determine syntactic notation, input interfaces, or which compositions of steps are effortless ([modeling-boundaries.md](../results/modeling-boundaries.md)). Instead of trying to derive those choices from bare axioms, M1 makes them explicit, well-typed parts of the input and effort model so downstream stages (M2–M3) can build and prove a concrete mastery DAG construction.

## What M1 must deliver

1. **General mathematical input class.**
   Formally define a *representational arithmetic / algorithmic-rewrite specification* $\mathcal{S} = (\mathcal{T}, \mathcal{R}, \mathcal{Q})$ consisting of:
   - **Underlying theory $\mathcal{T}$:** Typed operations, relations, and equational/rewrite laws (e.g., $\mathbb{N}$ arithmetic, divisibility, rational equivalence).
   - **Explicit representations $\mathcal{R}$:** Syntactic formats and grammars (e.g., base-$b$ positional numerals, expanded form, fraction pairs $(n, d)$, mixed numbers, decimal strings) together with primitive syntax operations (reading/writing digits, place shifts, grouping).
   - **Target task family $\mathcal{Q}$:** The mathematical problem types the mastery DAG must ultimately support (input representation, required output representation/canonical form, and correctness condition).
   - Specify clearly what belongs to the general class (so the definitions apply equally to any base-$b$ arithmetic, modular/polynomial arithmetic, or similar rewrite system) versus what is specific to an instance.

2. **Grade 4 arithmetic reference specification (machine-readable).**
   Encode a realistic, self-contained **Grade 4 arithmetic** instance in the M1 schema—without baking hand-crafted lesson boundaries or curriculum titles into the input—covering the core conceptual phenomena that make topic specification nontrivial:
   - Place value, base-10 positional notation, expanded form, rounding, and multi-digit comparison;
   - Multi-digit addition and subtraction with regrouping (including borrowing across zeros);
   - Multiplication (single-digit facts, powers of 10, multi-digit partial products / standard algorithm) and division (with remainders / long division);
   - Factors, multiples, and prime vs. composite recognition;
   - Fractions (equivalence, simplification, comparison by common denominator / common numerator / benchmarks, addition/subtraction, mixed numbers ↔ improper fractions, fraction × whole number) and decimal tenths/hundredths ↔ fractions.

3. **Candidate heuristic space & parameterized effort model.**
   - Show how a specification $\mathcal{S}$ generates a well-defined family $\mathcal{H}(\mathcal{S})$ of candidate heuristics (elementary fact lookups, local rewrite/recognition rules, specialized shortcuts, and bounded compositions/control templates).
   - Define a concrete, parameterized **residual effort model** $E_\theta(m \mid M)$ giving the effort required to recognize, coordinate, and execute a candidate method $m \in \mathcal{H}(\mathcal{S})$ when a finite set of skills $M$ is already mastered (automatic).
   - Explicitly model the aspects of effort that actually drive arithmetic skill decomposition:
     - **Elementary recall / primitive step cost**,
     - **Working-memory / intermediate state load** (e.g., carries, borrows, partial products, intermediate remainders),
     - **Composition / control coordination** (chaining sub-procedures, branching/case selection, search/recognition),
     - **What mastering a skill $s \in M$ collapses** (reducing a mastered sub-procedure or pattern recognition to a single low-effort call).

## What counts as done for M1

- A concise mathematical specification of $\mathcal{S}$, $\mathcal{H}(\mathcal{S})$, and $E_\theta(m \mid M)$ with all modeling parameters $\theta$ explicitly listed.
- A runnable Python representation of the schema, the Grade 4 arithmetic reference instance, and the effort evaluator $E_\theta(m \mid M)$—verified on concrete worked derivations (e.g., multi-digit subtraction with borrowing across zeros, multi-digit multiplication, comparing two fractions) showing quantitatively how mastering sub-skills reduces residual effort.
- Clear handoff to [M2](M2-skills-prerequisites-and-dag.md): M2 must be able to take $\mathcal{S}$, $\mathcal{H}(\mathcal{S})$, and $E_\theta(\cdot \mid \cdot)$ directly and define skills, prerequisites, and admissible DAGs without inventing new primitives.
