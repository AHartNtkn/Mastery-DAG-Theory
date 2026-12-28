# I1. External Paper Focus, Incremental Writing, and Cognitive Cost Semantics

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open research brief (strictly domain-agnostic; builds on settled [H1](../construction/H1-weak-constraint-relational-language.md) and [H3](../construction/H3-coupled-mastery-dag-over-h1-h2.md)).

## Motivation

Empirical evaluation of the settled `H1 + H2 + H3` stack revealed a fundamental cognitive-modeling error: **forcing flat linear written inscriptions into associative trees (`TreeDecl(((), (Symbol, Seq)))`) is simply wrong as a model of human cognition.** Humans do not perceive or manipulate flat written strings/sequences as left-associated or right-associated Lisp trees. On paper, a written sequence is **flat**:
- **Accessing the first symbol (left end) and accessing the last symbol (right end) take the exact same number of operations ($O(1)$ symmetric boundary access).**
- **Stepping left (`prev`) and stepping right (`next`) from a spatial focus/cursor on paper are symmetric $O(1)$ operations.**
- **Writing/extending a flat written sequence from the left end or from the right end are symmetric $O(1)$ operations**, without copying the whole inscription into memory or performing $O(n)$ list reversals.
- Trees (`TreeDecl`) belong only to genuinely hierarchical structures (compound expressions, structured records), never as a forced encoding of flat written sequences!

Three coupled semantic distortions also surfaced:
1. **Flat external sequences & incremental writing vs. associative trees:** `H1` currently forces every structured sequence output (and every sequence without external graph links) into an associative `TreeDecl`, creating an artificial asymmetry where one end is $O(1)$ and the opposite end costs $O(n)$ heap frames and reversal. Even `H1`'s existing `Ref`/`link[j]` external graph inputs cannot emit or incrementally write flat sequences symmetrically from either end.
2. **Perceptual scan vs. deliberate rule cost & table-scan distortion:**
   - Traversing external spatial links (`link`) currently incurs full recursive rule-invocation overhead on every step, equating visual scanning to deliberate cognitive computation.
   - Scanning an $R$-row memorized finite table (`Table`) emits $R$ full `ROW` events, making a single memorized fact retrieval cost $R + 4$ (e.g., $84$ for an 80-row table) while a multi-step compositional rule costs $\sim 8$, inverting the cognitive cost of memorized facts vs. multi-step procedures.
   - `H1` §1 forbids `Label` values from indexing a `Table`, forcing artificial 10-arm `Label -> Enum` translation wrappers whenever symbols read from external paper enter a relational table.
3. **Finite memorized relations vs. structural generalization:** Clarify cleanly within the formal model when a base relation over unordered finite symbols is a complete finite memorized table (not subject to impossible out-of-distribution symbol interpolation) versus a compositional relation over structured/ordered inscriptions that must generalize to unseen lengths and inputs.

## Inputs

- Settled [H1](../construction/H1-weak-constraint-relational-language.md) (`src/mastery_dag/h1/`), [H2](../construction/H2-uniform-library-learning.md), and [H3](../construction/H3-coupled-mastery-dag-over-h1-h2.md).
- `AGENTS.md` Rules 1–13 and [research charter](../../../charter.md).

## Required Deliverables (write to `docs/research/responses/I1-external-paper-focus-and-cognitive-semantics.md`)

1. **External Paper / Spatial Focus Model (Domain-Agnostic Extension or Reformulation of `H1`):**
   - Compare concrete, domain-agnostic designs for representing external written sequences/structures with focus pointers (`Ref` / bidirectional links / endpoints / incremental output writing or paper-cell binding) against `H1`'s current tree+`Ref` split.
   - Specify the exact minimal syntax, operational semantics, and resource accounting `(A, P, T, L)` of the recommended model — preserving **relational bidirectionality**, **Preservation Theorem**, **Runtime Firewall Theorem**, and **strict finite bounds** (zero unrestricted RAM/pointer-machine loopholes, zero domain-specific primitives!).
   - Show cleanly how reading from either end of a written sequence, scanning to a boundary/landmark, and writing an output sequence (either left-to-right or right-to-left) work in $O(1)$ working-memory attention without Lisp-style tree copying.
2. **Cognitive Cost Model for Perceptual Scanning & Table Retrieval:**
   - Resolve both the **perceptual-scan overcharge** (visual focus movement along external links vs. deliberate rule firing) and the **table-scan distortion** (memorized $R$-row table lookup charging $R$ `ROW` events vs. content-addressed/sublinear or calibrated retrieval cost, both cold/unmastered and mastered/automatic, and preserving `H3` monotonicity and lossless trace summaries!).
   - Resolve the `Label` / `Enum` friction cleanly (allowing bounded symbol alphabets read from external paper to participate directly in finite tables without 10-arm boilerplate, while preserving H1's compact codec and table-size discipline).
3. **Semantic Boundary: Finite Memorized Relations vs. Compositional Generalization:**
   - State a sharp, domain-agnostic criterion separating finite base relations (memorized finite tables over opaque symbol alphabets) from compositional relations over unbounded-length external inscriptions (which must generalize to unseen lengths/inputs), and explain its implication for honest benchmark/evaluation protocols.
4. **Concrete Abstract Walkthroughs (Domain-Agnostic):**
   - Demonstrate on two abstract sequence/inscription tasks (e.g., (a) appending/checking a symbol at the far end of an $n$-symbol external sequence in forward & inverse modes, and (b) right-to-left pairwise symbol-table sweep with bounded carry/state across two $n$-symbol external sequences) how attention $A$, paper $P$, ticks $T$, and `H3` cognitive load compare before vs. after the `I1` model.

## Downstream Consumer

- Directly feeds `I2` (uniform inductive & stateful-recursive library learning) and `I3` (`H3` load calibration), before any code changes are committed.
