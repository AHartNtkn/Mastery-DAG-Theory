# H2. Uniform Library Learning Over Bounded Constraint-Relational Networks

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

## Goal

Design **one single, uniform, domain-agnostic library-learning algorithm** operating directly over the settled [H1](../construction/H1-weak-constraint-relational-language.md) constraint-relational language — discovering, compressing, factoring, and reusing relational skills across a finite batch of relational task specifications with **zero bespoke algorithm-shape generators**, **zero held-out candidate screening**, and **zero exercise subsampling**.

## Inputs

- Settled [H1 specification](../construction/H1-weak-constraint-relational-language.md) (especially §§1–4 and §6 `The H2 interface`).
- [Research charter](../../../charter.md) and [AGENTS.md](../../../../../AGENTS.md) (Orchestration Rules 1–13).
- A finite set of abstract `C1` relational task specifications $\{T_1, \dots, T_m\}$ given **solely** by their finite training slices (public prompt inscriptions + offline acceptance tests / solved training rows), evaluated on a **strictly frozen** unseen transfer split only *after* learning terminates.

## Required deliverable (`docs/research/responses/H2-uniform-library-learning.md`)

A crisp, self-contained algorithmic and mathematical specification covering five unbundled core pieces:

1. **Exact joint learning objective (MDL + cognitive execution cost).**
   - Formalize how a candidate `H1` library $\Lambda$ covering the training slices is scored using `H1`'s exact byte length $L(\Lambda)$, replay cost $T$, peak live paper $P$, and invocation-owned cognitive load (§6) — purely from the **training slices** (never touching held-out data during search, pruning, or selection!).
   - State the exact **selection & freezing protocol**: learning outputs one library (or small Pareto frontier selected purely on training score) before any transfer evaluation runs.

2. **Uniform cold-start & compositional synthesis over `H1` box graphs.**
   - Solve the genuine **cold-start problem** inside `H1`'s grammar *without* bolting on separate hand-coded algorithm-shape generators (no separate transducer compiler, fold compiler, orbit compiler, delimiter splitter, or sequence-loop generator!).
   - Show how **one unified search mechanism** (e.g., bottom-up / top-down observational-equivalence or type-directed partial-network enumeration + constraint-guided / version-space / e-graph narrowing + `H1` table extraction for small local finite relations + `H1` bidirectional propagation for free mode inversion) constructs initial working `H1` networks from finite training rows and incrementally expands the library as simpler tasks are solved.
   - Address honestly **how local relation tables** (small finite tables $\le 200$ rows, $\le 5$ enum columns) and **recursive definitions** (guarded calls on tree/enum cases) are discovered uniformly without smuggling domain structure or enumerating $2^{32768}$ libraries blindly.

3. **Uniform library compression & skill abstraction loop.**
   - Formalize the exact **library-learning outer loop** (wake-sleep / DreamCoder-style or e-graph / anti-unification compression over `H1` box graphs) using `H1 §6`'s exact primitives:
     * **Connected sub-network anti-unification** (port-preserving generalization of recurring box patterns across tasks/clauses),
     * **Existential-reassociation factoring** (extracting a named reusable `H1` definition with minimal boundary wires and substituting calls),
     * **Mode reuse** (trying existing learned relational definitions under new ground-port masks via `H1`'s native bidirectional propagation — zero re-synthesis when propagation already solves the inverse direction!),
     * **Exact local table extraction** (compressing small repeated finite sub-relations into a shared `H1` table when exact and within budget).
   - Prove that every compression move preserves exact `H1` training semantics (via `H1 §3`'s Preservation Theorem) and strictly reduces or preserves the training objective when accepted.

4. **Tractability, exact scope boundaries, and failure modes.**
   - Analyze computational complexity and search-space scaling honestly.
   - Identify **where uniform search is complete/fast** vs. **where deep search hits a real computational wall** (e.g., high-depth unguided recursion, sparse-signal predicates, or non-local global invariants) — without hiding walls behind ad-hoc magic cutoffs or task-specific shortcuts.
   - State explicitly how the algorithm handles **all exercises in the training slice** without subsampling (e.g., incremental witness-driven / CEGIS refinement over the full training set, where every accepted candidate is verified on 100% of training exercises and only failing counterexamples are added to the active synthesis working set!).

5. **Abstract, domain-agnostic worked walkthroughs (NO school-curriculum examples!).**
   - Trace the exact uniform algorithm step-by-step on **two tiny, completely abstract non-arithmetic relational task families** (e.g., (a) a small finite monoid/groupoid composition + inverse/missing-operand pair on abstract tokens, and (b) a recursive list/tree structural transformation + scoped `split` consistency/refutation task), showing cold-start discovery, sub-network factoring, mode reuse, and transfer to unseen inputs.

## Acceptance standard (adversarial gate)

`H2` will be **rejected on sight** if:
- It disguises multiple bespoke algorithm-shape generators (`scan`, `loops`, `orbit`, `words`, `sequences`) under unified terminology;
- It uses held-out/transfer data to filter, rank, or screen candidate programs;
- It relies on arbitrary subsampling of the training or assessment corpus rather than exact/CEGIS verification on 100% of inputs;
- Its compression moves or cold-start search are hand-waved in prose rather than formally specified and directly implementable on the `H1` interpreter.

## Consumed by

- **H2b:** Clean Python implementation of the `H2` uniform library learner on top of `src/mastery_dag/h1/`, validated strictly on abstract non-arithmetic benchmarks (under strict need-to-know isolation from any downstream school curriculum).
- **H3:** Coupled mastery DAG construction over learned `H1`/`H2` libraries (pricing the full exercise corpus cleanly, honoring all configured cognitive parameters, and evaluated independently against real-world reference curricula only after the engine is frozen).
