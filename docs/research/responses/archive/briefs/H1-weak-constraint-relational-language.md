# H1. Weak, Resource-Bounded Constraint-Relational Execution Model

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.
>
> The model of a skill in this note is a source for the one now being restored. [What is being replaced, and why](../../../results/ink-cognitive-control.md#this-model-is-being-replaced).

## Why this milestone exists

Prior work ([R0 recon](../construction/R0-relational-cognition-recon.md)) established the right conceptual split: separate **semantic truth** (relational task specifications, [C1](../construction/C1-semantic-relational-input.md)) from **bounded cognition** (narrowing candidate possibilities under finite attention, finite paper, finite time, and finite library capacity), and perform **library learning** over that cognitive model.

The downstream `C2`–`G7` stack drifted off that architecture. [C2](../construction/C2-bounded-cognitive-machine-and-skills.md) kept constraint narrowing only as prose (§2) while implementing a raw 16-register imperative assembly VM (§1). Because raw register assembly with jump offsets and manual register allocation does not support clean library learning, synthesis degenerated into seven hand-coded imperative program-shape generators (`scan`, `loops`, `orbit`, `structure`, `words`, `sequences`, `expressions`) glued onto ad-hoc benchmark shortcuts.

`H1` resets cleanly to the agreed paradigm: define **one minimal, weak, resource-bounded constraint/relational programming language** designed from the ground up so that:
1. A skill **is** a reusable guarded constraint-narrowing / relational rule (or compositional sub-network of rules), not imperative register assembly.
2. **Uniform library learning** (anti-unification, compression, factoring, and reuse of recurring relational rules — milestone `H2`) operates directly on programs in this language, leaving **no architectural place** for bespoke algorithm-shape generators.

## Inputs

- [Research charter](../../../charter.md) and [AGENTS.md](../../../../../AGENTS.md) (especially Orchestration Rules 1–12).
- [C1](../construction/C1-semantic-relational-input.md) semantic relational input boundary and no-verdict-channel firewall.
- [R0 relational-cognition recon](../construction/R0-relational-cognition-recon.md) (narrowing semantics, propagators/CHR/relational calculi, finite two-store `(A, P, T, L)` resource limits, and the four litmus domains).

## Required deliverable (`docs/research/responses/H1-weak-constraint-relational-language.md`)

A crisp, self-contained formal specification (target 3–5 pages, zero dead prose) with five concrete parts:

1. **Core language and operational semantics.**
   - Define the **state** (finite attention buffer `A` + finite writable paper constraint store `P` over a fixed finite symbol alphabet) and the **program/library** (finite description budget `L` of small memorized local relation tables and guarded local constraint-propagation / narrowing / rewrite rules — e.g., resource-bounded CHR / propagator rules / relational clauses).
   - **Strict weakness constraints:**
     * **No domain primitives:** no built-in arithmetic, numeric order, digit succession, or domain-specific operations.
     * **No hidden search or free unification:** no unbounded backtracking, no global constraint solver, no free associative-commutative matching over unbounded paper. Every match, lookup, link, cell allocation, scope branch/discharge, and scheduling step must be explicit, local, bounded-arity, and charged to `(A, P, T, L)`.
     * **No register-assembly drift:** no manual register-index allocation, no jump-offset spaghetti, no imperative instruction soup. Rules must be declarative, compositional, alpha-renamable units over local constraint patterns and named ports/wires.
     * **Explicit operational determinism/scheduling:** specify a clean, bounded, paid rule-activation mechanism (no "free scheduler" magic).

2. **Soundness, narrowing contract, and Firewall Theorem.**
   - Connect the operational transitions directly (not just in prose!) to the semantic narrowing invariant from `R0`: every committed rule preserves true completions (`Ω ∩ γ(s') = Ω ∩ γ(s)`), case splits cover `Ω ∩ γ(s)`, refutations discharge empty branches, and finite size-bounded coverage is explicit.
   - Prove the **Runtime Firewall Theorem**: execution depends solely on the public prompt inscription and the fixed library, with zero access to the offline semantic verifier or hidden truth oracle.

3. **Exact compositional structure for uniform library learning (`H2` interface).**
   - Define precisely what a **skill** is in this language (a named, parameterized, reusable relational rule / sub-network with an explicit observable interface and checked contract), how one skill invokes or composes with another, and why two skills with the same relational structure are canonically identifiable up to port/variable renaming.
   - Specify the exact **compositional / compression primitives** (e.g., rule anti-unification, sub-network factoring, directional specialization / mode inversion, small-table extraction) that a **single uniform library learner** in `H2` will use — demonstrating why bespoke algorithm-shape generators (`scan`, `loops`, `orbit`, etc.) are structurally unnecessary and have no slot in the architecture.
   - Note explicitly how **cognitive load** (including repetition discounting for repeated local rule firings and familiarity/sub-skill credit) attaches cleanly to rule firings and table probes without needing power-of-two VM register counters.

4. **Anti-cheating audit (adversarial self-test).**
   - Prove that a learner cannot cheat the formalism by:
     * collapsing an entire bounded task into a single giant lookup table or monolithic rule (explicit capacity/width/cost barriers under `(A, P, T, L)`),
     * smuggling hidden search, unbounded matching, or free scheduling inside a rule guard,
     * hiding task-specific decompositions in the input specification.

5. **Four litmus encodings (feasibility sanity check, NOT generator templates).**
   - Show concisely how all four litmus domains from `R0` express naturally inside this **single** language within explicit finite `(A, P, T, L)` bounds, highlighting exact reuse across directions/tasks:
     1. **Multi-directional arithmetic:** addition, missing addend, subtraction (reusing the same local column-carry relation!), and multiplication / division with remainder.
     2. **Size-bounded primality & divisors through `N`:** both single-number trial checking and on-paper sieve/crossing grid up to explicit bound `N`.
     3. **Non-arithmetic geometric reasoning:** Euclid I.1 (construction) and I.27 (scoped hypothesis + contradiction discharge).
     4. **Non-arithmetic diagrammatic rewriting:** ZX spider fusion (local graph rewrite under finite phase table).

## Acceptance standard (adversarial gate)

`H1` will be **rejected on sight** if:
- Constraint narrowing appears only in prose while execution is secretly an imperative register machine or Turing-tape assembly language;
- Any rule hides unbounded pattern matching, global search, free scheduling, or built-in domain operations;
- Skills are not genuinely compositional, alpha-renamable relational units ready for a single uniform library learner in `H2`;
- The formalism is bloated with epicycles or special cases for individual litmus domains.

## Consumed by

- **H2:** A single uniform library-learning algorithm directly over `H1`'s constraint-relational language (validated end-to-end on a clean vertical slice, with zero held-out candidate screening and zero exercise subsampling).
