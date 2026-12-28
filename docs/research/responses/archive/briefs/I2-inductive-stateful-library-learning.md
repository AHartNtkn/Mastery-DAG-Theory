# I2. Uniform Inductive and Stateful-Recursive Library Learning

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open research brief (strictly domain-agnostic; builds on settled [H1](../construction/H1-weak-constraint-relational-language.md), [H2](../construction/H2-uniform-library-learning.md), and [I1](../construction/I1-external-paper-focus-and-cognitive-semantics.md)).

## Motivation

Empirical evaluation of the frozen `H2` uniform library learner (`src/mastery_dag/h2/`) on multi-task corpora containing both finite symbol relations and recursive multi-step sequence transformations exposed **four concrete, 100% domain-agnostic architectural bottlenecks** — even when valid `H1` solutions exist well within `(A=8, P, T, L)` and achieve 100% held-out generalization:

1. **Unfiltered branch search starves multi-step composition and recursion (0 / 100,000 charges reached `joins` or `recursive`):**
   - On recursive sequence tasks, **99.5% of the 100,000-step Wake budget** was exhausted inside Step 3 `cases` (`51k–92k` charges in `_reuse` enumerating compatible port prefixes before applying the `fresh`-wire filter, plus `7k–48k` charges in `_elementary` enumerating constructor wirings before filtering by target sort).
   - Step 4 `joins`, `_cover`, `_latent_completions`, and `recursive` received literally **zero** charges.
2. **Memo-table recursion fails whenever intermediate sub-calls are absent from training rows:**
   - `H2` currently evaluates a candidate recursive call `entry(sub_prompt)` during search by looking up `sub_prompt` in the active training batch's memoized answers.
   - On realistic training sets of recursive sequence/tree transformations, **55–65% of intermediate recursive sub-calls do not appear as standalone training examples**, rendering valid recursive programs structurally unreachable by memo-table lookup — even when the base case is already known and the candidate recursive program itself terminates inductively down to the base case!
3. **`entry`-only recursion forbids private recursive helpers and forces public `Request -> Response` wrapping:**
   - Because `H2` only permits `entry` to recurse, every recursive call must construct a whole public `Request` wrapper and project out of a whole public `Response` wrapper (preventing field-level demand propagation into recursive calls).
   - Worse, natural recursive procedures with a small bounded internal state / accumulator / cursor (e.g., `(State, Seq1, Seq2) -> SeqOut` or `(State, Focus1, Focus2) -> SeqOut` where `State` is a tiny enum/Bool) cannot be invented as private recursive helpers — forcing either non-discovery or bloated 24–27 box double-recursion through `entry`.
4. **Flat 10-arm public routing caps curricula at ~9–10 tasks (plus redundant Sleep pool bloat):**
   - `H1` caps each individual definition at 10 clauses, and `H2`'s public router puts all tasks into one flat top-level `entry` definition; task #10+ spills into an unrouted `ELSE` fallback union instead of a balanced multi-level dispatch tree scaling cleanly to 100–1,000 tasks.
   - Meanwhile, Sleep currently emits dozens of nearly redundant single-box refactorings of already-covered tasks, bloating `H3`'s candidate pool without adding genuinely distinct compositional decompositions.

## Inputs

- Settled [H1](../construction/H1-weak-constraint-relational-language.md), settled [H2](../construction/H2-uniform-library-learning.md), draft [I1](../construction/I1-external-paper-focus-and-cognitive-semantics.md), and `src/mastery_dag/h2/` (`model.py`, `reuse.py`, `search.py`, `joins.py`, `sleep.py`, `learner.py`).
- `AGENTS.md` Rules 1–13 and [research charter](../../../charter.md).

## Required Deliverables (write to `docs/research/responses/I2-inductive-stateful-library-learning.md`)

Design a **single, uniform, strictly domain-agnostic** upgrade to `H2` (ZERO task templates, ZERO hand-coded algorithm shapes like `scan`/`orbit`/`carry`, ZERO held-out leakage, ZERO exercise subsampling!) resolving all four bottlenecks from first principles:

1. **Scalable Multi-Level Public Routing & Lean Candidate Pool Discipline:**
   - Specify a clean deterministic hierarchical dispatch tree (valid under H1's 10-arm-per-def cap) routing up to $10^k$ tasks (e.g., 100 tasks in 2 levels, 1,000 in 3 levels) cleanly without union fallback, preserving exact per-task immutability and CEGIS counterexample isolation.
   - Specify clean structural dominance/deduplication rules for Sleep so the frozen candidate pool passed to `H3` stays compact and structurally diverse (eliminating strictly dominated redundant variants).
2. **Filtered, Demand-Driven, Budget-Balanced Wake Search (Ending Step 3 Starvation):**
   - Diagnose the exact combinatorial blowups in `reuse.py` and `search.py` (pre-filter vs. post-filter enumeration, unbounded depth-first Step 3 recursion) and replace them with a clean, exact typed/fresh-wire-indexed, budget-stratified (or interleaved/iterative-deepening) Wake schedule where projections, reuse, case-splitting, joins, and recursive synthesis each get guaranteed, focused search effort without wasteful irrelevant wirings!
3. **Inductive Recursive Synthesis Without Requiring Intermediate Training Memos:**
   - Replace memo-only recursive evaluation with a sound, terminating, domain-agnostic **inductive execution / base-then-step synthesis** mechanism:
     * Show how a candidate recursive definition (or clause) is evaluated directly in `H1` on training examples using the already-synthesized base arm(s) + well-founded structural/length/cursor decrease (so missing intermediate sub-calls are computed inductively by the candidate itself, NEVER requiring every sub-call to appear in the training table!).
     * Specify cleanly how CEGIS handles partial/wrong base arms, non-terminating/exhausting candidates, and bidirectional inverse reuse of learned recursive relations.
     * Keep synthesis strictly tractable (NO brute-force program enumeration over all $L$-byte programs!).
4. **Domain-Agnostic Private Recursive Helpers (Including Bounded Discrete State & Flat/Focus Sequences):**
   - Show how Wake (and/or Sleep) can cleanly synthesize **private recursive helpers** directly on internal sub-sorts (e.g., `(Seq, Seq) -> Seq`, `(Focus, Focus) -> Seq`, or `(State, X, Y) -> Z` with an inferred tiny discrete enum/Bool state `|State| <= k`!) WITHOUT forcing `Request -> Response` wrapping and WITHOUT domain-specific templates!
   - Specifically analyze **how the learner discovers a needed bounded state/accumulator `State` from observational failure** (e.g., when a stateless recursive hypothesis fails CEGIS or exhibits Myhill-Nerode / residual-equivalence classes on suffixes/tails, inducing a minimal finite state sort `State` directly from the observational quotient — a 100% general, domain-agnostic automaton/relational principle!).
   - Show cleanly how `I2` operates over **both** `H1` trees AND `I1`'s flat symmetric sequences/focuses (`End_L`/`End_R`, `Move_L`/`Move_R`, `Seek`), explaining why symmetric flat sequences dramatically shrink synthesis depth and box count!
5. **Abstract End-to-End Walkthroughs & Tractability Bounds (Domain-Agnostic):**
   - Trace `I2` step-by-step (with explicit search-work counts, zero handwaving!) on THREE abstract benchmarks — ALL starting from an empty base library with **incomplete intermediate sub-call coverage** ($\ge 50\%$ of intermediate sub-calls absent from training rows!):
     1. **Stateless binary sequence recurrence** (e.g., pairwise symbol-table map over two flat sequences of length 1–3, testing generalization to length 4–5).
     2. **Stateful binary sequence recurrence** (e.g., right-to-left pairwise symbol-table sweep with a latent 2-state carry/transition — Walkthrough B of `I1` — discovering the 2-state private recursive helper automatically from observational residual splitting without any hint!).
     3. **Bidirectional boundary operation + 15-task multi-level routing** (showing forward/inverse reuse on a flat sequence + clean 2-level routing beyond H1's 10-arm cap).

## Downstream Consumer

- Directly specifies the next-generation uniform learner `H2v2` / `I2` (strictly audited before any implementation!).
