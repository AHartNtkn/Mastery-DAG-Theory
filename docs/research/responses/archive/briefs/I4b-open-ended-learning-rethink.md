# I4b. Open-Ended Inquiry: Uniform Library Learning Over Bounded Relational Networks

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open-ended exploratory research brief (strictly domain-agnostic; governed by `AGENTS.md` Rules 1–14, especially Rule 14).

## Objective Problems Observed

Empirical evaluation of our settled uniform Wake–Sleep learner ([H2](../construction/H2-uniform-library-learning.md), `src/mastery_dag/h2/`) on multi-task relational corpora containing both finite symbol tables and multi-step recursive sequence transformations exposed four concrete, domain-agnostic failures—even when compact, generalizing `H1` solutions exist well within `(A=8, P, T, L)`:

1. **Search starvation before composition/recursion:** On multi-step recursive tasks, ~99.5% of a 100,000-step search budget was consumed enumerating irrelevant branch wirings before multi-step joins or recursion received a single expansion.
2. **Incomplete intermediate sub-call coverage:** Realistic training corpora omit 55–65% of the intermediate recursive sub-calls generated during execution. Any synthesis mechanism that depends on looking up intermediate recursive answers in the training table structurally cannot discover valid recursive procedures.
3. **Inability to invent private recursive sub-skills (including bounded internal state):** Restricting recursion to the fixed top-level public entry wrapper blocks clean recursive helpers on internal sub-sorts and blocks recursive procedures that require a small internal discrete state or accumulator (forcing either non-discovery or heavily contorted workarounds).
4. **Multi-task scaling & candidate-pool bloat:** Flat 10-arm top-level routing breaks past ~9–10 tasks (target curricula have 50–150+ tasks), while Sleep currently produces dozens of near-duplicate library variants that bloat downstream DAG optimization without adding structurally distinct decompositions.

## Hard Constraints & Soundness Requirements

Any recommended learning architecture must satisfy:
- **Zero disguised hardcoding:** Strictly domain-agnostic—no hand-coded algorithm-shape generators (`scan`, `loop`, `carry`, `orbit`, etc.) and no task-specific templates.
- **100% honest evaluation:** No exercise subsampling, no held-out data leakage during learning or candidate selection, and full independent execution verification in `H1` (or its visual-spatial successor).
- **Tractability & genuine compositional discovery:** Must scale to 50–150+ tasks, learn finite tables and multi-step/stateful recursive procedures from incomplete training sets, exploit bidirectional/inverse reuse, and output a compact, structurally diverse candidate library pool for `H3`.

## Open-Ended Research Question (Non-Binding Direction)

We do **not** prescribe a specific learning paradigm or patch set on top of `H2`. You are explicitly invited to **challenge `H2`'s entire search/architecture**—whether the strongest answer is a clean redesign of Wake–Sleep, version-space / e-graph / observational equivalence synthesis, inductive logic / relational programming, bottom-up + top-down bidirectional search, automaton/transducer inference, or an entirely different paradigm that fits our bounded relational execution model cleanly.

## Deliverable (write to `docs/research/responses/I4b-open-ended-learning-rethink.md`)

1. Your blunt diagnosis of why `H2` hits these four walls structurally (separating minor implementation inefficiencies from fundamental architectural mismatches).
2. Your strongest first-principles recommendation for the learning architecture—explaining clearly how it resolves all four objective failures without templates, shortcuts, or intractable brute force.
3. Honest scope boundaries, computational bottlenecks, and risks (including what kind of input representations—flat/visual-spatial vs. trees—materially change learnability), plus concrete abstract examples showing why the proposed architecture succeeds where `H2` stalled.
