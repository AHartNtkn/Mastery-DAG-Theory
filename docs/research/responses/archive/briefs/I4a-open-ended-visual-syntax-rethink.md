# I4a. Open-Ended Inquiry: Idealizing Human Visual Understanding of Written Syntax

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open-ended exploratory research brief (strictly domain-agnostic; governed by `AGENTS.md` Rules 1–14, especially Rule 14).

## Objective Problems Observed

When we represent written mathematical syntax inside our current bounded constraint-relational language ([H1](../construction/H1-weak-constraint-relational-language.md)), several cognitive-modeling distortions appear:
1. **Associative-tree distortion:** Representing flat written sequences as linked trees creates an artificial asymmetry where one end is $O(1)$ and the opposite end takes $O(n)$ steps and heap copying. In human cognition, flat written sequences are flat: accessing the first symbol and accessing the last symbol take the exact same effort.
2. **Lisp-style copying vs. persistent external paper:** Humans do not destructure and rebuild an entire written expression inside working memory just to inspect or extend one boundary or attend to one location on a page. Paper holds persistent marks outside working memory while attention tracks a tiny number of locations and symbols.
3. **Missing human visual advantages AND missing human visual limitations:**
   - Humans effortlessly leverage visual-spatial structure on a 2D surface (seeing ends, aligned rows/columns, above/below a separator, inside/outside an enclosure, salient landmarks) without pixel-level coordinate arithmetic.
   - Humans also face sharp visual-perceptual limitations (limited foveal capacity, subitizing limits of roughly 3–4 items, visual crowding in long ungrouped runs or deep nesting, inability to random-access index position $k$ in $O(1)$, alignment drift across long gaps without visual anchors/guides, non-destructive physical paper).
4. **Perceptual vs. deliberate cost distortion:** Moving one's eyes across external ink or retrieving a familiar fact does not have the same cognitive load as executing a multi-step compositional rule, yet naive step/row counting either overcharges scanning or makes an $R$-row memorized table look $10\times$ heavier than a multi-step procedure.

## Hard Constraints & Soundness Requirements

Any proposed idealization must satisfy:
- **Strict domain-agnosticism:** Pure general syntax/paper/visual-spatial representation—zero domain-specific primitives or hardcoded curriculum rules.
- **Honest bounded cognition:** Explicit, tamper-proof limits on attention (`A`), external paper/space (`P`), time (`T`), and library size (`L`), with zero hidden RAM/random-access loopholes and zero uncharged infinite scanning.
- **Soundness & bidirectionality:** Preserves exact relational semantics (Preservation Theorem), zero oracle/hidden-meaning leakage (Runtime Firewall Theorem), and natural bidirectional use where the underlying relation is bidirectional.
- **Downstream learnability & DAG pricing:** Must support automated uniform library learning (without an unsearchable combinatorial blowup) and exact monotone cognitive-load pricing in `H3`.

## Open-Ended Research Question (Non-Binding Direction)

An illustrative aesthetic direction we have been wondering about is idealizing human visual syntax manipulation through qualitative geometric or projective-incidence structures (rather than pixel-level computer vision or Lisp trees). **Treat that strictly as a non-binding illustration, not a constraint.**

You are explicitly invited to **challenge our framing**, reject existing `H1`/`I1` assumptions or projective geometry if something cleaner exists, and recommend **whatever mathematical idealization of human visual syntax (capturing both its advantages and its limitations)** you judge strongest from first principles for the Mastery DAG project.

## Deliverable (write to `docs/research/responses/I4a-open-ended-visual-syntax-rethink.md`)

1. Your honest diagnosis of what is fundamentally right and fundamentally wrong with how `H1`/`I1` model written syntax and human visual perception.
2. Your strongest first-principles recommendation (from any mathematical tradition—projective/incidence geometry, planar/topological graphs, visual-chunking/aperture automata, relational 2D syntax, or a synthesis), clearly explaining the trade-offs, where human visual advantages live, where human visual limitations live, and why it beats alternatives.
3. A crisp formal core (or sharp feasibility/obstruction boundary) showing how it meets the hard soundness, resource, and learnability constraints—plus 1–2 concrete abstract examples contrasting it against `H1`.
