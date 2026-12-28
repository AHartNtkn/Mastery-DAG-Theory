# I1b. Visual-Spatial and Projective-Incidence Model of Written Syntax

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open research brief (strictly domain-agnostic; extends [I1](../construction/I1-external-paper-focus-and-cognitive-semantics.md) and [H1](../construction/H1-weak-constraint-relational-language.md)).

## Motivation

[I1](../construction/I1-external-paper-focus-and-cognitive-semantics.md) removed the worst Lisp-list asymmetry by introducing 1D flat written strips (`Word` / `Focus`) with symmetric $O(1)$ access to both ends. Yet the underlying reason flat strips felt right points to something deeper: **humans operate on written syntax through visual-spatial perception on a 2D surface—with specific geometric/perceptual advantages AND specific human visual limitations.**

Modeling paper as a 1D strip plus `TreeDecl` still misses essential properties of human visual syntax manipulation:
- **Visual-spatial advantages humans actually have:**
  1. **2D alignment & projective incidence:** Reading stacked aligned rows/columns in one vertical/horizontal glance (e.g., matching corresponding positions of two aligned strips, reading an annotation directly above/below a column, reading numerator/denominator across a horizontal bar, reading entries of a 2D grid or labeled diagram).
  2. **Symmetric salience of boundaries & landmarks:** Instant $O(1)$ access to left/right/top/bottom boundaries of a visual group, and visual pop-out / scan to salient landmarks (delimiters, bars, junctions) without counting indices.
  3. **Projective / topological invariance:** Humans do not perceive exact pixel coordinates; they perceive **incidence** (on the same row, column, line, or boundary), **order / betweenness** along an axis, **adjacency** (left/right/above/below), and **containment / grouping** (inside brackets/boxes, above/below a separator).
  4. **Non-destructive 2D writing:** Writing new marks in open spatial slots aligned with existing marks (above a column, below a line, extending an open end) without shifting or copying existing ink.
- **Visual-spatial limitations humans actually have (equally critical to model honestly!):**
  1. **Subitizing & crowding limits:** Humans can apprehend tiny groups ($\le 3$–$4$ items) and endpoints directly, **not** random-access index `a[17]` in $O(1)$. Unchunked long runs or deeply nested delimiters suffer visual crowding and require step-by-step scanning, external anchors (finger/pencil mark), or explicit visual grouping.
  2. **Foveal aperture (`A`):** Only a tiny number of simultaneous visual foci/anchors fit in attention at once.
  3. **Alignment drift over distance:** Maintaining vertical/horizontal alignment across long gaps without visual guides or local adjacency is error-prone or costly; physical paper space (`P`) and scan time (`T`) remain strictly bounded.

## Inputs

- Settled [H1](../construction/H1-weak-constraint-relational-language.md), draft [I1](../construction/I1-external-paper-focus-and-cognitive-semantics.md), and settled [H3](../construction/H3-coupled-mastery-dag-over-h1-h2.md).
- `AGENTS.md` Rules 1–13 and [research charter](../../../charter.md).

## Required Deliverables (write to `docs/research/responses/I1b-visual-spatial-syntax-model.md`)

1. **Consequential Architectural Comparison (Rule 5 — Compare Only Materially Distinct Paradigms):**
   Compare three concrete, domain-agnostic idealizations of human visual syntax perception (NO pixel-level computer vision, NO unrestricted 2D RAM):
   - **Option A — 1D Flat Strips + Trees (`I1` baseline):** `Word`/`Focus` + `TreeDecl` + `Ref`/`LINK`.
   - **Option B — Projective-Incidence / Order-Geometry Canvas:** Marks, lines/axes (rows/columns/rays), incidence (`on`), linear betweenness/order & immediate adjacency along an axis, containment/regions, bounded foveal anchors, and non-destructive spatial placement.
   - **Option C — Structured 2D Spatial Groups / Aligned Strips (Relational 2D Layout):** Composable 2D visual blocks (horizontal strips, vertical stacks with explicit edge/landmark alignment, separators/enclosures) with 4-way (`L/R/U/D`) boundary & neighbor focus, explicit crowding/subitizing limits, and non-destructive open-slot writing.
   Evaluate each cleanly on: (i) fidelity to human visual advantages AND limitations, (ii) relational bidirectionality, (iii) Preservation & Runtime Firewall soundness, (iv) `(A, P, T, L)` resource honesty, and (v) **learnability by a uniform library learner (`I2`)** (avoiding an unsearchable state explosion!).
2. **Recommended Formal Idealization (Syntax, Semantics, Cognitive Limits & Cost Model):**
   - Give the crisp, minimal formal specification of the winning idealization (showing explicitly how it subsumes `I1`'s 1D flat sequences as a clean special case!).
   - Formalize **human visual limitations** explicitly inside the operational semantics and cognitive-load model (subitizing/crowding threshold, no $O(1)$ arbitrary indexing, bounded foveal anchors, paid visual scan vs. deliberate rule firing, alignment/anchor cost).
   - Prove Preservation, Runtime Firewall, and strict finite resource bounds (zero random-access RAM or hidden-oracle loopholes!).
3. **Concrete Abstract Walkthroughs (Domain-Agnostic):**
   - **Walkthrough 1 (2D Aligned Dual-Strip Column Sweep):** Two aligned strips stacked vertically with a scratch/carry row above and result row below — showing how 2D spatial alignment + local 4-way focus + non-destructive writing eliminate artificial index/tree bookkeeping while honestly charging visual focus shifts, crowding/anchoring, and writes.
   - **Walkthrough 2 (Hierarchical 2D Visual Syntax — Bar / Enclosure / Crowding Contrast):** An abstract 2D structured expression (e.g., upper/lower regions separated by a bar, or nested enclosures) demonstrating both visual advantage (instant boundary/side access) AND visual limitation (deep nesting / ungrouped run forcing step-by-step anchored scanning rather than $O(1)$ jump).
4. **Handoff Contract to `I2` (Learnability Assessment):**
   - Identify the exact minimal primitive set `I2` must search over so visual-spatial focus & alignment remain **genuinely discoverable** without domain templates or combinatorial explosion.

## Downstream Consumer

- Directly informs whether the next engine generation adopts 1D `I1` or 2D visual-spatial `I1b`, and constrains `I2`'s synthesis primitives.
