# G6. Domain-Agnostic Synthesis Designs for Coverage and Compositional Reuse

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone G6 — Problem 3 from the `G3` full Grade 4 DAG audit; final data-collection study prior to unified design decision).

## Objective failures observed in `G3` and `G4`

Under the unmodified `G1` universal synthesizer on the 93-family symbolic Grade 4 corpus ([G3](../construction/G3-apex-grade4-vs-math-academy.md), [G4](../construction/G4-reuse-duplication-and-identity.md)):

1. **35 of 93 symbolic tasks produced zero generalizing implementations** on disjoint fitting / unseen held-out splits—including tasks that are straightforward compositions of already-learned skills (`EstimateDifference`, `EstimateProduct`, `EstimateQuotient`, `SimplifiedFractionProduct`, `RectSideFromPerimeter`), multi-way conditionals (`MixedSubtract`, `AngleType`, `TriangleByAngle`, `TriangleBySide`, `QuadrilateralType`, `UnitKind`, `UnitConversion`), compound-token relations (`DecimalOrder`, `DecimalSum`, `FractionToDecimalFull`, `DecimalToFractionFull`, `MixedToDecimal`), sequence/recurrence tasks (`ListMultiples`, `PatternGenerate`, `PatternRecognize`, `RepeatedAddition`, `RepeatedSubtraction`), position-indexed tasks (`DigitAtPlace`, `RoundAtPlace`, `EstimateSumAtPlace`, `StripTrailingZeros`, `WideExpand`, `WideContract`, `BorrowAcrossPlaces`), and three tasks (`regroup`, `standard_to_expanded`, `expanded_to_standard`) that passed earlier in `G1` Rev 2 but failed on `G3`'s disjoint split.
2. **7 of the 9 isolated skills in `G3`** (`Fraction to decimal`, `Decimal to fraction`, `Decimal Compare`, `Decimal Hundredths`, `Digit Value`, `Fraction As Quotient`, `Round to hundreds`) had **zero** compositional implementations calling another skill, leaving no prerequisite edges for the DAG optimizer to even consider.

## Non-negotiable constraints

- **Strictly domain-agnostic:** ZERO Grade-4-specific rules, templates, constants, or task names. Every competing synthesis extension must be a clean, general operation or search strategy over `C1` public incidence graphs and verified lower-rank library skills.
- **Strict held-out generalization gate:** Every claimed implementation must compile to relocatable `C2`, pass `G1 §3` uniform invocation verification, and pass **100%** of both fitting and disjoint unseen held-out prompts (where every free input field varies independently). Reject memorization/overfitting!
- **Validate on BOTH Grade 4 AND a non-arithmetic control suite:** Every rival synthesis design must be tested on both the 35 missing Grade 4 tasks (+ 7 isolates) AND a clean non-arithmetic symbolic/graph control suite (delimited records, symbolic sequences/recurrences, multi-class symbolic classification) to prove genuine domain generality.
- **Data collection only (no repo code changes):** Do NOT edit `src/` or `scripts/`. Keep all prototypes in `/tmp/`, stay strictly under `4 GiB` RSS, and write plain, jargon-light analysis.

## Inputs

- [G1 Rev 2](../construction/G1-universal-non-template-synthesis.md), [G3 Grade 4 Audit](../construction/G3-apex-grade4-vs-math-academy.md), [G4 Reuse & Identity](../construction/G4-reuse-duplication-and-identity.md), [G5 Load & Granularity](../construction/G5-acquisition-load-and-granularity.md)
- Current synthesizer in `src/mastery_dag/apex/synthesis/` and benchmark definitions in `scripts/run_apex_grade4_full.py`.

## Required deliverables

Write a concise, evidence-backed comparative report at `docs/research/responses/G6-domain-agnostic-synthesis-coverage.md` with reproducible `/tmp` scripts delivering:

1. **Exact Mechanical Failure Taxonomy of All 35 Missing Tasks + 7 Non-Compositional Isolates (Zero Guessing):**
   - Diagnose and verify the *exact* reason each of the 35 tasks failed (and why each of the 7 isolates lacked a compositional alternative): search/beam truncation, missing exposure of expression-built callees, `<= 3`-output conditional-split restriction, disjoint-split input/witness differences (explaining `regroup`/`standard_to_expanded`/`expanded_to_standard`), or genuine absence of a general structural combinator (internal delimiter split, indexed word access, sequence unfold/recurrence, etc.).
2. **Comparison of 4 Strictly Domain-Agnostic Synthesis Designs (Ablated Cleanly):**
   - **S0 (Search & Exposure Cleanup — ZERO new IR/combinators):** Lift artificial search limits within the existing `G1` grammar (exposing expression-built skills as callees, lifting the `<= 3`-class split cap / enabling general value-arm conditional branches, lifting depth-3 `basic`-only restriction, fixing beam/split bottlenecks). Measure exact gain with zero added machinery.
   - **S1 (+ Generic Delimiter Split / Join & Indexed Position Word Combinators):** Domain-independent operations over any observed internal separator symbol in a word (split into prefix/suffix, join on separator, index/trim relative to word ends or separator). Stress-test for overfitting and test on non-arithmetic delimited-record controls.
   - **S2 (+ Generic Sequence Unfold / Recurrence Discovery over Verified Library Skills):** Domain-independent list-generation (`unfold(seed, step_skill, count)`) and recurrence detection (`y_{i+1} = f(y_i, c)`) over verified library skills. Test on both Grade 4 sequence tasks and non-arithmetic symbolic sequence controls.
   - **S3 (+ Multi-Predicate Decision Trees / Richer Guarded Composition):** Domain-independent multi-branch conditional trees over library comparisons/predicates (handling `> 3` classes, compound guards, and general computed arms). Test on both Grade 4 classification/conditional tasks and non-arithmetic classification controls.
3. **Side-by-Side Empirical Coverage, Generalization, Compositional Reuse, & Honesty Table:**
   - Report exact held-out pass counts (out of 93 Grade 4 tasks), exact newly compositional implementations among the 7 isolates, exact non-arithmetic control pass counts, synthesis wall times, peak RSS (`< 4 GiB`), any overfitting counterexamples caught, and **honestly list every task that STILL fails** under clean domain-agnostic synthesis and why!
