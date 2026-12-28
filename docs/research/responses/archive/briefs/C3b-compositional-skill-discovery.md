# C3b. Compositional and iterative skill discovery on finite slices

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 3b.** Working [tentative C3b baseline](../construction/C3b-compositional-skill-discovery.md) (Revision 1, audited by orchestrator; pending Sol production verification) is in place. Extends [C3a](../construction/C3-finite-slice-skill-discovery.md) (direct relational quotient discovery) to non-regular, multi-level skills over [C1](C1-semantic-relational-input.md) and [C2](C2-bounded-cognitive-machine-and-skills.md).

## Inputs

- Closed tentative baselines [C1](../construction/C1-semantic-relational-input.md), [C2](../construction/C2-bounded-cognitive-machine-and-skills.md), and [C3a](../construction/C3-finite-slice-skill-discovery.md).
- [Research charter](../../../charter.md) and [relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) (§§2–5).

## Core question and constraints

[C3a](../construction/C3-finite-slice-skill-discovery.md) derives single-pass finite-state relational transducers (`Add`, `Sub`, missing-addend) and depth-2 factored decision tables (`Prime ≤ 100`), hitting a hard horizon at $N = 101$ and unable to derive multi-digit multiplication, trial division, exhaustive divisors, or paper sieves. How can a **domain-independent** discovery procedure on the zero-ALU `C2` machine **compose previously discovered `C2` skills and bounded paper state** to discover genuinely non-regular, multi-level skills—creating real prerequisite depth without smuggling multiplication, division, or sieve templates?

Requirements:

1. **Zero domain-specific templates or ALU cheating:** Discovery sees only `C1` finite-slice semantics (offline verifier + public incidence grammar), the zero-ALU `C2` machine `(A, P, T, L)`, and previously discovered `C2` skills in the library (e.g., `Add`, `Sub`, `Succ`). No hardcoded partial-product loop, long-division skeleton, or sieve skeleton.
2. **Genuine multi-level skill reuse:** Higher-level discovered skills must call or reuse lower-level discovered skills (`C2` call/table reuse charged honestly under `(A, P, T, L)`), producing non-trivial paired-replay deltas $\Delta = (A, P, T, L)_{\text{without}} - (A, P, T, L)_{\text{with}}$ for [C5](C5-mode-aware-mastery-dag-and-scaling.md).
3. **Honest tractability & scope boundaries:** Every search bound, curriculum-bootstrapping order, and scalability limit must be measured and stated explicitly—never hidden behind brute-force fantasies.

## Closing deliverable

A clean, minimal formal specification of `C3b` compositional/iterative discovery + in-memory Python verification on the exact zero-ALU `C2` machine testing two falsifiers:
- **Multi-digit `Mul` generalization falsifier:** Starting from bare `C1` `Mul(x, y, z)` plus the frozen `C3a`-discovered `Add` library (zero multiplication templates), discover a `C2` multiplication library on width $\le 2$ inputs, freeze it, and verify **100% exact coverage on width-3 × width-2 (or 3-digit) held-out inputs** reusing discovered `Add` skills with zero runtime verdict leakage.
- **Beyond-lookup non-equational falsifier (`N ≥ 101`):** Discover a certified zero-ALU `C2` skill library for `Prime(n)` beyond `C3a`’s $N = 101$ horizon (e.g., $0 \le n \le 120$ or $200$) and/or `Div(n, d)` / batch `PrimeUpTo(h, n)` via genuine compositional iteration (such as composed decimal division/remainder or paper-state elimination), demonstrating honest resource tradeoffs under `(A, P, T, L)`.

## What the next milestone consumes

[C5](C5-mode-aware-mastery-dag-and-scaling.md) consumes the multi-level `C3a + C3b` skill libraries and their paired replay deltas to construct genuine multi-edge mastery DAGs on Grade 4 arithmetic and number theory.

## Pass / fail gate

- **Pass:** Passes the frozen `Mul` width-generalization falsifier by genuinely reusing discovered `C3a` skills, breaks `C3a`’s $N = 101$ horizon on `Prime` or `Div` with a genuinely iterative/compositional zero-ALU `C2` library, passes `C1`’s hidden-predicate firewall check, and uses zero hardcoded arithmetic/sieve templates.
- **Fail:** Relies on hardcoded partial-product/division/sieve skeletons, overfits fixed widths without generalizing, leaks offline verifier bits to runtime, or produces unrunnable brute-force search bounds.
