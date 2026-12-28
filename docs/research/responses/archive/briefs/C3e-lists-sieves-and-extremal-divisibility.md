# C3e. List-emitting iteration, paper elimination, and extremal divisibility

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 3e.** Working [tentative C3e baseline](../construction/C3e-lists-sieves-and-extremal-divisibility.md) (Revision 1, audited by orchestrator) is in place. Addresses the final two gaps (#3 and #4) identified in the [S1 Grade 4 probe](../construction/S1-c123-grade4-probe.md), closing the remaining 5 of 31 Grade 4 benchmark families: `GCF`, `LCM`, `Fraction reduction`, exhaustive `Div(n ≤ 100)`, and batch `PrimeUpTo(100)`.

## Inputs

- Closed tentative baselines [C1](../construction/C1-semantic-relational-input.md), [C2](../construction/C2-bounded-cognitive-machine-and-skills.md), [C3a](../construction/C3-finite-slice-skill-discovery.md), [C3b](../construction/C3b-compositional-skill-discovery.md), [C3c](../construction/C3c-structured-and-unary-discovery.md), [C3d](../construction/C3d-division-and-inverse-product.md), and [C5](../construction/C5-mode-aware-mastery-dag-and-scaling.md).
- Remaining 5 families in [`scripts/reference_grade4/grade4_c1.py`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py).

## Core question and constraints

How can a **100% domain-independent** discovery layer on the zero-ALU `C2` machine—reusing previously discovered `C3a–C3d` skills (`Add`, `Sub`, `Mul`, `Order`, `DivRem`, `ExactDiv`, `Prime`) with **zero hardcoded Euclidean-GCD, fraction-reduction, divisor-scan, or sieve templates**—discover and certify:

1. **Iterated two-word reduction / fixed-point skills (unlocking `GCF`, `LCM`, and `Fraction reduction`):**
   - Discover a terminating recurrence updating a pair of words `(u, v) → (v, p(u, v))` using an already-discovered binary word operation (such as the second output of `DivRem`) until a structural stopping condition (`v = 0`), then automatically compose `LCM` and `Fraction reduction to lowest terms` via `C3c`-style multi-field dataflow over `GCF`, `Mul`, and `ExactDiv`!
2. **Bounded finite list-emitting iteration & paper-state elimination (unlocking exhaustive `Div(n ≤ 100)` and batch `PrimeUpTo(100)`):**
   - Discover a certified bounded-domain scan/filter or paper-marking elimination schedule emitting exact duplicate-free canonical lists on zero-ALU `C2`, directly comparing **paper-sieve elimination vs. iterated single-query filtering** under explicit `(A, P, T, L)` budgets in `C5`!

Requirements:

- **Zero domain smuggling:** No hardcoded Euclidean algorithm, `lcm = ab/gcd`, reduction formula, or pre-labelled sieve; every recurrence, filter, and composition must be discovered strictly from `C1` finite-slice semantics + frozen `C2` skills.
- **Width generalization & honest limits:** `GCF`, `LCM`, and `Fraction reduction` must generalize past their small training slices (e.g., to `6/8 → 3/4`, `18/24 → 3/4`, `42/56 → 3/4`, `0/8 → 0/1`, `GCF(48, 18) = 6`, `LCM(12, 18) = 36`); `Div(n)` must pass all `1 ≤ n ≤ 100` (including `84` and `1`); `PrimeUpTo(100)` must pass exact batch equality with all 25 primes through `100` within `(A, P, T, L)`. State any honest resource/paper boundaries transparently.

## Closing deliverable

A concise formal specification (~220–280 lines) + fast `/tmp` Python verification on exact zero-ALU `C2` binary images covering all 5 families (`GCF`, `LCM`, `Fraction reduction`, `Div(n ≤ 100)`, `PrimeUpTo(100)`), digit-renaming + firewall controls, and a `C5` Mastery DAG solve showing both the deep arithmetic chain (`Add, Sub → DivRem → GCF → LCM, FractionReduction`) and the paper-vs-time tradeoff for `PrimeUpTo(100)`!

## What the next milestone consumes

Sol integrates `C3e` into `src/mastery_dag/c123/`, and we re-run the complete theory-derived [`S1`](S1-scale-and-realism-grade4.md) Grade 4 stress-test across all 31 benchmark families + unified `C5` Mastery DAG construction!

## Pass / fail gate

- **Pass:** Discovers all 5 remaining families on zero-ALU `C2` with zero domain templates, generalizes `GCF`/`LCM`/`Reduction` past training bounds, achieves exact coverage on `Div(n ≤ 100)` and `PrimeUpTo(100)`, passes renaming/firewall controls, and yields genuine multi-level `C5` prerequisite edges.
- **Fail:** Hardcodes Euclid's GCD, fraction reduction, or a sieve skeleton; fails held-out generalization or `0/8 → 0/1` edge case; or breaks `(A, P, T, L)` limits.
