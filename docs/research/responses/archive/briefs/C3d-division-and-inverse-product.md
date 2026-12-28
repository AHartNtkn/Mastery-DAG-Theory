# C3d. Quotient-remainder and inverse-product skill discovery

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 3d.** Working [tentative C3d baseline](../construction/C3d-division-and-inverse-product.md) (Revision 1, audited by orchestrator) is in place. Addresses Gap #2 identified in the [S1 Grade 4 probe](../construction/S1-c123-grade4-probe.md): Unit 5 division (`exact division`, `division with remainder`), Unit 1 `multiplicative comparison`, and Unit 6 `improper → mixed`.

## Inputs

- Closed tentative baselines [C1](../construction/C1-semantic-relational-input.md), [C2](../construction/C2-bounded-cognitive-machine-and-skills.md), [C3a](../construction/C3-finite-slice-skill-discovery.md), [C3b](../construction/C3b-compositional-skill-discovery.md), [C3c](../construction/C3c-structured-and-unary-discovery.md), and [C5](../construction/C5-mode-aware-mastery-dag-and-scaling.md).
- Grade 4 division & fraction task definitions in [`scripts/reference_grade4/grade4_c1.py`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py).

## Core question and constraints

How can a **100% domain-independent** discovery mechanism on the zero-ALU `C2` machine—reusing previously discovered `C3a/C3b/C3c` skills (`Add`, `Sub`, `Mul`, `Order`, `Succ`) with **zero hardcoded long-division or repeated-subtraction templates**—discover and certify **two-output quotient–remainder / inverse-fold skills**?

Specifically, given a `C1` two-word-to-two-word (or inverse-of-binary-fold) task such as Euclidean division $(n, d) \mapsto (q, r)$ satisfying $n = dq + r \land 0 \le r < d$:

1. **General relational mechanism (no division templates):** Discover a terminating iterative loop over already-discovered partial operations (e.g., iterating a prepared partial transition $r \mapsto g_d(r)$ while updating a second accumulator $q \mapsto h(q)$ until a structural exit/guard holds, and/or place-value shifted partial-quotient reduction when repeated single-step subtraction would exceed `T` at wider dividends!), verifying every output tuple against `C1`’s offline verifier.
2. **Compositional reuse across Unit 1, Unit 5, and Unit 6:** Derive **exact division** ($d \cdot ? = n$), **multiplicative comparison**, and **improper → mixed** ($(n, d) \mapsto (q, r, d)$) cleanly via `C3c`-style projection/composition over the discovered `(q, r)` skill—never writing separate bespoke solvers for each!
3. **Honest `(A, P, T, L)` resource & width bounds:** Report exact `C2` binary execution costs, width generalization past training bounds (e.g., training on small dividends/divisors and verifying held-out cases like `14/3 → (4, 2)`, `105/8 → (13, 1)`, `7/5 → (1, 2, 5)`, `96/4 → 24`, `372/6 → 62`), and exact tick/paper horizon where repeated subtraction gives way to place-value/shifted quotients if applicable.

## Closing deliverable

A concise formal specification (~200–270 lines) + fast `/tmp` Python verification on exact zero-ALU `C2` binary images covering:
- `Division with remainder` (held-out width generalization including 3-digit dividends such as `105/8 → (13, 1)`),
- `Exact division` & `multiplicative comparison` (`12/3 → 4`, `96/4 → 24`, `372/6 → 62`),
- `Improper → mixed` (`7/5 → (1, 2, 5)`, `29/4 → (7, 1, 4)`),
- Digit-renaming control + targeted firewall check + `C5` Mastery DAG solve showing the multi-level prerequisite edges (`Add/Sub → DivRem → ExactDiv, ImproperToMixed`).

## What the next milestone consumes

Sol integrates `C3d` into `src/mastery_dag/c123/`, unlocking Unit 5 + remaining Unit 1/6 tasks, before [C3e] tackles list-emitting iteration (`Div`, `PrimeUpTo` sieve) and extremal divisibility (`GCF`, `LCM`, fraction reduction).

## Pass / fail gate

- **Pass:** Discovers `(q, r)` division from bare `C1` semantics + frozen `C3a/C3b/C3c` skills with zero division templates, generalizes cleanly to held-out 3-digit dividends within zero-ALU `C2` `(A, P, T, L)` budgets, composes directly into `ExactDiv`, `MultComp`, and `ImproperToMixed`, passes digit-renaming & firewall checks, and yields clean `C5` prerequisite edges.
- **Fail:** Hardcodes division or repeated subtraction, fails on 3-digit dividends like `105/8` or `372/6`, or requires bespoke per-task solvers for exact division or improper-to-mixed.
