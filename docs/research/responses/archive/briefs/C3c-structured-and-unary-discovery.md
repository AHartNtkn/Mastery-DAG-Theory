# C3c. Generalized k-state transducers and structured multi-field/tree composition

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 3c.** Working [tentative C3c baseline](../construction/C3c-structured-and-unary-discovery.md) (Revision 1, audited by orchestrator) is in place. Driven by the [S1 Grade 4 probe](../construction/S1-c123-grade4-probe.md), which showed 14 of 22 blocked Grade 4 families fail strictly because [C3a](../construction/C3-finite-slice-skill-discovery.md) is restricted to 2-word, 2-state, word-only transducers and has no multi-field or tree composition over discovered `C2` skills.

## Inputs

- Closed tentative baselines [C1](../construction/C1-semantic-relational-input.md), [C2](../construction/C2-bounded-cognitive-machine-and-skills.md), [C3a](../construction/C3-finite-slice-skill-discovery.md), [C3b](../construction/C3b-compositional-skill-discovery.md), and [C5](../construction/C5-mode-aware-mastery-dag-and-scaling.md).
- Diagnostic blockers from [S1 Grade 4 probe](../construction/S1-c123-grade4-probe.md) and [`scripts/reference_grade4/grade4_c1.py`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py).

## Core question and constraints

How do we generalize `C3`’s domain-independent discovery on the zero-ALU `C2` machine—with **zero domain-specific templates or Grade-4 hacks**—using two clean, general mechanisms:

1. **Generalized $k$-state relational quotient transducers:** Lift `C3a` §2–§4’s residual quotient from `(2 words → 1 word, s ≤ 2)` to **arity $r \in \{1, 2\}$, bounded state count $s \le s_{\max}$ (e.g., $s_{\max} = 8$), and both word-emitting and finite-label terminal-state outputs** (including constant trailing/leading pad adjustments cleanly derived by the codec).
2. **Compositional field & expression-tree dataflow synthesis over a frozen `C2` library:** Given a structured multi-field record or recursive expression-tree `C1` task and a frozen library of already-discovered `C2` skills (e.g., `Add`, `Sub`, `Mul`), synthesize bounded acyclic dataflow plans (field projections, tree recursion/dispatch, calls to frozen `C2` skills, and output record construction) certified offline on finite slices and lowered into real zero-ALU `C2` binary images with honest `(A, P, T, L)` charges and `C5` support tracking.

Requirements:

- **Zero domain smuggling:** No hardcoded fraction rules, place-value formulas, conversion factors, or comparison logic; every discovered skill must come strictly from `C1` finite-slice semantics + frozen `C2` skills + domain-independent search.
- **Genuine generalization & prerequisite reuse:** Every transducer must generalize past its training width; every composite multi-field/tree skill must reuse frozen `C2` skills and expose honest `C5` support edges (e.g., `Add, Mul → MixedExpr`, `Add → FracSum`, `Mul → FracTimesWhole`, `Mul, Add → MixedToImproper`, `Sub, Add → Regroup`).
- **Lean verification:** Fast, surgical checks (seconds, zero wasteful brute-force trace dumps).

## Closing deliverable

A concise formal specification (~200–260 lines) + `/tmp` Python verification on the exact zero-ALU `C2` machine covering:
- **Generalized transducers:** 3-state whole-number comparison (`< / = / >`), unary nearest-ten rounding, unary `m → cm` (`×100`), unary `hr → min` (`×60`), and `×10`/`×100` shift shortcuts — each generalizing past training width.
- **Structured & tree composition:** Mixed expressions (`a + b*c`, `a*b + c`, `a*b + c*d`), standard↔expanded place value, one-ten regrouping, same-denominator fraction sum, fraction × whole, mixed→improper, and tenths/hundredths decimal↔fraction — all lowered to real zero-ALU `C2` images and verified on held-out inputs, plus a `C5` Mastery DAG solve showing the resulting multi-level prerequisite graph.

## What the next milestone consumes

Sol integrates `C3c` into `src/mastery_dag/c123/`, immediately unblocking Units 1, 2, 6, and 7 on `S1`, before we tackle [C3d] (bounded quotient–remainder `(q, r)` & inverse-product discovery) and [C3e] (list-emitting iteration, sieves, and `GCF`/`LCM`/reduction).

## Pass / fail gate

- **Pass:** Generalizes cleanly across width on every transducer, derives genuine reusable `C2` images for structured/tree families across Units 1, 2, 6, and 7 with zero domain templates, produces non-trivial multi-level `C5` prerequisite DAGs, and passes targeted firewall checks.
- **Fail:** Hardcodes domain rules/scales, overfits training slices without width generalization, or breaks zero-ALU `C2` resource caps.
