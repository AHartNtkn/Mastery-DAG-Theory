# C5. Mode-aware mastery DAG construction and scalable optimization

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 5.** Working [tentative C5 baseline](../construction/C5-mode-aware-mastery-dag-and-scaling.md) (Revision 1, audited by orchestrator) is in place. Gated on [C2](C2-bounded-cognitive-machine-and-skills.md) and [C3](C3-finite-slice-skill-discovery.md) (extended to symbolic domains via [C4](C4-symbolic-factorization-and-schedules.md)).

## Inputs

- Closed [C2](C2-bounded-cognitive-machine-and-skills.md) `(A, P, T, L)` skill semantics and [C3](C3-finite-slice-skill-discovery.md) discovered skill libraries.
- Prior back-end results in [R3](../construction/R3-backend-audit-and-reintegration.md) and the scaling bottleneck measured in [S1 theory-derived probe](../construction/S1-theory-derived-probe.md) (upfront $h \cdot 3^{h-1}$ / $c \cdot 2^h$ compiler wall at $|H| = 12\text{–}13$).
- [Settled preservation and prerequisite results](../../../results/preservation-and-prerequisites.md) and [completion standard](../../../completion.md).

## Core question and constraints

Given a discovered `C2` skill universe across tasks and query modes, how do we define **mode-aware mastery, prerequisite value, and optimal finite mastery DAG construction**, and compute optimal (or certified near-optimal) DAGs at **curriculum scale** (50–100+ skills) without hitting an exponential upfront table-compilation wall?

Requirements:

1. **Mode-aware mastery and prerequisite semantics:** Measure prerequisite value by replaying tasks and skill preparations under the exact `C2` `(A, P, T, L)` cost model with vs. without prepared skills. Preserve query-mode asymmetry, retrieval-direction costs, and alternative schedules/preparations for the same mathematical relation—retaining preparation sets until an explicit theorem characterizes when a prerequisite DAG faithfully collapses them.
2. **Audit of reusable back-end theorems:** State precisely which structural results from `M2–M5` / `R3` (Birkhoff duality, witness-sufficiency, priced separability, convex overload) transfer verbatim to `C2` skill libraries and where mode-awareness or resource coupling requires modification.
3. **Eliminate the exponential table wall:** Replace `R3`’s dense upfront $O(h \cdot 3^{h-1} + c \cdot 2^h)$ enumeration with a principled **support-sparse / lazy / exact-or-certified-bound** compilation and optimization architecture (e.g., lazy pricing, support-restricted preparation cuts, and incremental CP-SAT / branch-and-bound) verified for exact agreement against the brute-force oracle on small dictionaries and scaling cleanly to $|H| \ge 50\text{–}100$.

## Closing deliverable

A formal mastery-DAG optimality theorem over `C2` skill libraries, a scalable production constructor with exact small-instance oracle verification and $|H| \ge 50\text{–}100$ scaling benchmarks, and an end-to-end integration run on the `C3` Grade 4 arithmetic + primality/factors slice to re-open [S1](S1-scale-and-realism-grade4.md).

## What the next milestone consumes

Theory-derived [S1](S1-scale-and-realism-grade4.md) (Grade 4 syllabus comparison against `E3`), [S2](S2-adversarial-domain-boundaries.md) (Euclid/ZX/adversarial domains via `C4`), and [S3](S3-approximability-and-realistic-tractability.md) (approximability).

## Pass / fail gate

- **Pass:** Exact agreement with the brute-force strict-order oracle on small `C2` instances, scalable compilation and optimization at $|H| \ge 50$ without exponential table blowup, and a non-degenerate, human-recognizable multi-edge mastery DAG on the `C3` Grade 4 benchmark.
- **Fail:** Exponential upfront table blowup persists below curriculum scale, prerequisite edges ignore query-mode or `(A, P, T, L)` replay costs, or the optimizer collapses realistic multi-skill domains to empty/singleton DAGs.
