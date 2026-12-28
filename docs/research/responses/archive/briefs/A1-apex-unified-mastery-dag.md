# A1. Apex Unified Mastery DAG Formalism

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone A1 — clean-slate unification of `C1–C5` with `M4a` and `M4a-domain`, zero cheating).

## Objective

Unify everything of genuine value across the repository into **one clean, non-cheating mastery DAG formalism** that produces genuinely reasonable, curriculum-grade mastery DAGs directly from bare semantic relational tasks (`C1`) and zero-ALU bounded cognitive execution (`C2–C4`), without patch accretion or hand-authored hints.

The `S1` probe on bare `C1–C5` ([S1-c123-grade4-probe.md](../construction/S1-c123-grade4-probe.md)) succeeded in deriving 31/31 bare Grade 4 families without hand-coded `Call` trees, but exposed four structural failures that made its 25-node output DAG non-competitive with Math Academy's Grade 4 DAG:
1. **Free knowledge duplication & artificial 4 KB whole-grade ROM wall:** `C5` charged zero acquisition cost for library bits `L` (only a hard cap) and priced rehearsal by raw execution ticks, causing standalone duplicated tables (`interned Mul` dropping `Add -> Mul`; standalone `Hours`/`Metres` transducers dropping `Mul`) to beat composition — while `C2`'s 32,768-bit / 1,024-slot single-image cap made a full Grade 4 curriculum infeasible.
2. **No progressive difficulty scaffolding:** `C1–C5` dropped `M4a`'s automatic difficulty sublevel discovery, practiced-transition transfer, and novel-vs-automated cognitive overload pricing, collapsing every multi-digit operation into one monolithic vertex (`Add`, `Sub`, `Mul`, `DivRem`).
3. **Disconnected representation islands & hand-declared skill groupings:** Over a third of the 25 nodes floated with zero edges (`Order`, `Round`, `Expand`, `Metres`, `Hours`, `ToDecimal`, `ToFraction`, `Batch`), while `probe_s1_c123.py` still hand-declared `HEADS`/`DEPLOY_ONLY` merges (`angle_add -> Add`, `missing_addend -> Sub`, `multiplicative_comparison -> ExactDiv`).
4. **Toy 3–5 case workloads:** Dropping `M4a-domain`'s stratified populations starved genuine shortcuts (`×10`, `×100`) of aggregate deployment savings.

## Non-negotiable constraints

- **Zero cheating, zero hints, zero input decompositions:** No hand-coded `Production`/`Call` procedures, no hand-authored `M4b` preparation records `(B, g, delta)`, no hand-declared `HEADS`/`DEPLOY_ONLY` skill groupings, and no domain-specific templates or prerequisite hints in the input.
- **Clean-slate unification (pass the design smell test):** Do **not** bolt `M1` onto `C2` or tack five ad-hoc penalty terms onto `C5`. Produce one coherent mathematical architecture directly over `C1` + `C2` traces + `C5` optimization.
- **Honest scope and limits:** Any prerequisite edge must arise from genuine shared computation, shared learned structure, or mechanical trace transfer. Do not manufacture fake edges where none exist.

## Inputs

- Settled `M4a` / `M4a-domain` results: [progressive-and-cross-representation-extensions.md](../construction/results/progressive-and-cross-representation-extensions.md)
- Tentative `C1–C5` baselines:
  - [C1-semantic-relational-input.md](../construction/C1-semantic-relational-input.md)
  - [C2-bounded-cognitive-machine-and-skills.md](../construction/C2-bounded-cognitive-machine-and-skills.md)
  - [C3-finite-slice-skill-discovery.md](../construction/C3-finite-slice-skill-discovery.md), [C3b](../construction/C3b-compositional-skill-discovery.md), [C3c](../construction/C3c-structured-and-unary-discovery.md), [C3d](../construction/C3d-division-and-inverse-product.md), [C3e](../construction/C3e-lists-sieves-and-extremal-divisibility.md)
  - [C4-symbolic-factorization-and-schedules.md](../construction/C4-symbolic-factorization-and-schedules.md)
  - [C5-mode-aware-mastery-dag-and-scaling.md](../construction/C5-mode-aware-mastery-dag-and-scaling.md)
- Latest `S1` failure analysis: [S1-c123-grade4-probe.md](../construction/S1-c123-grade4-probe.md)

## Required deliverables

Write a concise, rigorous, self-contained specification at `docs/research/responses/A1-apex-unified-mastery-dag.md` delivering:

1. **Modular long-term library & explicit learning cost (clean `C2` revision):**
   - Separate tight per-task working-memory bounds `(A, P, t)` from modular long-term skill storage (removing the artificial single-image 10-bit/32,768-bit whole-curriculum wall while keeping every individual skill strictly bounded and zero-ALU).
   - Define an exact, cheat-proof **knowledge-acquisition cost** on distinct shared `C2` code/table atoms (and verify it strictly prevents duplicating `Add` inside `Mul` or memorizing standalone transducers when shared composition exists, without breaking legitimate memorization such as small multiplication/prime facts).
2. **Derived skill heads & elimination of `HEADS`/`DEPLOY_ONLY`:**
   - Formalize how terminal tasks (`C1` query families) share or select executable `C2` controllers directly in the optimizer without any input `HEADS` or `DEPLOY_ONLY` mapping — so `angle_add` sharing `Add`, `missing_addend` sharing `Sub`, and `multiplicative_comparison` sharing `ExactDiv` are *outputs* of optimization, not inputs.
3. **Native `C2` progressive subscopes, trace transfer, and convex acquisition overload (unifying `M4a` into `C2`):**
   - Define domain-independent observable quantities directly on `C2` execution traces (e.g., paper cells, ticks, loop back-edges, distinct probe/carry transitions) and automatic value-grid subscopes `(v, C)` on `{0} U {2^j}`.
   - Define practiced-transition transfer (`C2` executed instruction/probe-cell keys, deliberate-vs-automated residual multiplier `eta in (0, 1]`, fixed fully-automated reference `R_s`, and convex overload hinge `Phi_s(M)` above working-memory comfort `c`) natively on `C2` traces — proving antitonicity and anti-gaming properties.
4. **Domain-independent compositional discovery for linear scaling & shared digit/place-value structure (fixing `S1`'s isolated islands without hints):**
   - Specify cleanly how the discovery layer (`C3`–`C4`) surfaces compositional routes for constant-factor / linear scaling tasks (e.g., `Hours = ×60`, `Metres = ×100`, `×10`, `×100` alongside standalone scans) and shared zero-ALU digit/place-value primitives across `Order`, `Round`, `Expand`, `Contract`, `Regroup`, `Add`, `Sub`, `ToDecimal`, `ToFraction` — strictly domain-independent, with zero hints or hardcoded task names.
   - Explicitly state which cross-topic links are genuinely mechanical vs. which topics honestly remain separate without visual/contextual modeling.
5. **Stratified `C1` populations (`M4a-domain`) & scalable exact `C5` CP-SAT formulation:**
   - Integrate stratified structural task populations and witness sufficiency cleanly with `C1` size-bounded slices so deployment costs reflect real curriculum distributions (allowing `×10`/`×100` shortcuts to compete honestly).
   - Formulate the upgraded exact polynomial schedule-indexed CP-SAT model (both compulsory and faithful orders) covering modular acquisition bits, derived head/terminal selection, progressive subscopes, transfer, and convex overload — **proving** its exactness, faithfulness soundness, and polynomial size/tractability (or stating exact conditions under which transfer stays schedule-indexed without exponential blowup).
6. **Worked hand-checked trace on key `S1` failure modes:**
   - Demonstrate mathematically on concrete `S1` cases (`Add -> Mul` vs `interned Mul`, `Add` progressive width/carry stages, `Mul -> Hours/Metres` vs standalone scans, `×10`/`×100` shortcut under stratified mass, and `angle_add`/`missing_addend` derived head sharing) that the Apex formalism produces the right DAG without a single hint.

## Downstream consumer

Once adversarially audited and accepted, Milestone A2 implements `src/mastery_dag/apex/` and validates the unified Apex DAG creator first on the 31 bare Grade 4 families, then at full ~102-topic symbolic Grade 4 scale head-to-head against Math Academy (`E3`).
