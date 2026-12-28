# G1. Universal Non-Template Skill Synthesis and High-Fanin A3 Scaling

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Status when written:** Open (Milestone G1 — clean-slate replacement for per-task discovery templates + compiler-coupled factor matchers + A3 70-block scaling gap).

## Why this milestone exists

Reverted commit `cad2c34` (`A4`) exposed a fundamental architectural flaw in our discovery layer: whenever new curriculum families were added, discovery grew by bolting on another bespoke `C2` assembly template per task family (13 new hand-written templates in `A4`, on top of `order_routes`, `round_route`, and `C3c–C3e`'s ad-hoc schemas), paired with brittle compiler-specific assembly pattern matchers in `practice.py`. That violates our anti-cheating and design-smell principles directly: disguising a hand-written procedure for `mixed_add` or `decimal_compare` with generic variable names is still hand-coding the answer.

In addition, the 82-family test exposed two concrete non-template engineering/theory bottlenecks:
1. **Short-circuited rival discovery:** Chaining `if not candidates:` suppressed competing routes (e.g., `km_to_m` never got a `Mul` rival; `is_factor` never competed `DivRem` against `GCF`).
2. **`A3` deferred-context gap at 70+ blocks:** Nine high-fanin heads had upstream block-choice products `> 1,024`, causing `A3` to defer their local lower bounds and leave an initial `~0.5%` gap that prevented proving global optimality within 15 minutes.

## Non-negotiable constraints

- **Zero task-shaped templates:** The synthesis grammar MUST contain ONLY a small, fixed set (~6–9) of genuinely universal, domain-independent primitives over `C1` public incidence graphs + residual-quotient finite-state tables (`C3a`) + calls to previously discovered library skills. ZERO fraction formulas, ZERO decimal-point parsers, ZERO rounding-cutoff templates, ZERO mixed-number templates, ZERO GCD-reduction patterns, ZERO digit-value or trailing-zero templates, and ZERO runner-supplied `answer_shape` hints!
- **Zero compiler-coupled assembly pattern matching:** Factor invocation checking in `practice.py` MUST verify calls uniformly from the universal IR's lowering to `C2` `CALL`, not by grepping specific register/instruction sequences per template.
- **Keep real rivals alive:** Discovery must retain a Pareto frontier of genuinely distinct routes (e.g., compositional library-call routes vs. direct scans/shifts) so `A3` actually optimizes tradeoffs rather than rubber-stamping the first template that matched.
- **Brutal honesty on synthesis boundaries:** Report honestly which Grade 4 families (and non-arithmetic tasks) are genuinely discovered by the small universal IR within a clean search budget vs. which genuinely exceed bounded general synthesis — NEVER smuggle a task template to pad coverage.

## Inputs

- [A1 Rev 2](../construction/A1-apex-unified-mastery-dag.md)
- [A3 Exact CP-SAT Encoding](../construction/A3-scalable-apex-cpsat-encoding.md)
- [C1](../construction/C1-semantic-relational-input.md), [C2](../construction/C2-bounded-cognitive-machine-and-skills.md), [C3a](../construction/C3-finite-slice-skill-discovery.md), [C3b](../construction/C3b-compositional-skill-discovery.md), [C4](../construction/C4-symbolic-factorization-and-schedules.md)
- [src/mastery_dag/apex/{linkage,discovery,practice,solver}.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex)

## Required deliverables

Write a concise, rigorous, self-contained specification at `docs/research/responses/G1-universal-non-template-synthesis.md` delivering:

1. **Universal `C2`-Lowerable IR (small, fixed, domain-independent):**
   - Define a tiny, typed/untyped functional-or-imperative IR over `C1` public incidence graphs (`Follow`, `ReadLabel`, `Alloc`, `Link`, `Literal`, `IfEq`, `ResidualScan`/`Table`, bounded `Loop`/`Fold`, and `Call(skill_id, args)`) that compiles uniformly to zero-ALU `C2` modules with ONE calling convention and checked `(A, P, t, ell)` bounds.
   - Prove that **zero** domain-specific arithmetic, fraction, decimal, rounding, or geometry primitives exist in the IR.
2. **Multi-Round Bottom-Up Observational-Equivalence Synthesis + Library Learning:**
   - Formalize the exact general synthesis loop:
     * Round 0: `C3a` Myhill-Nerode residual-quotient discovery + structural graph/word combinators.
     * Round $r \ge 1$: bottom-up observational-equivalence (OE) enumeration + decision-tree condition splitting (EUSolver-style) + bounded fold/recurrence discovery over the tiny IR + `Call` to all verified skills in $\mathcal{L}_{r-1}$, retaining Pareto-distinct rival implementations (smallest code / compositional vs. fastest scan) and verifying every candidate by full `C2` replay against bare `C1` acceptance (with zero `answer_shape` hints!).
   - Define exact search budgets (term depth, OE pool cap, split depth, loop bound) so synthesis is deterministic, finite, and fast.
3. **Uniform Checked-Call Factor Verification:**
   - Replace all template-specific assembly matchers in `practice.py` with ONE universal, sound factor-invocation verifier driven by the IR's uniform `C2` `CALL` lowering (proving that every credited invocation genuinely executes the normalized callee body on checked inputs/outputs with no spoofing).
4. **Exact Factored Local Lower Bounds for High-Fanin `A3` Heads:**
   - Eliminate `A3`'s `1,024`-context deferral cliff cleanly: prove a valid, tight, polynomial-size lower bound for heads whose upstream block-choice product exceeds `1,024` (e.g., factoring over active incoming-head equivalence classes / per-block lower-bound decomposition / lazy exact context refinement) so 70–100 block curricula close global optimality rapidly instead of stalling at a `0.5%` gap.
5. **Empirically Verified Prototype in `/tmp`:**
   - Benchmark the universal non-template synthesizer + uniform call verifier + upgraded `A3` bound in `/tmp` against a genuinely diverse testbed spanning:
     * Core arithmetic & number theory (`Add`, `Sub`, `Mul`, `DivRem`, `ExactDiv`, `Remainder`, `GCF`, `LCM`, `Reduce`, `IsFactor`, `IsMultiple`, `Divisors`, `Prime`),
     * Multi-step / structured / place-value / measurement / fraction / decimal / geometry tasks (`Order`, `Round10/100`, `Hours`, `Metres`, `km_to_m`, `MixedExpr`, `Expand`, `Contract`, `Regroup`, `Add3`, `EstimateAdd`, `FractionAdd`, `FractionSub`, `FractionCompare`, `MixedToImproper`, `ImproperToMixed`, `MixedAdd`, `AngleClassify`, `RectArea`, `RectPerimeter`),
     * Plus a non-arithmetic check (`Euclid I.1` / `C4`).
   - Report **honestly** for EVERY SINGLE TASK: exact IR program discovered, round discovered, synthesis wall time, rivals retained, AND any task that genuinely failed synthesis under the fixed universal grammar without cheating!
