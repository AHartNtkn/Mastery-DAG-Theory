# R1b Rev 4 Wake + R1a Rev 4 Sleep

**Draft experiment.** All 13 manifest runs reached a fresh-store checked answer. On held-out prompts, learned Decimal gained reach at 7,579 ticks versus 135,161 primitive. Learned Words and Geometry lost reach. Production Sleep compressed each Wake 1 corpus. All three selected libraries had empty prerequisite edge sets. [R1b manifest](R1b-cold-start-discovery.md#1-contract-and-experiment) · [R1a worked-corpus audit](R1a-verification-audit.md)

## Wake 2 paired reach

| Held-out prompt | Neither reaches | Learned alone reaches | Primitive alone reaches | Both reach |
|---|---|---|---|---|
| Words `aAaAb` | 0–7,801 | — | 7,802–9,209 | 9,210–1,048,576 |
| Decimal `199+1` | 0–7,578 | 7,579–135,160 | — | 135,161–1,048,576 |
| Geometry dependent transfer | 0–20,120 | — | 20,121–215,511 | 215,512–1,048,576 |

The first checked cap in each arm reproduced the complete ordered trace. One tick below, the arm exhausted. The ledger debits each event before execution and the cap leaves event ranking fixed, so these thresholds determine the paired integer intervals with Sleep held fixed.

| Domain | Arm | Ticks | Raw R0 actions | Focus attempts | Passing guards | Calls | Expanded actions | Checked slice | Call actions in slice |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| Words | Primitive | 7,802 | 467 | 0 | 0 | 0 | 0 | 85 | — |
| Words | Learned | 9,210 | 461 | 52 | 12 | 2 | 6 | 85 | 3, 3 |
| Decimal | Primitive | 135,161 | 7,989 | 0 | 0 | 0 | 0 | 262 | — |
| Decimal | Learned | 7,579 | 347 | 41 | 2 | 1 | 29 | 150 | 27 |
| Geometry | Primitive | 20,121 | 1,201 | 0 | 0 | 0 | 0 | 53 | — |
| Geometry | Learned | 215,512 | 5,656 | 4,539 | 93 | 10 | 220 | 54 | 22, 2 |

- **Words.** Both arms returned `b`. Two calls replay the three-action observation and definition skill. The 57-action inference skill never dispatched. Both arms did the same chart and proposal work. Six raw actions were saved, while retrieval cost 1,504 ticks.
- **Decimal.** Both arms spelled `200`. The outer-first carry lift accepts the inner 9's term via the available transitivity receipt. One of the two passing guards dispatched. The checked proof retained 27 of its 29 primitive actions. Primitive search examined 366,393 partial trigger rows and made 934,602 pattern scans. The learned arm examined 2,839 rows and made 9,028 scans.
- **Geometry.** Both arms produced an apex and dependent ray witness. The learned proof uses all 22 actions from the first I.1 call and two from a later call. Dirty-focus broadcast registered 4,539 retrievals, of which 4,446 failed and 93 passed. Retrieval alone cost 122,646 ticks. The learned arm also performed 4,455 more raw actions.

## Production Sleep

The search aligns transitivity once, mines recurrent acyclic packs from the current DAGs, and evaluates both constrained lifting policies at exact prices. Each accepted pack improves the entire plan. Cleanup compares every single written-call inline. The table reports $J$ in ticks (16 ticks per unit). [R1a algorithm and objective](R1a-derived-skills-and-coupled-library-learning.md#2-where-the-open-graphs-come-from)

| Domain | Wake 1 slice sizes | Accepted packs $(q,m,p,g)$ | Raw $J$ → accepted $J$ | Final setup + replay | Direct edges |
|---|---|---|---|---|---|
| Words | 21, 75, 75 | $(2,57,8,6)$ outer and $(4,3,1,2)$ outer | 2,736 → 1,918 → 1,902 | 992 + 910 | ∅ |
| Decimal | 49, 49 | $(2,29,4,7)$ outer and $(2,6,6,4)$ descending | 1,568 → 1,192 → 1,182 | 592 + 590 | ∅ |
| Geometry | 22, 22 | $(2,22,2,1)$ outer | 704 → 424 | 368 + 56 | ∅ |

- **Words.** The 57-action inference skill imports six equations on six handles and has two support-free group term slots. The three-action skill reads `a`, follows its child and supplies the literal defining equation.
- **Decimal.** The 29-action carry skill has three handle ports, one support-free natural term slot, one import and six probes. The six-action symmetry and transitivity chain has five handle ports, one support-free natural term slot and four imports.
- **Geometry.** One 22-action skill covers the entire checked I.1 slice. It takes two point ports and one apartness import, introduces its joint intersection witness, proves the distance formulas, and emits and reads the apex leaf. Both training requests are I.1.

| Domain | Sites / packs over all rounds | Repriced lift trials | Sleep wall s, seeds 42 / 17 | Peak traced MiB, seeds 42 / 17 |
|---|---:|---:|---:|---:|
| Words | 2,397 / 617 | 43 | 3.028 / 3.243 | 1.473 / 2.189 |
| Decimal | 1,382 / 205 | 21 | 1.350 / 1.397 | 1.112 / 1.111 |
| Geometry | 402 / 311 | 1 | 0.125 / 0.109 | 0.350 / 0.350 |

Times and peaks come from the same allocation-traced runs. They cover Sleep from fresh input replay through final expanded-certificate verification. Peak memory measures traced Python allocations. Domains ran sequentially. All searches completed within the 120-second per-phase wall limit. The local search and these corpus results provide feasible objective values.

## Reproduction and verification

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=42 python scripts/verify_r1b.py --check-caps --trace-memory --trace-dir /tmp/r1b-42
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=17 python scripts/verify_r1b.py --check-caps --trace-memory --compare /tmp/r1b-42/summary.json --trace-dir /tmp/r1b-17
```

Every successful Wake slice was independently replayed from fresh R0 stores, including the first successful cap reruns. An independent replay also checks every learned definition at its concrete call prefixes and recomputes the per-unfolding costs and written reserves. Both hash seeds matched on ordered Wake events and certificates, full Sleep plans and certificates, accepted rounds and paired intervals. The driver saves traces and supports independent saved-certificate replay via `--replay`, `--domain` and the manifest `--prompt`. [Verification driver](../../../scripts/verify_r1b.py)
