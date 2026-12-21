# R1b Rev 6 Wake + R1a Rev 4 Sleep

**Draft experiment.** All 13 runs in the §1 manifest produced checked slices at the training budget of 1,048,576 ticks per prompt. Decimal and Geometry gained held-out reach at smaller caps. Words lost reach despite retaining both learned calls in its checked slice. All reported held-out and nested tick totals, retrieval counts and slice-retention counts agree with the corresponding Revision 6 in-memory observations. [R1b §1 manifest](R1b-cold-start-discovery.md#1-contract-and-experiment) · [Revision 6 trace checks](R1b-cold-start-discovery.md#6-trace-checks-for-sol)

## Wake 2 paired reach

| Held-out prompt | Neither reaches | Learned alone reaches | Primitive alone reaches | Both reach |
|---|---:|---:|---:|---:|
| Words `aAaAb` | 0–7,801 | — | 7,802–8,552 | 8,553–1,048,576 |
| Decimal `199 + 1` | 0–6,352 | 6,353–135,160 | — | 135,161–1,048,576 |
| Geometry dependent transfer | 0–3,036 | 3,037–3,349 | — | 3,350–1,048,576 |

Each arm reproduced its full checked trace at the first successful cap and exhausted one tick below. Sleep was held fixed across cap reruns. The ledger debits before each event and the cap leaves ranking fixed, so the measured boundaries give these paired integer intervals. From 7,802 through 8,552 both arms reach two prompts. Decimal accounts for one gain and Words for one loss in that interval.

## Per-prompt Wake measurements

| Domain | Prompt and run | Ticks | Raw actions | Focus attempts | Passing guards | Calls | Expanded actions | Checked slice | Call actions in slice | Depth skips | Wake s, 42 / 17 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | `aA`, Wake 1 | 436 | 26 | 0 | 0 | 0 | 0 | 21 | — | 0 | 0.003 / 0.003 |
| Words | `aAb`, Wake 1 | 6,995 | 417 | 0 | 0 | 0 | 0 | 75 | — | 0 | 0.037 / 0.039 |
| Words | `bBa`, Wake 1 | 7,027 | 419 | 0 | 0 | 0 | 0 | 75 | — | 0 | 0.036 / 0.040 |
| Words | `aAaAb`, primitive | 7,802 | 467 | 0 | 0 | 0 | 0 | 85 | — | 0 | 0.037 / 0.041 |
| Words | `aAaAb`, learned | 8,553 | 461 | 31 | 10 | 2 | 6 | 85 | 3, 3 | 0 | 0.041 / 0.043 |
| Decimal | `29 + 1`, Wake 1 | 3,301 | 185 | 0 | 0 | 0 | 0 | 49 | — | 0 | 0.073 / 0.073 |
| Decimal | `39 + 1`, Wake 1 | 3,301 | 185 | 0 | 0 | 0 | 0 | 49 | — | 0 | 0.069 / 0.071 |
| Decimal | `199 + 1`, primitive | 135,161 | 7,989 | 0 | 0 | 0 | 0 | 262 | — | 0 | 8.892 / 8.751 |
| Decimal | `199 + 1`, learned | 6,353 | 347 | 6 | 1 | 1 | 29 | 150 | 27 | 0 | 0.188 / 0.189 |
| Geometry | I.1 #1, Wake 1 | 504 | 30 | 0 | 0 | 0 | 0 | 22 | — | 0 | 0.005 / 0.005 |
| Geometry | I.1 #2, Wake 1 | 504 | 30 | 0 | 0 | 0 | 0 | 22 | — | 0 | 0.005 / 0.005 |
| Geometry | Dependent transfer, primitive | 3,350 | 205 | 0 | 0 | 0 | 0 | 53 | — | 0 | 0.021 / 0.021 |
| Geometry | Dependent transfer, learned | 3,037 | 183 | 2 | 2 | 1 | 22 | 53 | 22 | 0 | 0.023 / 0.024 |

“Passing guards” counts each skill once per retrieval even when multiple bindings pass. Wake wall time includes its internal fresh replay. The driver audits again from fresh stores after the timed run.

| Held-out arm | Primitive proposals | Paid chart rows | Base retrieval ticks | Passing-guard ticks | Partial trigger rows | Pattern scans |
|---|---:|---:|---:|---:|---:|---:|
| Words, primitive | 262 | 68 | 0 | 0 | 1,086 | 3,225 |
| Words, learned | 262 | 68 | 837 | 10 | 1,086 | 3,225 |
| Decimal, primitive | 5,625 | 1,712 | 0 | 0 | 366,393 | 934,602 |
| Decimal, learned | 257 | 333 | 210 | 1 | 2,839 | 9,028 |
| Geometry, primitive | 42 | 28 | 0 | 0 | 321 | 1,642 |
| Geometry, learned | 34 | 19 | 54 | 2 | 264 | 1,372 |

- **Words.** Both arms returned `b`. The three-action skill dispatched on the two input `a` handles. Each call supplied a child handle subsequently read in the input chain and a defining equation used in transitivity. The 57-action inference skill imports six literal definitions across six handles, including the two handles in the training output spelling. Its six-handle bucket was never attempted before the held-out answer was found. All 31 attempts were for the three-action skill. Ten passed, and two dispatched. Six fewer raw actions saved 96 ticks, while retrieval cost 847 ticks.
- **Decimal.** Both arms spelled `200`. The transitivity receipt at vertex 60 proves `[p] = [r](P)` with `P = 10·1 + 9`, where `p` is the left field root and `r` the inner 9. Its support joins the right field root through the goal-root rule and queues all three carry ports. That same receipt binds the support-free slot to `P`. One of six retrievals passed and dispatched. Three resulting equations feed later transitivity steps, retaining the first 27 of the 29 call actions. The successful retrieval cost 36 ticks. The six-action skill saw no compatible focus.
- **Geometry.** Both arms introduced one depth-one intersection witness and one depth-two ray witness. In the learned arm, the given `D(A,B)` queued the I.1 focus and the call ran before any primitive proposal. The apex covers both orientations of the intersection head. The expanded call supplies the two apex goal receipts and contributes the apex token, distance equations and separation evidence used during ray propagation. The second retrieval considered the raw ray's focus. I.1 could match a distance goal through the equality of the radii. The raw ray hits the open betweenness atom, so it fired in its declared form. Each retrieval cost 28 ticks.

## Production Sleep on the §1 corpora

Sleep aligned the checked slices, mined recurrent acyclic packs, evaluated both lifting policies and repriced each whole plan. All searches completed, including their final inline comparisons. Prices are in ticks at 16 ticks per unit. Each result is a feasible objective value for its corpus. [R1a algorithm and objective](R1a-derived-skills-and-coupled-library-learning.md#2-where-the-open-graphs-come-from)

| Domain | Wake 1 slice sizes | Accepted packs $(q,m,p,g)$ and lift | Raw → accepted $J$ | Final setup + corpus replay | Direct edges |
|---|---|---|---|---|---|
| Words | 21, 75, 75 | (2, 57, 8, 6) outer-first and (4, 3, 1, 2) outer-first | 2,736 → 1,918 → 1,902 | 992 + 910 | ∅ |
| Decimal | 49, 49 | (2, 29, 4, 7) outer-first and (2, 6, 6, 4) descending-first | 1,568 → 1,192 → 1,182 | 592 + 590 | ∅ |
| Geometry | 22, 22 | (2, 22, 2, 1) outer-first | 704 → 424 | 368 + 56 | ∅ |

- **Words.** The 57-action inference skill has six handle ports, two support-free group term slots, six equation imports and no probes. The three-action skill has one handle port and two probes. It reads an `a`, follows its child, and publishes the defining equation.
- **Decimal.** The 29-action carry skill has two word ports, one tail port, one support-free natural-number term slot, one equation import and six probes. The six-action symmetry and transitivity skill has five handle ports, one support-free natural-number term slot, four equation imports and no probes.
- **Geometry.** The 22-action I.1 skill has two point ports and one apartness import. It gives both incidences from its joint binder, proves the distance formulas, and emits and reads the apex leaf. Its two training invocations differ only by run identity.

| Domain | Sites / packs | Lifts tried / rejected / plans checked | Sleep s, 42 / 17 | Peak traced MiB, 42 / 17 |
|---|---:|---:|---:|---:|
| Words | 2,397 / 617 | 100 / 14 / 43 | 3.549 / 3.341 | 1.711 / 1.711 |
| Decimal | 1,382 / 205 | 40 / 12 / 21 | 1.563 / 1.601 | 1.187 / 1.187 |
| Geometry | 402 / 311 | 2 / 0 / 1 | 0.124 / 0.123 | 0.350 / 0.350 |

Timing and memory come from sequential allocation-traced Sleep runs. Time covers fresh corpus replay through production verification of the expanded certificates. Memory measures peak Python allocations tracked by `tracemalloc`. The per-phase wall limit was 120 seconds.

## Separate nested dispatch check outside the §1 comparison

The R1a worked corpus contains one I.1 and two dependent transfer proofs, with 12, 23 and 23 actions. Sleep accepted outer-first packs $(3,12,2,1)$ and $(2,23,2,1)$, with $J$ moving from 928 to 644 to 528 ticks. Final setup and replay were 432 and 96 ticks. The library has the single edge I.1 → `T`. Both skills take two point ports and one apartness import. Sleep generated 609 sites and 521 packs and checked two plans from four lift trials, with zero lift rejections. Its times were 0.274 / 0.270 s and its traced peaks were 0.466 / 0.466 MiB at seeds 42 / 17. [Worked corpus driver](../../../scripts/verify_r1a.py)

| Prompt | First checked cap | Exhausted cap | Raw actions | Focus attempts | Passing guards | Calls | Expanded actions | Checked slice | Call actions in slice | Depth skips | Wake s, 42 / 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dependent transfer | 438 | 437 | 25 | 1 | 2 | 1 | 23 | 46 | 23 | 0 | 0.006 / 0.006 |

I.1 and `T` both passed the same entry retrieval on `D(A,B)`. Wake selected `T`, expanding I.1 and then the ray on `(A,C,B)` in one call. The binder depths were one and two. Fresh-store replay checked all 23 call actions in the 46-action slice, including the nested citation wiring and the two emitted roots. The single retrieval cost 30 + 2 ticks. One rebuild congruence, 24 finishing actions and six chart rows account for the other 406 ticks. Wake paid for zero primitive proposals.

## Reproduction and verification

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=42 python scripts/verify_r1b.py --check-caps --trace-memory --trace-dir /tmp/r1b-rev6-42
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=17 python scripts/verify_r1b.py --check-caps --trace-memory --compare /tmp/r1b-rev6-42/summary.json --trace-dir /tmp/r1b-rev6-17
```

The seeds agreed on ordered debits, focus sources, full buckets, passing skill IDs, selected bindings and imports, primitive expansions, depths and skips, checked slices, exhausted prefixes, Sleep plans and paired intervals. The driver independently replayed every checked slice under R0 §2 at the training budget and at the first checked cap. It also replayed each dispatched call from a fresh prefix with its recorded bindings and checked Sleep's concrete call wiring and prices. To check for verdict channels, it varied constraints, requirements and goals and verified identical primitive actions, outputs and failures. The driver saves replayable traces and supports independent saved-certificate replay via `--replay`, `--domain` and the manifest `--prompt`. [Verification driver](../../../scripts/verify_r1b.py)
