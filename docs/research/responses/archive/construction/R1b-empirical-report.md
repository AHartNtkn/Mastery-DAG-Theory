# R1b Rev 7 Wake + R1a Rev 5 Sleep

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft experiment.** Production Wake and Sleep match the held-out and nested trace checks at specification commits `5867eeb` and `c9993d7`. All 13 manifest runs and the separate nested dispatch produced checked slices at the budget of 1,048,576 ticks per prompt. The learned arm gained reach on each of the three held-out prompts at lower caps. [R1b §1 manifest](R1b-cold-start-discovery.md#1-contract-and-experiment) · [R1b Rev 7 trace checks](R1b-cold-start-discovery.md#6-trace-checks-for-sol)

## Wake 2 paired reach

| Held-out prompt | Neither reaches | Learned alone reaches | Primitive alone reaches | Both reach |
|---|---:|---:|---:|---:|
| Words `aAaAb` | 0–1,214 | 1,215–7,801 | — | 7,802–1,048,576 |
| Decimal `199 + 1` | 0–6,352 | 6,353–135,160 | — | 135,161–1,048,576 |
| Geometry dependent transfer | 0–3,036 | 3,037–3,349 | — | 3,350–1,048,576 |

Each arm reproduced its full checked trace at the first successful cap and exhausted one tick below. Sleep was held fixed across cap reruns. The ledger debits before each event and the cap leaves ranking fixed, so the thresholds give these inclusive integer intervals. The learned arm reaches two additional prompts at caps 3,037–3,349 and 6,353–7,801. At every cap outside the three learned-only intervals, reach is tied.

## Per-prompt Wake measurements

Each row gives the exact first successful cap. The exhausted cap is one tick lower. Passing guards counts each skill once per retrieval, even when multiple bindings pass. Every run had zero depth skips.

| Domain | Prompt and run | Ticks | Raw actions | Focus attempts | Passing guards | Calls | Expanded actions | Checked slice | Call actions in slice |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | `aA`, Wake 1 | 436 | 26 | 0 | 0 | 0 | 0 | 21 | — |
| Words | `aAb`, Wake 1 | 6,995 | 417 | 0 | 0 | 0 | 0 | 75 | — |
| Words | `bBa`, Wake 1 | 7,027 | 419 | 0 | 0 | 0 | 0 | 75 | — |
| Words | `aAaAb`, primitive | 7,802 | 467 | 0 | 0 | 0 | 0 | 85 | — |
| Words | `aAaAb`, learned | 1,215 | 38 | 19 | 5 | 3 | 63 | 96 | 6, 6, 51 |
| Decimal | `29 + 1`, Wake 1 | 3,301 | 185 | 0 | 0 | 0 | 0 | 49 | — |
| Decimal | `39 + 1`, Wake 1 | 3,301 | 185 | 0 | 0 | 0 | 0 | 49 | — |
| Decimal | `199 + 1`, primitive | 135,161 | 7,989 | 0 | 0 | 0 | 0 | 262 | — |
| Decimal | `199 + 1`, learned | 6,353 | 347 | 6 | 1 | 1 | 29 | 150 | 27 |
| Geometry | I.1 #1, Wake 1 | 504 | 30 | 0 | 0 | 0 | 0 | 22 | — |
| Geometry | I.1 #2, Wake 1 | 504 | 30 | 0 | 0 | 0 | 0 | 22 | — |
| Geometry | Dependent transfer, primitive | 3,350 | 205 | 0 | 0 | 0 | 0 | 53 | — |
| Geometry | Dependent transfer, learned | 3,037 | 183 | 2 | 2 | 1 | 22 | 53 | 22 |
| Geometry | Separate nested transfer | 438 | 25 | 1 | 2 | 1 | 23 | 46 | 23 |

| Run | Primitive proposals | Paid chart rows | Base retrieval ticks | Passing-guard ticks | Partial trigger rows | Pattern scans | Rekeys |
|---|---:|---:|---:|---:|---:|---:|---:|
| Words `aA` | 10 | 10 | 0 | 0 | 10 | 34 | 13 |
| Words `aAb` | 255 | 68 | 0 | 0 | 1,033 | 3,059 | 239 |
| Words `bBa` | 255 | 68 | 0 | 0 | 1,033 | 3,059 | 241 |
| Words primitive | 262 | 68 | 0 | 0 | 1,086 | 3,225 | 246 |
| Words learned | 0 | 11 | 591 | 5 | 0 | 14 | 11 |
| Decimal `29 + 1` | 182 | 159 | 0 | 0 | 726 | 2,159 | 139 |
| Decimal `39 + 1` | 182 | 159 | 0 | 0 | 727 | 2,161 | 139 |
| Decimal primitive | 5,625 | 1,712 | 0 | 0 | 366,393 | 934,602 | 5,090 |
| Decimal learned | 257 | 333 | 210 | 1 | 2,839 | 9,028 | 201 |
| Geometry I.1 #1 and #2, each | 10 | 14 | 0 | 0 | 56 | 256 | 9 |
| Geometry primitive | 42 | 28 | 0 | 0 | 321 | 1,642 | 46 |
| Geometry learned | 34 | 19 | 54 | 2 | 264 | 1,372 | 40 |
| Separate nested transfer | 0 | 6 | 30 | 2 | 3 | 63 | 8 |

| Run | Wake seconds, 42 / 17 | Internal fresh replay seconds, 42 / 17 |
|---|---:|---:|
| Words `aA` | 0.003759 / 0.002961 | 0.000603 / 0.000444 |
| Words `aAb` | 0.044137 / 0.038879 | 0.003013 / 0.002096 |
| Words `bBa` | 0.044497 / 0.030959 | 0.003034 / 0.002216 |
| Words primitive | 0.033064 / 0.034735 | 0.002878 / 0.002729 |
| Words learned | 0.010081 / 0.009200 | 0.003670 / 0.002526 |
| Decimal `29 + 1` | 0.063977 / 0.063781 | 0.003366 / 0.003516 |
| Decimal `39 + 1` | 0.064365 / 0.060307 | 0.003792 / 0.003757 |
| Decimal primitive | 8.729662 / 8.232252 | 0.032555 / 0.034183 |
| Decimal learned | 0.199224 / 0.163607 | 0.020456 / 0.016617 |
| Geometry I.1 #1 | 0.005020 / 0.004257 | 0.000628 / 0.000542 |
| Geometry I.1 #2 | 0.005339 / 0.004290 | 0.000736 / 0.000535 |
| Geometry primitive | 0.022552 / 0.018561 | 0.001397 / 0.001263 |
| Geometry learned | 0.025552 / 0.020805 | 0.001525 / 0.001260 |
| Separate nested transfer | 0.006678 / 0.006337 | 0.001299 / 0.001212 |

Wake wall time includes internal fresh replay. The driver audits again from fresh stores after the timed run.

- **Words.** Both arms returned `b`. The two six-action reader calls supplied the input prefix definitions and child handles. The defining equation at vertex 16 requeued the four-handle chain with IDs 2–5. Receipts 8, 11, 14 and 16 bound the four imports, and the cancellation replayed at vertices 17–67. All 63 call actions survived in the 96-action slice. The ledger charged $38\cdot16+11+11\cdot29+8\cdot34+5=1{,}215$ ticks. There were 11 singleton attempts, eight chain attempts and zero primitive proposals.
- **Decimal.** Both arms spelled `200`. The transitivity receipt at vertex 60 proves $[p]=[r](P)$ with $P=10\cdot1+9$, where $p$ is the left field root and $r$ the inner 9. The goal-root rule adds the right field root, which completes the focus. That receipt binds the support-free slot to $P$. One of six retrievals passed and dispatched, at a cost of 36 ticks. Three resulting equations feed later transitivity steps, retaining 27 of the 29 call actions.
- **Geometry.** Both held-out arms introduced one depth-one intersection witness and one depth-two ray witness. The given $D(A,B)$ queued the I.1 focus and the call ran before any primitive proposal. It supplies the two apex goal receipts, the apex token, distance equations and separation evidence for ray propagation. The second retrieval considered the raw ray's focus. I.1 could hit a distance goal through equality of the radii, and the primitive ray supplied the open betweenness atom. Each retrieval cost 28 ticks.

## Production Sleep

Sleep aligned the checked slices, filtered sites by prompt-rooted provenance, mined recurrent acyclic packs, evaluated both lifting policies and repriced each plan. All searches completed, including the final inline comparisons. Costs are ticks at 16 ticks per unit of $J$. [R1a Revision 5 algorithm and objective](R1a-derived-skills-and-coupled-library-learning.md#2-where-the-open-graphs-come-from)

| Corpus | Slice sizes | Accepted packs $(q,m,p,g)$, all outer-first | Raw to accepted costs | Final setup + corpus replay | Direct edges |
|---|---|---|---|---|---|
| Words | 21, 75, 75 | (2, 51, 6, 4), (2, 6, 1, 4) | 2,736 → 2,006 → 1,986 | 944 + 1,042 | ∅ |
| Decimal | 49, 49 | (2, 29, 4, 7) | 1,568 → 1,192 | 480 + 712 | ∅ |
| Geometry | 22, 22 | (2, 22, 2, 1) | 704 → 424 | 368 + 56 | ∅ |
| Separate Geometry worked corpus | 12, 23, 23 | (3, 12, 2, 1), (2, 23, 2, 1) | 928 → 644 → 528 | 432 + 96 | I.1 → $T$ |

- **Words.** The 51-action inference skill has four input handle ports, two support-free group slots and four equation imports. The six-action reader has one handle port and four probes. It reads, follows and defines at each of the two consecutive input handles.
- **Decimal.** The 29-action carry has two word ports, one tail port, one support-free natural-number slot, one equation import and six probes.
- **Geometry.** The 22-action I.1 has two point ports and one apartness import. It gives both incidences from its joint binder, proves the distance formulas, and emits and reads the apex leaf.

| Corpus | Sites / packs across rounds | Lifts tried / rejected / plans checked | Sleep seconds, 42 / 17 | Peak traced bytes, 42 / 17 |
|---|---:|---:|---:|---:|
| Words | 2,333 / 471 | 24 / 4 / 10 | 1.369848 / 1.234016 | 1,457,671 / 1,457,691 |
| Decimal | 818 / 106 | 4 / 0 / 3 | 0.533032 / 0.509695 | 808,244 / 808,208 |
| Geometry | 330 / 237 | 2 / 0 / 1 | 0.136214 / 0.113431 | 465,688 / 465,704 |
| Separate Geometry worked corpus | 609 / 521 | 4 / 0 / 2 | 0.300193 / 0.270186 | 515,444 / 515,344 |

Sleep wall time covers fresh corpus replay through production verification of the expanded certificates. Peak memory is in bytes of Python allocations tracked by `tracemalloc` during Sleep. The per-phase wall limit was 120 seconds.

## Separate nested dispatch

The worked Geometry corpus trains I.1 and $T$ outside the §1 comparison. Both have two point ports and one apartness import. I.1 and $T$ both passed the same retrieval on $D(A,B)$. Wake selected $T$, expanding I.1 and then the ray on $(A,C,B)$ in one call. The binder depths were one and two. Fresh-store replay checked all 23 call actions in the 46-action slice, including the nested citation wiring and the two emitted roots. The single retrieval cost $30+2$ ticks. One rebuild congruence, 24 finishing actions and six chart rows account for the other 406 ticks. The run succeeded at cap 438 and exhausted at 437. [Worked corpus driver](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_r1a.py)

## Reproduction and verification

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=42 python scripts/verify_r1b.py --check-caps --trace-memory --trace-dir /tmp/r1b-rev7-42
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=17 python scripts/verify_r1b.py --check-caps --trace-memory --compare /tmp/r1b-rev7-42/summary.json --trace-dir /tmp/r1b-rev7-17
```

The seeds agreed on ordered debits, focus sources, full buckets, passing skill IDs, selected bindings and imports, primitive expansions, depths and skips, checked slices, exhausted prefixes, Sleep plans and paired intervals. Fresh R0 §2 stores checked every successful slice at the full budget and at its first successful cap. One tick below, the driver checked exhaustion and exact agreement with the corresponding prefix of debits and actions. It independently re-expanded dispatched calls and checked Sleep's literal wiring and prices. The verdict-channel audit varied constraints, requirements and goals and verified identical primitive actions, outputs and failures. The driver saves replayable traces and supports independent saved-certificate replay via `--replay`, `--domain` and `--prompt`. [Verification driver](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_r1b.py)

Focused publication checks exercised each chain trigger, same-tier coalescing with the direct follow focus, duplicate suppression, exclusion of formed descendants and full retrieval charges on retries. Publishing definitions with distinct hole arguments requeued the same chain after its earlier focus had been consumed.
