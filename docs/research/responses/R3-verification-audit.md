# R3 Stage 2 verification audit

The cold constructor starts with R0 declarations and raw prompts. Each training item runs Wake with an empty library. Production Sleep receives only checked slices, then R3 prices every repertoire and every preparation background in the frozen dictionary. The ZX, guarded algebra and worked Euclid plans enter through the conditional checked-plan interface.

## R3 §6 checks

**Empty-focus switches.** Each cold prompt took 126 ticks and yielded a six-action slice. Sleep charged 576 → 475 → 380. In repertoire order ∅, X, Y, XY, the best-branch pairs were (126,126), (33,161), (161,33), (34,34). Committed Wake gave (34,64) at XY. Both preparation costs were 112. All three solvers found the XY antichain at (34,34), with numeric key **(294,2,0,224,68,0)**. The feasible family was empty at (33,33), and also at (34,34) in committed mode.

**R2b Euclid.** Preparation at ST was 208 for S and 384 → 224 for T when S became available. The terminal transfer table agreed in both best-branch and committed modes.

| Task | ∅ | S | T | ST |
| --- | ---: | ---: | ---: | ---: |
| Open transfer | 3350 | 3213 | 434 | 438 |
| Prompted transfer | 3353 | 3216 | 438 | 442 |
| Prompted checkpoint, best branch | 504 | 209 | 210 | 213 |
| Prompted checkpoint, committed | 504 | 209 | 210 | 214 |

The final prompted certificate reused the checkpoint root. At readiness threshold 224 and committed I.1/open-transfer bounds (214,438), the unique feasible order was S<T, with numeric key **(1087,2,1,432,652,1)**. At (213,438), all three solvers returned infeasibility. Adding T to S raised the best I.1 cost from 209 to 213 and the committed cost from 209 to 214. Both singletons passed at 210 while ST failed. In the irreversible learning experiment with U, ST and SU were attainable and STU was unreachable. Reserving against STU raised T's preparation cost with S and U to 228.

**R2a peer rewriting.** The five-graph plan gave W preparation 208 → 197 → 186, with 11 ticks of strict help from each of F_T and C. The four foundations cost 48 apiece, and W's fan-free reference was 17. The replayed weighted corpus cost 46,388 ticks. Both reciprocal phase choices P↔TT and P↔SS and the reciprocal MD↔H rewrites appeared through depths two and four. The growing phase route traversed (ST)T on its way to T. W reached T in one outer step. The only preparation edges were F_T→W and C→W.

| Tree | Prefix counts at depths 0–4 | Minimum completion at depth 2 / 4 |
| --- | --- | ---: |
| Phase | 1, 17, 306, 6593, 166589 | 962 / 962 |
| Bialgebra | 1, 2, 20, 208, 3352 | 608 / 608 |

Independent depth runs agreed on their shared prefixes, including marked keys, scan charges and receipts. Below the minimum tick cap the corresponding depth-two task failed with the same tree. A 55-vertex guarded replay used the same Unit receipt for both cancellation directions. At the supported and unsupported names retrieval cost 19 and 18 respectively, and the unsupported cancellation was refused. The guarded weighted corpus cost 8,718 ticks.

**R2c Euclid.** The doubled plan cost 3,616 → 1,840 ticks. At threshold 416, G→A reduced preparation from 768 to 402 and G→Angle reduced it from 528 to 162. Both strictly helped and were compulsory at full repertoire. B cost 384 as a foundation with zero I.9 prerequisites. Both checked midpoint calls cost 28 in their respective indices. Depth-two Wake skipped the constructions at binder depths four and three. In the disjunctive plan, E₀ and G cost 96 and 416, and A cost 768 alone, 720 after E₀ and 397 after G. At threshold 720 the two pairs were reachable and their intersection {A} was unreachable.

## Bare manifests

All three runs used readiness threshold 4096, unit objective weights and linear load with β=1 and γ=0. Each profile fixed its test inputs and bounds before optimization. The numeric key is (J,n,r,Φ,D,e′).

| Manifest | Cold training ticks | Sleep ticks | Held-out costs by mask | Winner |
| --- | --- | --- | --- | --- |
| Words | 436, 6995, 7027 | 2736 → 1986 | 7802, 8432, 1186, 1215 | (2019,1,0,832,1186,0) |
| Decimal | 3301, 3301 | 1568 → 1192 | 135161, 135371 | (45884,1,0,480,45403,0) |
| Geometry | 504, 504 | 704 → 424 | 3350, 3037 | (3406,1,0,368,3037,0) |

Words used a hard bound of 1215 and chose the 51-action graph. Geometry used 3037 and chose the 22-action graph. The Decimal profile assigned each of its three inputs mass 1/3 with a worst bound of 135371. The selected 29-action graph reduced each familiar prompt from 3301 to 419 ticks.

**Discrepancy.** The four numerical checks specified in R3 §6 matched. The added Decimal manifest did **not** reproduce R1b's 6,353-tick learned transfer. The two Decimal lifts tie at 1,192 training ticks. R3's least-serialization tie-break selects the descending lift, which takes **135,371** ticks on 199 + 1. Empty Wake takes **135,161**. R1b's outer-first lift still takes **6,353** under its separate regression driver. The R3 held-out-only profile at 6,353 is certified infeasible. The three-input profile above accounts for the tradeoff explicitly.

## Solver and replay evidence

Branch-and-bound, CP-SAT and direct strict-order enumeration agreed on every reported full key and on the full feasible families before incumbent pruning. The checker regenerated the rows, dictionary and preparation cuts with fresh R0 replay, then replayed every certificate split, leaf justification and winner. Infeasibility certificates used zero incumbent pruning. The two hash seeds agreed on the cold plans, ordered task traces, cuts, pricing rows, certificate fingerprints and conditional check output.

Exactness covers the discovered dictionary and the declared finite search modes. Sleep's training-price ties can change terminal reach, as Decimal demonstrates. Finite peer depth requires finite residual choices.

## Reproduction

The complete R3 driver launches both hash seeds. This workspace has OR-Tools 9.8.3296 on system Python 3.10.

```sh
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src
/usr/bin/python3 scripts/verify_r3.py
PYTHONHASHSEED=42 /usr/bin/python3 scripts/verify_r1a.py
PYTHONHASHSEED=42 /usr/bin/python3 scripts/verify_r1b.py --check-caps
```

The R1a and R1b regression drivers both passed. R1b checked first-success budget boundaries and their preceding exhausted prefixes.
