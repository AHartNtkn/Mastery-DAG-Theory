# A2. Apex Grade 4 end-to-end audit

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Complete · Eight Grade 4 regimes certified with A3**

## Scope and reproduction

This experiment uses the bare C1 acceptance relations, the [A1 Rev 2 catalogue contract](A1-apex-unified-mastery-dag.md), and the [S1 C5 probe](S1-c123-grade4-probe.md) as the comparison. The 31 declared benchmarks include two horizons for the same Prime task. Each run prices 30 families across all seven units, with one decision controller and exhaustive coverage inside the chosen horizon. It applies both Prime acceptance predicates on their common inscriptions. The extra 20 inscriptions at N=120 exercise the wider declaration. Other families use the finite diagnostic rows in the runner.

```bash
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/run_apex_grade4_31.py
```

Each stratum receives equal question mass. Each inscription in a stratum receives equal conditional mass. The multiplication question includes width strata and dedicated ×10 and ×100 strata. The fixed-operand questions contribute their own deployment mass. When a prompt occurs in more than one question, the catalogue records one execution, applies all acceptance tests and adds their weights.

The dispatcher tests the visible tags in a fixed order and jumps through stable tag slots. Each slot jumps to the chosen controller. Module names and descriptor contents give the physical bindings. The relative ordering of shared sites stays fixed when other blocks change their choice. The solver charges the entire dispatcher, its tag slots, and the union of chosen modules. Its optimality claim concerns the retained executable alternatives and the bounded probe witness search.

The runner calls `solve()` and independently calls `verify()` on each feasible optimum. It links the winner again, decodes the entire image, verifies relocation, and replays the combined installation on every active raw input. Each replay is checked against the record's source sites. Times are local elapsed wall seconds. Depth counts vertices on a longest path. Each vertex row gives the C1 families with assessment counts, a digest of the normalized executable graph, the M4a-auto predicate aliases, the realized novelty `N`, and the fixed reference `R`. The predicate `full` comprises all active assessments of the head. An absent measure has value zero.

Practice uses at most one counterfactual C2 replay of a live replacement per record and key, following A1's bounded witness search. Every credited probe has a checked counterfactual. A miss in the search can withhold credit for a genuine key. Runtime uses 20 attention words, 192 paper cells, and 10,000 ticks. The local linked footprint cap is 32,768 bits and there is no global storage budget. A1 charges `b(B) = 64 + 32C + 64D + 16(K + V_p)` with global limits `(16384, 256, 65535, 65535)`.

Balanced pricing uses `H=190, λ=1500, γ=1`. The high-exposure experiment uses the same prices and raises each fixed-operand question's exposure to 200. This is a sensitivity setting. At exposure 50, the two-guard controller saves about 3,136 deployment ticks relative to prepared Mul. Its standalone code adds 3,648 bits, priced at 7,296 before assessments. The higher setting gives the guards a plausible opportunity to repay that cost. Scaffolding uses `H=170, λ=150, γ=8` and an overload hinge of 50 instead of 100.

## What the all-family replay established

The Sieve transfers through an outer sealed continuation register. Head extraction now follows those register values, including a copied continuation, through the normalized graph. The checker also distinguishes the public entry's own operational body from proper embedded calls. The run checks whole arithmetic factors across the C3c record and tree lowerings, the C3d division rivals and mixed-number adapter, the C3e arithmetic and list routes, and the Order, Round, and measurement alternatives. Low-level helpers such as a digit-column action, a copy, or a Sieve marking walk do not constitute a complete public factor.

A separate compatibility replay linked the first retained schedule of each block and checked both horizons. These rows establish single-image executability on the full diagnostic samples.

| Horizon | Checked raw inputs | `(C,D,K,V_p)` | Image bits | Max entry bits | Peak cells / ticks |
| --- | ---: | --- | ---: | ---: | --- |
| 100 | 585 | (1732, 11, 730, 22) | 68,224 | 17,280 | 72 / 6,965 |
| 120 | 605 | (1772, 11, 730, 22) | 69,504 | 17,280 | 72 / 6,965 |

Both linked candidates decoded byte-for-byte, passed relocation, and replayed every accepted input with unchanged source sites. The normalized heads matched for `angle_add` with `add`, `missing_addend` with `subtract`, and `multiplicative_comparison` with `exact_divide`. The runner obtains these identities from `infer_head()`.

The relocation audit found 222 terminal step keys whose successor was an unexecuted address in another module. Changing only the Prime rival changed that key on an identical fraction conversion trace. Changing only the Batch rival did the same to a Prime trace. A terminal event now has no executed successor in the practice key. The all-family replay found zero terminal seam keys after this fix.

The Prime RR compiler can distinguish the N=100 population from its retained prefix. At N=120, the prefixes of 111 and 113 coincide while their C1 answers differ. The wider run uses the inverse controller. This establishes the rival boundary at the chosen horizons. A Sub → Prime edge still depends on acquisition and the selected graph.

## S1 C5 reference

| Default horizon | Vertices | Covers | Depth | Weak components | Isolates | Strict pairs | Modular bits | C5 objective |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100, graph A | 25 | 21 | 4 | 10 | 9 | 33 | 72,272 | 825,451 |
| 120, graph C | 25 | 22 | 4 | 9 | 8 | 34 | 73,552 | 875,352 |

S1 reported the same default graph in both modes. Order, Round, Hours and Metres were isolates. Interned Mul absorbed the two printed-factor workloads and neither default gave Add → Mul. S1 observed that edge in its storage-constrained N=120 graph B and observed Sub → Prime at default N=120. S1 assigned the three shared heads in its curriculum setup and did not derive progressive scopes. The default assemblies used 1,638 and 1,678 pre-dispatch code and descriptor slots against the old 1,024-address limit. The objectives use different units and calibration, so the C5 values are historical context. [S1 exact results and graphs](S1-c123-grade4-probe.md#exact-solver-results)

## Exact A3 construction

The [A3 constructor](A3-scalable-apex-cpsat-encoding.md) uses a CP-SAT master for installation and local schedule bounds. Both horizons have acyclic potential head graphs. The residual search extends predecessor ideals in head order, charges inherited pairs, and certifies each winner from raw traces. In faithful mode it tests the largest avoiding ideal and separates infeasible donor-closed contexts. The general cyclic search was checked separately against the exhaustive oracle.

Compile time includes first-use guarded histogram construction. Search time includes all CP-SAT calls, Python order extension and cone separation. Constructor wall time also includes certification and the solver's verification of its exact winner. Mode wall adds the runner's independent verification, binary decoding, relocation and winning-image replay. The first regime at each horizon materializes shared practice rows that subsequent regimes reuse. The regime table comes from one eight-mode run with OR-Tools 9.8.3296 and one CP-SAT worker.

## Solver results

| Regime | Mode | A3 status | Exact $J$ | Compile (s) | Search (s) | Constructor (s) | Mode wall (s) | Master variables / constraints |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Balanced N=100 | compulsory | OPTIMAL | `51978733/270` | 8.746 | 0.055 | 10.238 | 11.185 | 81 / 271 |
| Balanced N=100 | faithful | INFEASIBLE | — | 0.230 | 0.200 | 0.431 | 0.431 | 81 / 274 |
| Shortcut exposure N=100 | compulsory | OPTIMAL | `86475557/360` | 0.221 | 0.064 | 1.672 | 2.401 | 81 / 271 |
| Shortcut exposure N=100 | faithful | INFEASIBLE | — | 0.200 | 0.174 | 0.375 | 0.375 | 81 / 274 |
| Scaffolding N=100 | compulsory | OPTIMAL | `42281413/270` | 1.030 | 0.104 | 2.594 | 3.588 | 81 / 273 |
| Scaffolding N=100 | faithful | INFEASIBLE | — | 0.197 | 0.024 | 0.222 | 0.222 | 81 / 272 |
| Balanced N=120 | compulsory | OPTIMAL | `124190803/630` | 8.912 | 0.060 | 10.389 | 11.455 | 75 / 253 |
| Balanced N=120 | faithful | INFEASIBLE | — | 0.206 | 0.191 | 0.397 | 0.397 | 75 / 256 |

The full run took 84.159 s, including discovery, both catalogue builds, the raw faithful checks and all winner replays.
The N=100 and N=120 catalogues contained 1,135 and 1,054 retained traces respectively, with 311 potential scope labels each.
All four winners passed the four independent checks and matched the expected exact objectives, vertex counts, cover counts and strict-pair counts. Scaffolding has 12 progressive stages.

The A2 compile-plus-search baselines were 337.598 s, 1,664.468 s and 622.164 s for Balanced N=100, Balanced N=120 and Shortcut N=100 compulsory respectively. A3 took 8.801 s, 8.972 s and 10.639 s with fresh practice rows, approximately 38.4×, 185.5× and 58.5× faster under the respective run conditions. The Shortcut fresh-row repeat took 13.043 s through all checks and reproduced the same optimum. Its 0.285 s compile-plus-search time in the matrix reused the N=100 practice rows. A2 used four or eight workers and has completed timings for these three cases.

The eight baseline initial models had 88,705–120,665 variables and 362,376–485,584 constraints. A3 finished with 75–81 variables and 253–274 constraints. [A3 baseline measurements](A3-scalable-apex-cpsat-encoding.md#6-measurements-and-audit)

`scripts/verify_apex.py` passed in 9.33 s, including both modes of every exhaustive-oracle fixture and a large-rational master objective. The cyclic nonlocal fixture returned 469 in compulsory mode and 486 in faithful mode, both equal to the oracle with the same minimizing graph.

## Faithful infeasibility certificates

If two native histories enable the same lesson, any faithful predecessor set must be contained in both preparations. When the lesson exceeds the ceiling on their intersection, no faithful order can represent both histories. Add and Sub have no incoming foreign donors, so in any feasible faithful design their selected stages admit separate native histories ending in their full heads. Once held, those full heads cover all corresponding foreign invocations, including ticks that their proper stages could help.

- **Scaffolding N=100, H=170.** Regroup (V289) costs 178 ticks cold, 90 after full Add and 114 after full Sub. The two respective native preparations are disjoint even when they include progressive stages. Their intersection is empty and cannot enable Regroup. This obstruction is independent of the schedule choices.
- **Balanced N=100, H=190.** With either standalone C3d division rival, Reduce stages V113–V118 cost 247, 208, 208, 208, 208 and 244 ticks even with all their active foreign full donors (Add, Sub and GCF). No Reduce lesson can be first. With C3e DivRem (V192), let $A$ be the preparation through full Add and Sub. DivRem costs 191 after $A$, so at least one own proper stage must be selected. For any possible first one $r$, put $P=A\cup\{r\}$. One can learn the general product $M$ and then LCM (V104) from $P$, or learn full DivRem $D$ and then LCM. The table below verifies both paths for every first proper using raw ticks. The common preparation $P$ costs at least 194.9 for LCM. Each of the five Mul choices has the same obstruction.
- **Balanced N=120, H=190.** The same standalone Reduce lower bounds and the same $P\to P+M$ and $P\to P+D$ paths were checked on the 120-horizon records for all five Mul choices. The intersection again costs at least 194.9 for LCM.
- **Shortcut exposure N=100, H=190.** The 100-horizon proof covers all five Mul choices, including both guarded shortcuts. Changing deployment exposure leaves raw acquisition loads and readiness histories unchanged.

The five Mul choices give $N_M(A)=117,117,131,128,136$ ticks respectively. These are the LCM path checks for each possible first DivRem proper. Table values are in tenths of a tick. Both horizons and all five Mul choices gave the same table.

| First proper $r$ | $N_r(A)$ | $N_D(P)$ | $N_{\mathrm{LCM}}(P)$ | $N_{\mathrm{LCM}}(P+M)$ | $N_{\mathrm{LCM}}(P+D)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 193 | 880 | 443 | 2507 | 1600 | 1500 |
| 194 | 880 | 398 | 2210 | 1537 | 1500 |
| 195 | 1550 | 191 | 1949 | 1159 | 1500 |
| 196 | 1240 | 209 | 1967 | 1186 | 1500 |
| 197 | 880 | 398 | 2210 | 1537 | 1500 |
| 198 | 880 | 398 | 2210 | 1537 | 1500 |
| 199 | 1240 | 191 | 1949 | 1159 | 1500 |
| 200 | 1580 | 191 | 1949 | 1159 | 1500 |
| 201 | 1550 | 191 | 1949 | 1159 | 1500 |

The [runner](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_31.py) checks these loads and the relevant invocation and schedule supports from the captured records before solving each horizon. The four faithful runs returned proven infeasibility.

## Verbatim solver reports

## Balanced N=100

### Balanced · compulsory

- A3 status **OPTIMAL**. Constructor wall 10.238304025 s, compile 8.745778500 s, search 0.055166957 s, 81 variables, 271 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 0.947117242 s. Mode total 11.185421267 s.
- `b(B) = 67616`, `(C, D, K, V_p) = (1699, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `5e3df4d978672cebda6b4390df61ed322e19c93ecbea8a12ce0efed2560d23ec`.
- Exact `J = 51978733/270`, deployment `3066559/270`. `|V| = 29`, `|E| = 27`, 79 strict pairs, 5 progressive stages, depth 6 vertices, 5 weak components.
- Winning schedules: `Prime = C3a/RR`, `Add/Sub = C3a/001`, `Mul = C3b/prepared`, `C3e arithmetic = C3e/arithmetic`, `Div = C3e/divisors`, `Batch = C3e/Filter`, `DivRem and improper = C3e/arithmetic with C3d/prefix`, `compare = Sub-backed 1`, `round10 = C3c/scan 1`, `hr_to_min = Mul-backed n*60`, `m_to_cm = Mul-backed n*100`, `standard_to_expanded = C3c/structured`, `expanded_to_standard = C3c/structured`, `mixed_expression = C3c/structured`, `regroup = C3c/structured`, `fraction_to_decimal = C3c/structured`, `decimal_to_fraction = C3c/structured`, `fraction_add = C3c/structured`, `fraction_times_whole = C3c/structured`, `mixed_to_improper = C3c/structured`

```text
V0 head=8891d6c1a3503b6e {'prime100': 101, 'prime120': 101} M4a-auto=full N=41 R=41
V18 head=0ecf26ead4cd9281 {'add': 21, 'angle_add': 16} M4a-auto=full N=151/5 R=257
V21 head=0ecf26ead4cd9281 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 head=10e45155f723c967 {'missing_addend': 16, 'subtract': 16} M4a-auto=full N=204/5 R=264
V30 head=10e45155f723c967 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V33 head=ad98cd92e585efe8 {'multiply': 30, 'times10': 15, 'times100': 15} M4a-auto=full N=117 R=739
V80 head=cc6493768e066af7 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=full N=29 R=816
V95 head=25466175f697cdd8 {'gcf': 13} M4a-auto=full N=88 R=907
V104 head=e5e7f67725f23d1a {'lcm': 13} M4a-auto=full N=36 R=2664
V113 head=a19e799ccb55195c {'reduce_fraction': 12} M4a-auto=full N=51 R=1799
V119 head=9c2b9298b790fdcf {'divisors': 22} M4a-auto=full N=159 R=6965
V129 head=9c2b9298b790fdcf {'divisors': 3} M4a-auto=(('loop-trips', 8), ('probe-cells', 16)) N=73 R=154
V135 head=60b79588d2219e7d {'primes_up_to': 17} M4a-auto=full N=212/5 R=1245
V138 head=60b79588d2219e7d {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=92 R=199
V186 head=cf9a73cb8dea36af {'improper_to_mixed': 11} M4a-auto=full N=181 R=519
V192 head=9f275558d0b12914 {'divide_remainder': 17} M4a-auto=full N=199/5 R=683
V194 head=9f275558d0b12914 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V202 head=6c748ff21e301ea5 {'compare': 20} M4a-auto=full N=20 R=303
V232 head=1ac8c6655664fde8 {'round10': 26} M4a-auto=full N=182 R=182
V250 head=f17cf67449c24cf2 {'hr_to_min': 19} M4a-auto=full N=37 R=550
V277 head=c1076187eb2c1cf5 {'m_to_cm': 16} M4a-auto=full N=38 R=189
V282 head=895283a0e459b485 {'standard_to_expanded': 20} M4a-auto=full N=45 R=45
V283 head=5e36e11e9a3dd138 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=full N=158 R=703
V289 head=1687e197a06be7ce {'regroup': 21} M4a-auto=full N=26 R=178
V291 head=130efef4b61306f0 {'fraction_to_decimal': 21} M4a-auto=full N=61 R=61
V292 head=d03638d5a8577d5f {'decimal_to_fraction': 21} M4a-auto=full N=69 R=69
V294 head=15848945df45bbea {'fraction_add': 10} M4a-auto=full N=47 R=138
V297 head=849b7decf8d51742 {'fraction_times_whole': 12} M4a-auto=full N=47 R=252
V305 head=d4eb4538e670e809 {'mixed_to_improper': 9} M4a-auto=full N=53 R=412

V0 -> V138
V18 -> V33
V18 -> V186
V18 -> V194
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V194
V27 -> V202
V27 -> V289
V30 -> V27
V33 -> V104
V33 -> V250
V33 -> V277
V33 -> V283
V33 -> V297
V33 -> V305
V95 -> V104
V95 -> V113
V129 -> V119
V138 -> V135
V192 -> V80
V192 -> V95
V194 -> V192

Weak components = [(0, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 194, 202, 250, 277, 283, 289, 294, 297, 305), (232,), (282,), (291,), (292,)]
Isolates = [232, 282, 291, 292]
Checked factor occurrences (caller family, active receiver families, count)
compare -> ('missing_addend', 'subtract'): 20
divide_remainder -> ('add', 'angle_add'): 63
divide_remainder -> ('missing_addend', 'subtract'): 98
divisors -> ('missing_addend', 'subtract'): 4576
exact_divide -> ('add', 'angle_add'): 66
exact_divide -> ('divide_remainder',): 13
exact_divide -> ('missing_addend', 'subtract'): 97
expanded_to_standard -> (internal head): 40
expanded_to_standard -> ('add', 'angle_add'): 40
expanded_to_standard -> ('multiply', 'times10', 'times100'): 20
fraction_add -> ('add', 'angle_add'): 10
fraction_times_whole -> (internal head): 24
fraction_times_whole -> ('add', 'angle_add'): 40
fraction_times_whole -> ('multiply', 'times10', 'times100'): 12
gcf -> ('add', 'angle_add'): 50
gcf -> ('divide_remainder',): 38
gcf -> ('missing_addend', 'subtract'): 114
hr_to_min -> (internal head): 38
hr_to_min -> ('add', 'angle_add'): 114
hr_to_min -> ('multiply', 'times10', 'times100'): 19
improper_to_mixed -> (internal head): 11
improper_to_mixed -> ('add', 'angle_add'): 34
improper_to_mixed -> ('missing_addend', 'subtract'): 57
lcm -> (internal head): 26
lcm -> ('add', 'angle_add'): 145
lcm -> ('divide_remainder',): 50
lcm -> ('gcf',): 13
lcm -> ('missing_addend', 'subtract'): 177
lcm -> ('multiply', 'times10', 'times100'): 13
m_to_cm -> (internal head): 32
m_to_cm -> ('add', 'angle_add'): 16
m_to_cm -> ('multiply', 'times10', 'times100'): 16
mixed_expression -> (internal head): 26
mixed_expression -> ('add', 'angle_add'): 70
mixed_expression -> ('multiply', 'times10', 'times100'): 13
mixed_to_improper -> (internal head): 18
mixed_to_improper -> ('add', 'angle_add'): 51
mixed_to_improper -> ('multiply', 'times10', 'times100'): 9
multiplicative_comparison -> ('add', 'angle_add'): 39
multiplicative_comparison -> ('divide_remainder',): 13
multiplicative_comparison -> ('missing_addend', 'subtract'): 70
multiply -> ('add', 'angle_add'): 126
primes_up_to -> ('missing_addend', 'subtract'): 610
primes_up_to -> ('prime100', 'prime120'): 610
reduce_fraction -> ('add', 'angle_add'): 167
reduce_fraction -> ('divide_remainder',): 60
reduce_fraction -> ('gcf',): 12
reduce_fraction -> ('missing_addend', 'subtract'): 266
regroup -> ('add', 'angle_add'): 21
regroup -> ('missing_addend', 'subtract'): 21
times10 -> ('add', 'angle_add'): 15
times100 -> ('add', 'angle_add'): 15
```

### Balanced · faithful

- A3 status **INFEASIBLE**. Constructor wall 0.430540196 s, compile 0.230346076 s, search 0.199849990 s, 81 variables, 274 constraints.

## Balanced N=120

### Balanced · compulsory

- A3 status **OPTIMAL**. Constructor wall 10.388941163 s, compile 8.912256713 s, search 0.059957279 s, 75 variables, 253 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 1.066310054 s. Mode total 11.455251217 s.
- `b(B) = 68896`, `(C, D, K, V_p) = (1739, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `5563211fe96184a0e9f7e69ea40bbc7bfcd9ac03078baf1679debfa4ab4786d8`.
- Exact `J = 124190803/630`, deployment `7278427/630`. `|V| = 30`, `|E| = 28`, 82 strict pairs, 6 progressive stages, depth 6 vertices, 5 weak components.
- Winning schedules: `Prime = C3b/inverse`, `Add/Sub = C3a/001`, `Mul = C3b/prepared`, `C3e arithmetic = C3e/arithmetic`, `Div = C3e/divisors`, `Batch = C3e/Filter`, `DivRem and improper = C3e/arithmetic with C3d/prefix`, `compare = Sub-backed 1`, `round10 = C3c/scan 1`, `hr_to_min = Mul-backed n*60`, `m_to_cm = Mul-backed n*100`, `standard_to_expanded = C3c/structured`, `expanded_to_standard = C3c/structured`, `mixed_expression = C3c/structured`, `regroup = C3c/structured`, `fraction_to_decimal = C3c/structured`, `decimal_to_fraction = C3c/structured`, `fraction_add = C3c/structured`, `fraction_times_whole = C3c/structured`, `mixed_to_improper = C3c/structured`

```text
V0 head=1a9efbcf3a4d5d2a {'prime100': 101, 'prime120': 121} M4a-auto=full N=228/5 R=628
V13 head=1a9efbcf3a4d5d2a {'prime100': 4, 'prime120': 4} M4a-auto=(('probe-cells', 2),) N=61 R=65
V18 head=0ecf26ead4cd9281 {'add': 21, 'angle_add': 16} M4a-auto=full N=151/5 R=257
V21 head=0ecf26ead4cd9281 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 head=10e45155f723c967 {'missing_addend': 16, 'subtract': 16} M4a-auto=full N=204/5 R=264
V30 head=10e45155f723c967 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V33 head=ad98cd92e585efe8 {'multiply': 30, 'times10': 15, 'times100': 15} M4a-auto=full N=117 R=739
V80 head=cc6493768e066af7 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=full N=29 R=816
V95 head=25466175f697cdd8 {'gcf': 13} M4a-auto=full N=88 R=907
V104 head=e5e7f67725f23d1a {'lcm': 13} M4a-auto=full N=36 R=2664
V113 head=a19e799ccb55195c {'reduce_fraction': 12} M4a-auto=full N=51 R=1799
V119 head=9c2b9298b790fdcf {'divisors': 22} M4a-auto=full N=159 R=6965
V129 head=9c2b9298b790fdcf {'divisors': 3} M4a-auto=(('loop-trips', 8), ('probe-cells', 16)) N=73 R=154
V135 head=60b79588d2219e7d {'primes_up_to': 17} M4a-auto=full N=817/5 R=1245
V138 head=60b79588d2219e7d {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=149 R=199
V186 head=cf9a73cb8dea36af {'improper_to_mixed': 11} M4a-auto=full N=181 R=519
V192 head=9f275558d0b12914 {'divide_remainder': 17} M4a-auto=full N=199/5 R=683
V194 head=9f275558d0b12914 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V202 head=6c748ff21e301ea5 {'compare': 20} M4a-auto=full N=20 R=303
V232 head=1ac8c6655664fde8 {'round10': 26} M4a-auto=full N=182 R=182
V250 head=f17cf67449c24cf2 {'hr_to_min': 19} M4a-auto=full N=37 R=550
V277 head=c1076187eb2c1cf5 {'m_to_cm': 16} M4a-auto=full N=38 R=189
V282 head=895283a0e459b485 {'standard_to_expanded': 20} M4a-auto=full N=45 R=45
V283 head=5e36e11e9a3dd138 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=full N=158 R=703
V289 head=1687e197a06be7ce {'regroup': 21} M4a-auto=full N=26 R=178
V291 head=130efef4b61306f0 {'fraction_to_decimal': 21} M4a-auto=full N=61 R=61
V292 head=d03638d5a8577d5f {'decimal_to_fraction': 21} M4a-auto=full N=69 R=69
V294 head=15848945df45bbea {'fraction_add': 10} M4a-auto=full N=47 R=138
V297 head=849b7decf8d51742 {'fraction_times_whole': 12} M4a-auto=full N=47 R=252
V305 head=d4eb4538e670e809 {'mixed_to_improper': 9} M4a-auto=full N=53 R=412

V13 -> V0
V18 -> V33
V18 -> V186
V18 -> V194
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V13
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V194
V27 -> V202
V27 -> V289
V30 -> V27
V33 -> V104
V33 -> V250
V33 -> V277
V33 -> V283
V33 -> V297
V33 -> V305
V95 -> V104
V95 -> V113
V129 -> V119
V138 -> V135
V192 -> V80
V192 -> V95
V194 -> V192

Weak components = [(0, 13, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 194, 202, 250, 277, 283, 289, 294, 297, 305), (232,), (282,), (291,), (292,)]
Isolates = [232, 282, 291, 292]
Checked factor occurrences (caller family, active receiver families, count)
compare -> ('missing_addend', 'subtract'): 20
divide_remainder -> ('add', 'angle_add'): 63
divide_remainder -> ('missing_addend', 'subtract'): 98
divisors -> ('missing_addend', 'subtract'): 4576
exact_divide -> ('add', 'angle_add'): 66
exact_divide -> ('divide_remainder',): 13
exact_divide -> ('missing_addend', 'subtract'): 97
expanded_to_standard -> (internal head): 40
expanded_to_standard -> ('add', 'angle_add'): 40
expanded_to_standard -> ('multiply', 'times10', 'times100'): 20
fraction_add -> ('add', 'angle_add'): 10
fraction_times_whole -> (internal head): 24
fraction_times_whole -> ('add', 'angle_add'): 40
fraction_times_whole -> ('multiply', 'times10', 'times100'): 12
gcf -> ('add', 'angle_add'): 50
gcf -> ('divide_remainder',): 38
gcf -> ('missing_addend', 'subtract'): 114
hr_to_min -> (internal head): 38
hr_to_min -> ('add', 'angle_add'): 114
hr_to_min -> ('multiply', 'times10', 'times100'): 19
improper_to_mixed -> (internal head): 11
improper_to_mixed -> ('add', 'angle_add'): 34
improper_to_mixed -> ('missing_addend', 'subtract'): 57
lcm -> (internal head): 26
lcm -> ('add', 'angle_add'): 145
lcm -> ('divide_remainder',): 50
lcm -> ('gcf',): 13
lcm -> ('missing_addend', 'subtract'): 177
lcm -> ('multiply', 'times10', 'times100'): 13
m_to_cm -> (internal head): 32
m_to_cm -> ('add', 'angle_add'): 16
m_to_cm -> ('multiply', 'times10', 'times100'): 16
mixed_expression -> (internal head): 26
mixed_expression -> ('add', 'angle_add'): 70
mixed_expression -> ('multiply', 'times10', 'times100'): 13
mixed_to_improper -> (internal head): 18
mixed_to_improper -> ('add', 'angle_add'): 51
mixed_to_improper -> ('multiply', 'times10', 'times100'): 9
multiplicative_comparison -> ('add', 'angle_add'): 39
multiplicative_comparison -> ('divide_remainder',): 13
multiplicative_comparison -> ('missing_addend', 'subtract'): 70
multiply -> ('add', 'angle_add'): 126
prime100 -> ('missing_addend', 'subtract'): 3864
prime120 -> ('missing_addend', 'subtract'): 5581
primes_up_to -> (internal head): 610
primes_up_to -> ('missing_addend', 'subtract'): 610
reduce_fraction -> ('add', 'angle_add'): 167
reduce_fraction -> ('divide_remainder',): 60
reduce_fraction -> ('gcf',): 12
reduce_fraction -> ('missing_addend', 'subtract'): 266
regroup -> ('add', 'angle_add'): 21
regroup -> ('missing_addend', 'subtract'): 21
times10 -> ('add', 'angle_add'): 15
times100 -> ('add', 'angle_add'): 15
```

### Balanced · faithful

- A3 status **INFEASIBLE**. Constructor wall 0.397103027 s, compile 0.205643831 s, search 0.191188017 s, 75 variables, 256 constraints.

## Shortcut exposure N=100

### Shortcut exposure · compulsory

- A3 status **OPTIMAL**. Constructor wall 1.671659750 s, compile 0.220986663 s, search 0.063555703 s, 81 variables, 271 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 0.729143913 s. Mode total 2.400803663 s.
- `b(B) = 70880`, `(C, D, K, V_p) = (1801, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `09335f398c37770e777fe527e22c471d523c6ea4be5237487a523884d49ce06d`.
- Exact `J = 86475557/360`, deployment `3538489/72`. `|V| = 31`, `|E| = 27`, 79 strict pairs, 5 progressive stages, depth 6 vertices, 7 weak components.
- Winning schedules: `Prime = C3a/RR`, `Add/Sub = C3a/001`, `Mul = C3b/prepared+x10+x100`, `C3e arithmetic = C3e/arithmetic`, `Div = C3e/divisors`, `Batch = C3e/Filter`, `DivRem and improper = C3e/arithmetic with C3d/prefix`, `compare = Sub-backed 1`, `round10 = C3c/scan 1`, `hr_to_min = Mul-backed n*60`, `m_to_cm = Mul-backed n*100`, `standard_to_expanded = C3c/structured`, `expanded_to_standard = C3c/structured`, `mixed_expression = C3c/structured`, `regroup = C3c/structured`, `fraction_to_decimal = C3c/structured`, `decimal_to_fraction = C3c/structured`, `fraction_add = C3c/structured`, `fraction_times_whole = C3c/structured`, `mixed_to_improper = C3c/structured`

```text
V0 head=8891d6c1a3503b6e {'prime100': 101, 'prime120': 101} M4a-auto=full N=41 R=41
V18 head=0ecf26ead4cd9281 {'add': 21, 'angle_add': 16} M4a-auto=full N=151/5 R=257
V21 head=0ecf26ead4cd9281 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 head=10e45155f723c967 {'missing_addend': 16, 'subtract': 16} M4a-auto=full N=204/5 R=264
V30 head=10e45155f723c967 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V33 head=ad98cd92e585efe8 {'multiply': 22} M4a-auto=full N=136 R=739
V64 head=d0f86b65e4289571 {'multiply': 4, 'times10': 15} M4a-auto=full N=127 R=127
V72 head=3adbb93a3a909513 {'multiply': 4, 'times100': 15} M4a-auto=full N=144 R=134
V80 head=cc6493768e066af7 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=full N=29 R=816
V95 head=25466175f697cdd8 {'gcf': 13} M4a-auto=full N=88 R=907
V104 head=e5e7f67725f23d1a {'lcm': 13} M4a-auto=full N=36 R=2664
V113 head=a19e799ccb55195c {'reduce_fraction': 12} M4a-auto=full N=51 R=1799
V119 head=9c2b9298b790fdcf {'divisors': 22} M4a-auto=full N=159 R=6965
V129 head=9c2b9298b790fdcf {'divisors': 3} M4a-auto=(('loop-trips', 8), ('probe-cells', 16)) N=73 R=154
V135 head=60b79588d2219e7d {'primes_up_to': 17} M4a-auto=full N=212/5 R=1245
V138 head=60b79588d2219e7d {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=92 R=199
V186 head=cf9a73cb8dea36af {'improper_to_mixed': 11} M4a-auto=full N=181 R=519
V192 head=9f275558d0b12914 {'divide_remainder': 17} M4a-auto=full N=199/5 R=683
V194 head=9f275558d0b12914 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V202 head=6c748ff21e301ea5 {'compare': 20} M4a-auto=full N=20 R=303
V232 head=1ac8c6655664fde8 {'round10': 26} M4a-auto=full N=182 R=182
V250 head=f17cf67449c24cf2 {'hr_to_min': 19} M4a-auto=full N=37 R=550
V277 head=c1076187eb2c1cf5 {'m_to_cm': 16} M4a-auto=full N=38 R=189
V282 head=895283a0e459b485 {'standard_to_expanded': 20} M4a-auto=full N=45 R=45
V283 head=5e36e11e9a3dd138 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=full N=158 R=703
V289 head=1687e197a06be7ce {'regroup': 21} M4a-auto=full N=26 R=178
V291 head=130efef4b61306f0 {'fraction_to_decimal': 21} M4a-auto=full N=61 R=61
V292 head=d03638d5a8577d5f {'decimal_to_fraction': 21} M4a-auto=full N=69 R=69
V294 head=15848945df45bbea {'fraction_add': 10} M4a-auto=full N=47 R=138
V297 head=849b7decf8d51742 {'fraction_times_whole': 12} M4a-auto=full N=47 R=252
V305 head=d4eb4538e670e809 {'mixed_to_improper': 9} M4a-auto=full N=53 R=412

V0 -> V138
V18 -> V33
V18 -> V186
V18 -> V194
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V194
V27 -> V202
V27 -> V289
V30 -> V27
V33 -> V104
V33 -> V250
V33 -> V277
V33 -> V283
V33 -> V297
V33 -> V305
V95 -> V104
V95 -> V113
V129 -> V119
V138 -> V135
V192 -> V80
V192 -> V95
V194 -> V192

Weak components = [(0, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 194, 202, 250, 277, 283, 289, 294, 297, 305), (64,), (72,), (232,), (282,), (291,), (292,)]
Isolates = [64, 72, 232, 282, 291, 292]
Checked factor occurrences (caller family, active receiver families, count)
compare -> ('missing_addend', 'subtract'): 20
divide_remainder -> ('add', 'angle_add'): 63
divide_remainder -> ('missing_addend', 'subtract'): 98
divisors -> ('missing_addend', 'subtract'): 4576
exact_divide -> ('add', 'angle_add'): 66
exact_divide -> ('divide_remainder',): 13
exact_divide -> ('missing_addend', 'subtract'): 97
expanded_to_standard -> (internal head): 40
expanded_to_standard -> ('add', 'angle_add'): 40
expanded_to_standard -> ('multiply',): 20
fraction_add -> ('add', 'angle_add'): 10
fraction_times_whole -> (internal head): 24
fraction_times_whole -> ('add', 'angle_add'): 40
fraction_times_whole -> ('multiply',): 12
gcf -> ('add', 'angle_add'): 50
gcf -> ('divide_remainder',): 38
gcf -> ('missing_addend', 'subtract'): 114
hr_to_min -> (internal head): 38
hr_to_min -> ('add', 'angle_add'): 114
hr_to_min -> ('multiply',): 19
improper_to_mixed -> (internal head): 11
improper_to_mixed -> ('add', 'angle_add'): 34
improper_to_mixed -> ('missing_addend', 'subtract'): 57
lcm -> (internal head): 26
lcm -> ('add', 'angle_add'): 145
lcm -> ('divide_remainder',): 50
lcm -> ('gcf',): 13
lcm -> ('missing_addend', 'subtract'): 177
lcm -> ('multiply',): 13
m_to_cm -> (internal head): 32
m_to_cm -> ('add', 'angle_add'): 16
m_to_cm -> ('multiply',): 16
mixed_expression -> (internal head): 26
mixed_expression -> ('add', 'angle_add'): 70
mixed_expression -> ('multiply',): 13
mixed_to_improper -> (internal head): 18
mixed_to_improper -> ('add', 'angle_add'): 51
mixed_to_improper -> ('multiply',): 9
multiplicative_comparison -> ('add', 'angle_add'): 39
multiplicative_comparison -> ('divide_remainder',): 13
multiplicative_comparison -> ('missing_addend', 'subtract'): 70
multiply -> ('add', 'angle_add'): 118
primes_up_to -> ('missing_addend', 'subtract'): 610
primes_up_to -> ('prime100', 'prime120'): 610
reduce_fraction -> ('add', 'angle_add'): 167
reduce_fraction -> ('divide_remainder',): 60
reduce_fraction -> ('gcf',): 12
reduce_fraction -> ('missing_addend', 'subtract'): 266
regroup -> ('add', 'angle_add'): 21
regroup -> ('missing_addend', 'subtract'): 21
```

### Shortcut exposure · faithful

- A3 status **INFEASIBLE**. Constructor wall 0.374893176 s, compile 0.200481798 s, search 0.174084688 s, 81 variables, 274 constraints.

## Scaffolding N=100

### Scaffolding · compulsory

- A3 status **OPTIMAL**. Constructor wall 2.594465664 s, compile 1.030015966 s, search 0.104304160 s, 81 variables, 273 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 0.993416728 s. Mode total 3.587882392 s.
- `b(B) = 67616`, `(C, D, K, V_p) = (1699, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `5e3df4d978672cebda6b4390df61ed322e19c93ecbea8a12ce0efed2560d23ec`.
- Exact `J = 42281413/270`, deployment `3066559/270`. `|V| = 36`, `|E| = 34`, 117 strict pairs, 12 progressive stages, depth 7 vertices, 5 weak components.
- Winning schedules: `Prime = C3a/RR`, `Add/Sub = C3a/001`, `Mul = C3b/prepared`, `C3e arithmetic = C3e/arithmetic`, `Div = C3e/divisors`, `Batch = C3e/Filter`, `DivRem and improper = C3e/arithmetic with C3d/prefix`, `compare = Sub-backed 1`, `round10 = C3c/scan 1`, `hr_to_min = Mul-backed n*60`, `m_to_cm = Mul-backed n*100`, `standard_to_expanded = C3c/structured`, `expanded_to_standard = C3c/structured`, `mixed_expression = C3c/structured`, `regroup = C3c/structured`, `fraction_to_decimal = C3c/structured`, `decimal_to_fraction = C3c/structured`, `fraction_add = C3c/structured`, `fraction_times_whole = C3c/structured`, `mixed_to_improper = C3c/structured`

```text
V0 head=8891d6c1a3503b6e {'prime100': 101, 'prime120': 101} M4a-auto=full N=41 R=41
V18 head=0ecf26ead4cd9281 {'add': 21, 'angle_add': 16} M4a-auto=full N=151/5 R=257
V21 head=0ecf26ead4cd9281 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 head=10e45155f723c967 {'missing_addend': 16, 'subtract': 16} M4a-auto=full N=204/5 R=264
V30 head=10e45155f723c967 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V33 head=ad98cd92e585efe8 {'multiply': 30, 'times10': 15, 'times100': 15} M4a-auto=full N=61/2 R=739
V40 head=ad98cd92e585efe8 {'multiply': 1} M4a-auto=(('loop-trips', 4),) N=45 R=65
V80 head=cc6493768e066af7 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=full N=29 R=816
V95 head=25466175f697cdd8 {'gcf': 13} M4a-auto=full N=53/5 R=907
V98 head=25466175f697cdd8 {'gcf': 1} M4a-auto=(('loop-trips', 4),) N=67 R=273
V104 head=e5e7f67725f23d1a {'lcm': 13} M4a-auto=full N=36 R=2664
V113 head=a19e799ccb55195c {'reduce_fraction': 12} M4a-auto=full N=51 R=1799
V119 head=9c2b9298b790fdcf {'divisors': 22} M4a-auto=full N=642/5 R=6965
V126 head=9c2b9298b790fdcf {'divisors': 1} M4a-auto=(('cells', 4), ('loop-trips', 1), ('loop-trips', 2), ('probe-cells', 8)) N=50 R=71
V130 head=9c2b9298b790fdcf {'divisors': 11} M4a-auto=(('loop-trips', 64),) N=401/10 R=662
V135 head=60b79588d2219e7d {'primes_up_to': 17} M4a-auto=full N=212/5 R=1245
V136 head=60b79588d2219e7d {'primes_up_to': 3} M4a-auto=(('ticks', 64), ('cells', 4), ('loop-trips', 1), ('loop-trips', 2), ('probe-cells', 4)) N=44 R=62
V138 head=60b79588d2219e7d {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=31/2 R=199
V186 head=cf9a73cb8dea36af {'improper_to_mixed': 11} M4a-auto=full N=469/10 R=519
V187 head=cf9a73cb8dea36af {'improper_to_mixed': 2} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8)) N=99 R=186
V192 head=9f275558d0b12914 {'divide_remainder': 17} M4a-auto=full N=199/5 R=683
V194 head=9f275558d0b12914 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V202 head=6c748ff21e301ea5 {'compare': 20} M4a-auto=full N=20 R=303
V232 head=1ac8c6655664fde8 {'round10': 26} M4a-auto=full N=28 R=182
V236 head=1ac8c6655664fde8 {'round10': 5} M4a-auto=(('loop-trips', 2),) N=56 R=56
V250 head=f17cf67449c24cf2 {'hr_to_min': 19} M4a-auto=full N=37 R=550
V277 head=c1076187eb2c1cf5 {'m_to_cm': 16} M4a-auto=full N=38 R=189
V282 head=895283a0e459b485 {'standard_to_expanded': 20} M4a-auto=full N=45 R=45
V283 head=5e36e11e9a3dd138 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=full N=79/5 R=703
V286 head=5e36e11e9a3dd138 {'expanded_to_standard': 20, 'mixed_expression': 4} M4a-auto=(('cells', 16),) N=109 R=362
V289 head=1687e197a06be7ce {'regroup': 21} M4a-auto=full N=26 R=178
V291 head=130efef4b61306f0 {'fraction_to_decimal': 21} M4a-auto=full N=61 R=61
V292 head=d03638d5a8577d5f {'decimal_to_fraction': 21} M4a-auto=full N=69 R=69
V294 head=15848945df45bbea {'fraction_add': 10} M4a-auto=full N=47 R=138
V297 head=849b7decf8d51742 {'fraction_times_whole': 12} M4a-auto=full N=47 R=252
V305 head=d4eb4538e670e809 {'mixed_to_improper': 9} M4a-auto=full N=53 R=412

V0 -> V136
V18 -> V40
V18 -> V187
V18 -> V194
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V126
V27 -> V136
V27 -> V187
V27 -> V194
V27 -> V202
V27 -> V289
V30 -> V27
V33 -> V104
V33 -> V250
V33 -> V277
V33 -> V286
V33 -> V297
V33 -> V305
V40 -> V33
V95 -> V104
V95 -> V113
V98 -> V95
V126 -> V130
V130 -> V119
V136 -> V138
V138 -> V135
V187 -> V186
V192 -> V80
V192 -> V98
V194 -> V192
V236 -> V232
V286 -> V283

Weak components = [(0, 18, 21, 27, 30, 33, 40, 80, 95, 98, 104, 113, 119, 126, 130, 135, 136, 138, 186, 187, 192, 194, 202, 250, 277, 283, 286, 289, 294, 297, 305), (232, 236), (282,), (291,), (292,)]
Isolates = [282, 291, 292]
Checked factor occurrences (caller family, active receiver families, count)
compare -> ('missing_addend', 'subtract'): 20
divide_remainder -> ('add', 'angle_add'): 63
divide_remainder -> ('missing_addend', 'subtract'): 98
divisors -> ('missing_addend', 'subtract'): 4576
exact_divide -> ('add', 'angle_add'): 66
exact_divide -> ('divide_remainder',): 13
exact_divide -> ('missing_addend', 'subtract'): 97
expanded_to_standard -> (internal head): 40
expanded_to_standard -> ('add', 'angle_add'): 40
expanded_to_standard -> ('multiply', 'times10', 'times100'): 20
fraction_add -> ('add', 'angle_add'): 10
fraction_times_whole -> (internal head): 24
fraction_times_whole -> ('add', 'angle_add'): 40
fraction_times_whole -> ('multiply', 'times10', 'times100'): 12
gcf -> ('add', 'angle_add'): 50
gcf -> ('divide_remainder',): 38
gcf -> ('missing_addend', 'subtract'): 114
hr_to_min -> (internal head): 38
hr_to_min -> ('add', 'angle_add'): 114
hr_to_min -> ('multiply', 'times10', 'times100'): 19
improper_to_mixed -> (internal head): 11
improper_to_mixed -> ('add', 'angle_add'): 34
improper_to_mixed -> ('missing_addend', 'subtract'): 57
lcm -> (internal head): 26
lcm -> ('add', 'angle_add'): 145
lcm -> ('divide_remainder',): 50
lcm -> ('gcf',): 13
lcm -> ('missing_addend', 'subtract'): 177
lcm -> ('multiply', 'times10', 'times100'): 13
m_to_cm -> (internal head): 32
m_to_cm -> ('add', 'angle_add'): 16
m_to_cm -> ('multiply', 'times10', 'times100'): 16
mixed_expression -> (internal head): 26
mixed_expression -> ('add', 'angle_add'): 70
mixed_expression -> ('multiply', 'times10', 'times100'): 13
mixed_to_improper -> (internal head): 18
mixed_to_improper -> ('add', 'angle_add'): 51
mixed_to_improper -> ('multiply', 'times10', 'times100'): 9
multiplicative_comparison -> ('add', 'angle_add'): 39
multiplicative_comparison -> ('divide_remainder',): 13
multiplicative_comparison -> ('missing_addend', 'subtract'): 70
multiply -> ('add', 'angle_add'): 126
primes_up_to -> ('missing_addend', 'subtract'): 610
primes_up_to -> ('prime100', 'prime120'): 610
reduce_fraction -> ('add', 'angle_add'): 167
reduce_fraction -> ('divide_remainder',): 60
reduce_fraction -> ('gcf',): 12
reduce_fraction -> ('missing_addend', 'subtract'): 266
regroup -> ('add', 'angle_add'): 21
regroup -> ('missing_addend', 'subtract'): 21
times10 -> ('add', 'angle_add'): 15
times100 -> ('add', 'angle_add'): 15
```

### Scaffolding · faithful

- A3 status **INFEASIBLE**. Constructor wall 0.221592515 s, compile 0.197166830 s, search 0.024182668 s, 81 variables, 272 constraints.
