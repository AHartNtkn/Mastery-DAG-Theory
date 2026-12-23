# A2. Apex Grade 4 end-to-end audit

**Draft · Milestone A2 validation, Step 4**

## Scope and reproduction

This experiment uses the bare C1 acceptance relations, the [A1 Rev 2 constructor](A1-apex-unified-mastery-dag.md), and the [S1 C5 probe](S1-c123-grade4-probe.md) as the comparison. The 31 declared benchmarks include two horizons for the same Prime task. Each run prices 30 families across all seven units, with one decision controller and exhaustive coverage inside the chosen horizon. It applies both Prime acceptance predicates on their common inscriptions. The extra 20 inscriptions at N=120 exercise the wider declaration. Other families use the finite diagnostic rows in the runner.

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

## Exact compilation

The four default scope observables are ticks, peak paper cells, loop trips, and distinct probe cells. An executed cycle contributes one trip when the path returns to a site already on the current activation's path. This count is invariant under code relocation. The separate A1 Div(11) reproduction enables the optional per-latch count. Counterfactual probe eligibility is shared by identical image bytes, raw input and practice key under the same execution limits.

The feasibility pass gives each surviving coactive donor every possible guarded contribution and eliminates a stage only if its assessments still exceed the ceiling in every admissible extension. An optimistic acquisition closure also rules out stages stranded behind an acquisition cycle. For cost dominance, the sum of each target's maximum possible one-stage saving, multiplied by $1+\gamma$, bounds the cost of removing the stage. The readiness check must apply to every feasible held set. The compiler first identifies donors that every such set must hold and tests readiness using those donors alone, with only guaranteed credit. If a compulsory deletion could disrupt another proper stage's required precedence downstream, the compiler keeps the candidate. The cost comparison is strict and includes a lower bound on the stage's lesson price.

A cover cannot jump over a mandatory ancestor. If a necessarily coactive row's optimistic minimum already equals or exceeds another row's cold maximum, the latter row cannot affect any acquisition or cover test. The model encodes the transitive reduction with direct no-bypass clauses. It adds exact withholding and faithful avoiding-ideal constraints when a relaxed optimum violates them. Once a proved optimum passes all cover checks, the relaxation's bound proves optimality for the original model. The independent verifier reads raw tick donors and does not use the reductions.

The earlier N=100 compulsory case compiled 921 potential scope labels and reached 2,411,892 variables and 9,275,951 constraints at order compilation. The four structural observables yield 311 potential labels at N=100. The dimensions below refer to each final CP-SAT model, including any cover constraints added during separation, and the timings include every solve needed to prove its result.

## Comparison and validation status

| Balanced comparison | S1 N=100 | Apex N=100 compulsory | S1 N=120 | Apex N=120 compulsory |
| --- | ---: | ---: | ---: | ---: |
| Vertices / covers | 25 / 21 | 29 / 27 | 25 / 22 | 30 / 28 |
| Depth / components / isolates | 4 / 10 / 9 | 6 / 5 / 4 | 4 / 9 / 8 | 6 / 5 / 4 |
| Add → Mul | Absent | Cover | Absent | Cover |
| Mul → Hours and Metres | Both absent | Both covers | Both absent | Both covers |
| Sub → Order | Absent | Cover | Absent | Cover |
| Add → Round | Absent | Absent | Absent | Absent |
| Sub → Prime | Absent | Absent | Cover | Through the proper Prime stage |

The two verified balanced graphs share four isolates: Round, Expand, fraction-to-decimal and decimal-to-fraction. The Round scan is learnable from empty mastery at load 182 under $H=190$. Both winners retain ×10 and ×100 in the full product head and derive proper stages for Add, Sub, DivRem, Div and Batch. N=120 also derives a proper inverse Prime stage with at most two distinct probe cells. Sub covers that stage, which in turn covers full Prime.

At exposure 200, the compulsory optimum selects both shift guards and produces two separate full heads. Each head assesses 15 fixed-operand inscriptions and four ordinary multiply inscriptions routed to the same controller. Both are isolates. The general Mul head still has Add as an immediate prerequisite and still covers Hours and Metres. The two shift heads account for the increase from five to seven components.

Both balanced graphs derive the three arithmetic aliases and one shared evaluator for expanded-to-standard conversion and mixed-expression evaluation. The latter vertex records both C1 assessment families and participates in the Mul component. Every active inscription in each winner replayed correctly from one decoded image, with identical source sites after relocation.

The observed balanced compulsory graphs are credible on the sampled tasks. The scope compiler reduces the model substantially, but the remaining search prevents this audit from supporting expansion to roughly 102 symbolic topics on the requested runtime. Balanced N=120 compulsory took 517.061649544 seconds including its checks, and high-exposure compulsory took 752.463544797 seconds. The remaining results are required before drawing conclusions about faithful preparation or scaffolding beyond the stages above. The finite scope grid and bounded probe witnesses also limit claims about unpriced prompts.

For the balanced N=100 compulsory selection, native closure gives a concrete obstruction to reusing the same vertices in faithful mode. The small Batch stage can be reached while avoiding each other selected stage in turn. Its necessary predecessor set is therefore empty, but its load at empty mastery is 199. A faithful result must change the selection or schedules. This diagnostic says nothing about the best faithful objective.

| Regime | Compulsory | Faithful |
| --- | --- | --- |
| Balanced N=100 | OPTIMAL and independently verified | Initial relaxation proved. Full cover constraints still under search. |
| Balanced N=120 | OPTIMAL and independently verified | Initial relaxation proved. Full cover constraints still under search. |
| Shortcut exposure N=100 | OPTIMAL and independently verified | Initial relaxation proved. Full cover constraints still under search. |
| Scaffolding N=100 | Search has not returned a proof | Pending |

The complete verification script passed on the final source in 60.95 seconds while the large CP-SAT jobs were active. It checks unique CP-SAT and brute-force optima in both modes and includes the case in which cost deletion would otherwise break an indirect proper-to-full obligation. No bytecode artifacts were produced.

## Full run

The output below preserves the measured runs verbatim. The compiler continued to change after the first balanced run. In particular, a terminal instruction's unexecuted successor is now excluded from the loop count. A census of all 2,189 retained traces at the two horizons showed that the final observer induces the same sets of scope extensions, though some Order predicate aliases differ. The timings and dimensions belong to the recorded runs.

## N=100 catalogue

Construction wall 11.736676694 s, 585 canonical raw prompts, 1135 retained traces, 311 potential scope labels.

- `mixed_expression`: single product (3), two products (3), S1 cases (3)
- `multiplicative_comparison`: digit scale (4), wider scale (4), S1 cases (5)
- `standard_to_expanded`: zero ones (9), nonzero ones (8), S1 cases (3)
- `expanded_to_standard`: zero ones (9), nonzero ones (8), S1 cases (3)
- `regroup`: no loose ones (9), loose ones (9), S1 cases (3)
- `compare`: one digit (4), two digits (4), wide (4), S1 cases (8)
- `round10`: one digit (10), two digits (5), wide and carry (5), S1 cases (6)
- `add`: single column (4), two to three columns (4), wide (3), S1 cases (10)
- `missing_addend`: one digit (4), two to three digits (4), wide (3), S1 cases (5)
- `subtract`: one digit (4), two to three digits (4), wide (3), S1 cases (5)
- `times10`: one digit (4), two to three digits (4), wide (3), S1 cases (4)
- `times100`: one digit (4), two to three digits (4), wide (3), S1 cases (4)
- `multiply`: digit facts (5), two to three digits (4), wide (4), x10 (4), x100 (4), S1 cases (9)
- `primes_up_to`: one digit (5), two digits (6), near ceiling (3), S1 cases (3)
- `divisors`: one digit (9), two digits (9), three digits (1), S1 cases (3)
- `gcf`: digit inputs (4), two-digit inputs (4), S1 cases (5)
- `lcm`: digit inputs (4), two-digit inputs (4), S1 cases (5)
- `exact_divide`: digit divisor (4), wide total (4), S1 cases (5)
- `divide_remainder`: one digit (4), two digits (4), wide (4), S1 cases (5)
- `fraction_add`: proper sum (4), at least one (3), S1 cases (3)
- `fraction_times_whole`: digit factors (5), two-digit field (3), S1 cases (4)
- `mixed_to_improper`: digit fields (4), two-digit field (3), S1 cases (2)
- `improper_to_mixed`: two digits (5), three digits (3), S1 cases (3)
- `reduce_fraction`: already reduced (4), reducible (4), S1 cases (4)
- `fraction_to_decimal`: tenths (10), hundredths (9), S1 cases (2)
- `decimal_to_fraction`: tenths (10), hundredths (9), S1 cases (2)
- `m_to_cm`: one digit (5), two digits (3), wide (4), S1 cases (4)
- `hr_to_min`: one digit (5), two digits (5), wide (5), S1 cases (4)
- `angle_add`: acute and right (4), obtuse and straight (4), reflex and full (4), S1 cases (4)
- `prime100`: one digit (10), two digits (90), three digits (1)

- `Prime` rivals: `C3a/RR`, `C3b/inverse`
- `Mul` rivals: `C3b/prepared`, `C3b/interned`, `C3b/prepared+x10`, `C3b/prepared+x100`, `C3b/prepared+x10+x100`
- `Batch` rivals: `C3e/Filter`, `C3e/Sieve`
- `DivRem and improper` rivals: `C3d/single`, `C3d/prefix`, `C3e/arithmetic with C3d/prefix`
- `compare` rivals: `Sub-backed 1`, `Sub-backed 2`, `C3c/scan 1`
- `round10` rivals: `Add-backed 1`, `C3c/scan 1`
- `hr_to_min` rivals: `Mul-backed 60*n`, `Mul-backed n*60`, `C3c/scan 1`
- `m_to_cm` rivals: `Mul-backed 100*n`, `Mul-backed n*100`, `C3c/scan 1`

**Balanced parameters** `H=190, eta=1/10, rho=0, c=100, gamma=1, kappa=2, lambda=1500, beta=1, ell=32768, L=None`. Exposure 1 on each fixed-operand question, 1 elsewhere.

### Balanced · compulsory

- CP-SAT status **OPTIMAL**. Constructor wall 135.627576337 s, compile 33.769815306 s, solve 100.958739166 s, 122,861 variables, 484,398 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 1.239635146 s. Mode total 136.867211483 s.
- `b(B) = 67616`, `(C, D, K, V_p) = (1699, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `5e3df4d978672cebda6b4390df61ed322e19c93ecbea8a12ce0efed2560d23ec`.
- Exact `J = 51978733/270`, deployment `3066559/270`. `|V| = 29`, `|E| = 27`, 79 strict pairs, depth 6 vertices, 5 weak components.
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
V197 head=9f275558d0b12914 {'divide_remainder': 4} M4a-auto=(('loop-trips', 1), ('probe-cells', 4)) N=88 R=135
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
V18 -> V197
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V197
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
V197 -> V192

Weak components = [(0, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 197, 202, 250, 277, 283, 289, 294, 297, 305), (232,), (282,), (291,), (292,)]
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

## N=120 catalogue

Construction wall 25.033563697 s, 605 canonical raw prompts, 1054 retained traces, 311 potential scope labels.

### Balanced · compulsory

- CP-SAT status **OPTIMAL**. Constructor wall 513.846700484 s, compile 61.494889871 s, solve 450.204935206 s, 123,146 variables, 486,022 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 3.214949060 s. Mode total 517.061649544 s.
- `b(B) = 68896`, `(C, D, K, V_p) = (1739, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `5563211fe96184a0e9f7e69ea40bbc7bfcd9ac03078baf1679debfa4ab4786d8`.
- Exact `J = 124190803/630`, deployment `7278427/630`. `|V| = 30`, `|E| = 28`, 82 strict pairs, depth 6 vertices, 5 weak components.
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
V198 head=9f275558d0b12914 {'divide_remainder': 5} M4a-auto=(('loop-trips', 2), ('probe-cells', 8)) N=88 R=163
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
V18 -> V198
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V13
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V198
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
V198 -> V192

Weak components = [(0, 13, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 198, 202, 250, 277, 283, 289, 294, 297, 305), (232,), (282,), (291,), (292,)]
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

## N=100 catalogue

Construction wall 35.957551598 s, 585 canonical raw prompts, 1135 retained traces, 311 potential scope labels.

Certified lower bound on the balanced price of every candidate: 51978733/270.
### Shortcut exposure · compulsory

- CP-SAT status **OPTIMAL**. Constructor wall 747.696907649 s, compile 73.836998388 s, solve 669.650972780 s, 120,602 variables, 471,622 constraints.
- Independent `verify()`, binary decode equality, relocation and winning-image replay **PASS** in 4.766637148 s. Mode total 752.463544797 s.
- `b(B) = 70880`, `(C, D, K, V_p) = (1801, 13, 750, 22)`, max entry footprint 17280 bits, image SHA-256 `09335f398c37770e777fe527e22c471d523c6ea4be5237487a523884d49ce06d`.
- Exact `J = 86475557/360`, deployment `3538489/72`. `|V| = 31`, `|E| = 27`, 79 strict pairs, depth 6 vertices, 7 weak components.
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
V197 head=9f275558d0b12914 {'divide_remainder': 4} M4a-auto=(('loop-trips', 1), ('probe-cells', 4)) N=88 R=135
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
V18 -> V197
V18 -> V289
V18 -> V294
V21 -> V18
V27 -> V129
V27 -> V138
V27 -> V186
V27 -> V197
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
V197 -> V192

Weak components = [(0, 18, 21, 27, 30, 33, 80, 95, 104, 113, 119, 129, 135, 138, 186, 192, 197, 202, 250, 277, 283, 289, 294, 297, 305), (64,), (72,), (232,), (282,), (291,), (292,)]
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
