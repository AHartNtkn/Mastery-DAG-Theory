# G3. Apex vs. Math Academy Grade 4

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Completed finite symbolic benchmark.**

## Comparison basis

The public Math Academy outline lists 140 topic slots. The repository's executable S1 partition assigns 101 slots to symbolic tasks, 25 to visual tasks and 14 to verbal tasks. Apex receives bare C1 inscriptions and offline answer evidence. A pass establishes answer correctness on the finite split and checked CALL contracts on executed bindings. [E3 syllabus inventory](../../E3-grade4-math-academy-syllabus.md) · [S1 topic partition](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py) · [Math Academy course outline](https://mathacademy.com/courses/4th-grade-math)

The repository and public course outline provide topic titles. Math Academy's public explanation supplies an illustrative fraction graph, where model-based fraction work prepares a symbolic addition topic. Exact edge agreement, additional or missing Math Academy edges, reference depth, reference isolates and prerequisite precision/recall require the Grade 4 edge list keyed to course topics. The published progression in topic titles can be compared directly with Apex stage structure. [Math Academy knowledge graph explanation](https://mathacademy.com/how-our-ai-works)

The run uses general G1 synthesis and the G2 catalogue builder. CP-SAT uses two workers, a 45-second search budget and a 1% relative-gap stopping target. The benchmark process sets a hard 6 GiB virtual address-space limit before importing Apex. The acquisition ceiling is 450, with assessment weight 150, overload hinge 50 and overload coefficient 8. The finite benchmark includes the original 31 family labels, all 15 additional non-Euclidean G1 evidence families, and further symbolic probes from the S1 contracts. Topic-specific computation in the runner supplies offline answer witnesses. The runtime receives only public syntax. Fitting and held-out keys are checked for disjointness per dispatch tag. Genuine fixed operands and mathematically tied fields retain those constraints.

Discovery uses the full held-out split. Membership is checked after canonical node numbering, with priority given to the held-out split when two inscriptions differ only by node numbering. For construction and pricing, each successful family contributes up to 12 evenly spaced ranks across its combined fitting and held-out inscriptions, including both extremes. The rank orders prompts by graph size, then digit-label sum, then deterministically breaks ties by inscription. This population includes entry-level tasks for families whose unseen split begins at a higher complexity, such as listing primes up to a bound. Shared prompts count once. The objective prices one execution per sampled prompt. The final linked-image replay checks every held-out and fitting prompt on the successfully synthesized tags, checks explicit dispatcher rejection on the other tags, and independently reconstructs the assessment records used by the certificate.

Discovery and catalogue capture release each route's factor-checker caches when its batch ends. Catalogue records share activation key sequences and store probe and invocation offsets in packed form.

A mastery cover records strict marginal help in preparation under the installed programs and the sampled assessments. The solver uses its compulsory mode, where the chosen order governs acquisition and each lesson must meet the load ceiling. A checked CALL edge records that an executed program invoked another installed body on a binding accepted by its contract. That mechanism can explain a mastery cover when the corresponding stage is selected and supplies measured preparation.

## Topic alignment

The table records the *observable task* used to compare each symbolic section of the syllabus. A check of the final numeric answer gives partial evidence for a title that names a method, interpretation or representation. An omitted method is a coverage gap even when the final answer passes. Neither program CALLs nor syllabus adjacency imply reference prerequisites.

| Published scope | Closest bare probes | What the comparison can establish |
| --- | --- | --- |
| 1.1.1–2, 1.2.1, 1.2.4–5 | mixed_expression, ProductThenDivide, MultiplyByQuotient, multiplicative_comparison, PatternGenerate, PatternRecognize | Arithmetic expression evaluation and recurrence rules. The multiplication comparison supplies quantities and asks for the factor. |
| 2.3.1–2, 2.3.5–9 | DigitAtPlace, DigitValue, standard_to_expanded, expanded_to_standard, WideExpand, WideContract, regroup, BorrowAcrossPlaces | Place-value outputs and a specified regrouping operation. The unconstrained task of exhibiting several equivalent groupings is untested. |
| 2.4.1–3, 2.4.4–6 | compare, DigitAtPlace, round10, Round100, RoundAtPlace | Numeric order and rounding, including carries through 9. A correct order sign alone gives no evidence of a particular positional comparison method. |
| 3.5.1–7, 3.6.1–6 | add, Add3, EstimateAdd, EstimateSumAtPlace, subtract, missing_addend, EstimateDifference | Binary arithmetic across widths, three-addend sums and numerical estimates. An Apex head may span several published width tiers. |
| 4.7.1–7 | multiply, exact_divide, divisors, prime100, prime120, ListMultiples, lcm, IsFactor, IsMultiple, gcf | Product/factor relations, primality, enumeration and common factors or multiples. The finite primality horizons share a prompt tag. |
| 4.8.1–7, 4.9.3–4, 4.9.6 | times10, times100, PowerTenProduct, StripTrailingZeros, TrailingZeroProduct, RepeatedAddition, RepeatedSubtraction, EstimateProduct, multiply | Tests power-of-ten and trailing-zero results, explicit repeated sequences and numeric estimates. Power-of-ten strategies and place-value product methods require method-specific evidence. |
| 5.10.1, 5.10.3–5, 5.10.7–10, 5.11.4–6 | exact_divide, Remainder, RemainderFromQuotient, Dividend, divide_remainder, PowerTenDivision, EstimateQuotient | Tests quotients, remainders and reconstruction. Naming the four quantities, positional decomposition and partial-quotient methods remain untested. |
| 6.12.5, 6.13.1, 6.13.4–6, 6.14.2–4 | FractionAsQuotient, ImproperTest, improper_to_mixed, mixed_to_improper, ScaleFraction, LeastDenominator, reduce_fraction | Written operations and conversions. Division-to-mixed is probed through its written quotient fraction. |
| 6.15.1–3, 6.15.5, 6.16.2–3, 6.16.7 | FractionCompare, BenchmarkFraction, fraction_add, FractionSub, SplitFraction | Ordering, comparison to one or one-half, and same-denominator arithmetic. The common-denominator comparison strategy and ordering two fractions *via* benchmark comparisons have no direct method check. |
| 6.17.1–3, 6.18.3, 6.18.5 | MixedAdd, MixedSubtract, fraction_times_whole, SimplifiedFractionProduct | Arithmetic and simplified outputs. The conversion-to-improper subtraction strategy has no direct method check. |
| 6.19.1, 6.19.3–8 | DecimalHundredths, DecimalCompare, DecimalOrder, fraction_to_decimal, FractionToDecimalFull, MixedToDecimal, decimal_to_fraction, DecimalToFractionFull, DecimalToMixed, DecimalSum | Decimal symbols and place values. The zero-whole legacy probes are narrower than the syllabus conversions. |
| 7.20.1–9 | UnitKind, UnitConversion, m_to_cm, km_to_m, hr_to_min | Symbolic unit identities and conversions. The public tokens encode unit identity only. Real measurement use is outside these probes. |
| 7.22.3, 7.22.5–9 | FractionOfTurn, AngleClassify, AngleType, TriangleByAngle, angle_add, MissingAngle | Numeric degrees, classifications and missing measures. AngleClassify covers angles strictly between 0° and 180°. A triangle described by three measures covers one symbolic part of figure classification. |

Rectangle area, perimeter and side recovery, classification by side lengths or symbolic quadrilateral attributes, prime-list enumeration and GCF/LCM applications occur in the benchmark where the repository supplies clear numerical tasks. They do not increase a Math Academy topic count solely by being present. Displayed geometry, line plots, protractors, written number names and verbal modeling stay outside the bare symbolic run.

The two coverage denominators count different things. The 35 unsuccessful families are entries in Apex's 93-family symbolic benchmark. The 39 visual and verbal slots are entries in Math Academy's 140-topic outline under the S1 partition. Several published width or method tiers map to one output check, and some benchmark families extend beyond a single published topic. The 58 passes therefore give a family-level benchmark result.

## G1 coverage census

**58 of 93 benchmark families passed**, spanning 54 of 89 public tags. The requested run attempted 5,091 unique held-out prompts before filtering by synthesis status. Joint discovery and held-out metering took 322.440 seconds and retained 818 checked routes. Zero routes means no synthesized candidate survived all checks for that tag. It does not establish that the grammar cannot express a solution.

Whole-number arithmetic, factors, many basic fraction relations and angle addition passed. Symbolic coverage breaks along consequential curricular paths. Expanded notation and regrouping failed on the disjoint split. The two- and three-digit digit-selection probe passed, while the wider positional-digit probe failed. Patterns and mixed-number subtraction failed. Zero-whole decimal conversions passed, while general decimal comparison, addition, and conversions involving nonzero whole parts failed. Three fixed measurement conversions passed, while general conversion and unit identification failed. Numeric angle addition and missing angles passed. Full classification including boundary cases and reflex angles failed. These gaps rule out a competitive Grade 4 course even if the resulting graph is useful as a finite execution and reuse model.

Synthesis can lower the same caller expression against multiple implementations of the same callee. The expansion library uses one representative when arity, output ports, dependency interfaces, and fitting cost in bits, ticks and paper all coincide. This limits duplicate caller generation while retaining the actual linked identities of independently checked routes. The sharing tests still distinguish byte-identical bodies with different possible reuse. Rectangular area, power-of-ten multiplication and fraction scaling each retained 32 routes. Fraction reduction retained 20 and conversion of improper fractions retained 41.

Family | Fitting | Unseen | G1 routes
--- | ---: | ---: | ---:
Add3 | 343 | 125 | 4
AngleClassify | 119 | 60 | 4
AngleType | 9 | 7 | 0
BenchmarkFraction | 24 | 18 | 13
BorrowAcrossPlaces | 18 | 18 | 0
DecimalCompare | 600 | 110 | 1
DecimalHundredths | 8 | 6 | 1
DecimalOrder | 135 | 38 | 0
DecimalSum | 134 | 38 | 0
DecimalToFractionFull | 56 | 18 | 0
DecimalToMixed | 56 | 18 | 0
DigitAtPlace | 21 | 22 | 0
DigitValue | 405 | 158 | 1
Dividend | 40 | 27 | 27
EstimateAdd | 484 | 121 | 6
EstimateDifference | 22 | 18 | 0
EstimateProduct | 32 | 18 | 0
EstimateQuotient | 30 | 20 | 0
EstimateSumAtPlace | 32 | 18 | 0
FractionAsQuotient | 12 | 9 | 1
FractionCompare | 625 | 144 | 6
FractionOfTurn | 12 | 9 | 0
FractionSub | 384 | 100 | 24
FractionToDecimalFull | 56 | 18 | 0
ImproperTest | 12 | 9 | 13
IsFactor | 384 | 126 | 10
IsMultiple | 384 | 126 | 10
LeastDenominator | 131 | 36 | 15
ListMultiples | 12 | 9 | 0
MissingAngle | 12 | 9 | 28
MixedAdd | 432 | 108 | 10
MixedSubtract | 132 | 37 | 0
MixedToDecimal | 56 | 18 | 0
MultiplyByQuotient | 48 | 27 | 26
PatternGenerate | 96 | 33 | 0
PatternRecognize | 32 | 18 | 0
PowerTenDivision | 12 | 9 | 16
PowerTenProduct | 12 | 9 | 32
ProductThenDivide | 48 | 27 | 26
QuadrilateralType | 12 | 12 | 0
RectArea | 225 | 120 | 32
RectPerimeter | 225 | 120 | 4
RectSideFromArea | 16 | 9 | 29
RectSideFromPerimeter | 16 | 9 | 0
Remainder | 384 | 126 | 43
RemainderFromQuotient | 40 | 27 | 40
RepeatedAddition | 12 | 9 | 0
RepeatedSubtraction | 12 | 9 | 0
Round100 | 284 | 120 | 2
RoundAtPlace | 15 | 12 | 0
ScaleFraction | 84 | 27 | 32
SimplifiedFractionProduct | 84 | 27 | 0
SplitFraction | 30 | 27 | 0
StripTrailingZeros | 12 | 9 | 0
TrailingZeroProduct | 64 | 32 | 10
TriangleByAngle | 9 | 9 | 0
TriangleBySide | 64 | 33 | 0
UnitConversion | 129 | 35 | 0
UnitKind | 11 | 11 | 0
WideContract | 5 | 4 | 0
WideExpand | 5 | 4 | 0
add | 640 | 232 | 2
angle_add | 615 | 102 | 2
compare | 640 | 219 | 2
decimal_to_fraction | 83 | 27 | 1
divide_remainder | 384 | 134 | 8
divisors | 80 | 20 | 18
exact_divide | 240 | 104 | 34
expanded_to_standard | 68 | 72 | 0
fraction_add | 384 | 103 | 17
fraction_times_whole | 531 | 39 | 24
fraction_to_decimal | 76 | 34 | 1
gcf | 256 | 87 | 10
hr_to_min | 80 | 69 | 10
improper_to_mixed | 378 | 68 | 41
km_to_m | 80 | 65 | 11
lcm | 256 | 86 | 15
m_to_cm | 80 | 69 | 11
missing_addend | 755 | 156 | 10
mixed_expression | 128 | 25 | 3
mixed_to_improper | 378 | 84 | 19
multiplicative_comparison | 240 | 105 | 34
multiply | 272 | 170 | 11
prime100 | 81 | 20 | 18
prime120 | 81 | 40 | 18
primes_up_to | 81 | 20 | 18
reduce_fraction | 272 | 115 | 20
regroup | 68 | 60 | 0
round10 | 212 | 130 | 4
standard_to_expanded | 68 | 72 | 0
subtract | 755 | 156 | 10
times10 | 16 | 13 | 11
times100 | 16 | 18 | 11

## Certified run

| Measure | Result |
| --- | ---: |
| Discovery wall | 322.440 s |
| Discovery peak RSS | 371.8 MiB |
| Catalogue wall | 128.169 s |
| Sampled assessments | 691 |
| Retained assessment traces | 9888 |
| Candidate stages | 5400 |
| Peak RSS through catalogue construction | 1772.0 MiB |
| Constructor wall | 58.217 s |
| Constructor compilation | 12.842 s |
| Constructor search | 45.167 s |
| Certification and replay | 127.051 s |
| Total wall | 639.580 s |
| Process peak RSS | 2250.0 MiB |
| Linked image | 149120 bits |
| Solver status | **FEASIBLE** |
| Objective J | `21876002/5` |
| Proved lower bound | `42849961/10` |
| Relative gap (J − lower bound) / J | 2.061718% |

Independent `solver.verify()` certified the selected schedules, stage order, marginal preparation and exact objective. The runner checked relocation, decoded one linked image and reproduced the selected assessment traces using that image. The decoded image passed full checked replay on 4,302 held-out and 13,587 fitting prompts across the 54 supported tags. The dispatcher reached its explicit failure instruction on the other 789 held-out and 1,973 fitting prompts. The objective and lower bound apply to the sampled catalogue.

## Generated mastery DAG

63 stages (15 proper), 58 covers, 122 strict pairs, depth 7 stages, 11 weak components, 9 isolates.

Stage | Tier | Scope | Checked topic labels | Active assessments | Load
--- | ---: | --- | --- | ---: | ---:
S0 | 3 | full | Mixed expression | 12 | 185
S133 | 3 | full | Multiplicative comparison, Power Ten Division, Rect Side From Area | 36 | 156
S406 | 1 | full | Compare | 12 | 191
S419 | 1 | full | Round to tens | 12 | 179
S445 | 1 | full | Angle add, Whole-number addition | 23 | 352
S469 | 2 | full | Missing Angle, Missing addend | 24 | 138
S512 | 1 | full | Whole-number subtraction | 12 | 241
S594 | 2 | full | Multiply by 10, Multiply by 100, Whole-number multiplication | 34 | 877/10
S598 | 1 | proper · ticks ≤ 512 | Multiply by 10, Multiply by 100, Whole-number multiplication | 33 | 386
S797 | 7 | full | Primes up to | 12 | 1563/10
S799 | 5 | proper · ticks ≤ 4096, ticks ≤ 8192, ticks ≤ 16384, ticks ≤ 32768, cells ≤ 128, cells ≤ 256, cells ≤ 512, cells ≤ 1024, loop-trips ≤ 64, loop-trips ≤ 128, loop-trips ≤ 256, loop-trips ≤ 512, loop-trips ≤ 1024, loop-trips ≤ 2048, probe-cells ≤ 128 | Primes up to | 2 | 180
S806 | 6 | proper · loop-trips ≤ 32768 | Primes up to | 11 | 2057/5
S936 | 4 | full | Divisors | 12 | 1333/10
S942 | 3 | proper · cells ≤ 128, loop-trips ≤ 512, probe-cells ≤ 128 | Divisors | 5 | 351
S1029 | 3 | full | Greatest common factor | 12 | 144
S1163 | 4 | full | Least common multiple | 12 | 110
S1172 | 3 | full | Exact divide | 12 | 829/2
S1174 | 1 | proper · ticks ≤ 256 | Exact divide | 3 | 185
S1177 | 2 | proper · ticks ≤ 2048 | Exact divide | 11 | 4013/10
S1378 | 2 | full | Division with remainder | 12 | 1689/10
S1380 | 1 | proper · ticks ≤ 512, loop-trips ≤ 32 | Division with remainder | 7 | 424
S1404 | 2 | full | Fraction add | 12 | 135
S1499 | 3 | full | Fraction times whole | 12 | 113
S1665 | 3 | full | Mixed to improper | 12 | 133
S1820 | 3 | full | Improper to mixed | 12 | 127
S2124 | 6 | full | Reduce fraction | 12 | 3957/10
S2128 | 5 | proper · ticks ≤ 4096 | Reduce fraction | 11 | 2673/10
S2132 | 4 | proper · probe-cells ≤ 16 | Reduce fraction | 2 | 317
S2233 | 1 | full | Fraction to decimal | 12 | 47
S2234 | 1 | full | Decimal to fraction | 12 | 60
S2236 | 1 | full | M to cm | 12 | 109
S2336 | 3 | full | Hr to min | 12 | 93
S2524 | 4 | full | Primality through 100, Primality through 120 | 22 | 249/2
S2531 | 3 | proper · cells ≤ 128 | Primality through 100, Primality through 120 | 9 | 338
S2571 | 2 | full | Remainder | 12 | 1531/5
S2574 | 1 | proper · ticks ≤ 512, loop-trips ≤ 32 | Remainder | 10 | 447
S2929 | 3 | full | Is Factor, Is Multiple | 24 | 139
S3034 | 1 | full | Round to hundreds | 12 | 177
S3048 | 1 | full | Km to m | 12 | 115
S3103 | 2 | full | Add three numbers | 12 | 180
S3119 | 2 | full | Estimate Add | 12 | 145
S3160 | 2 | full | Fraction Sub | 12 | 163
S3274 | 3 | full | Fraction Compare | 12 | 211
S3314 | 3 | full | Mixed Add | 12 | 261
S3362 | 1 | full | Decimal Compare | 12 | 124
S3366 | 1 | full | Digit Value | 12 | 109
S3381 | 2 | full | Angle Classify | 12 | 121
S3385 | 3 | full | Power Ten Product, Rect Area, Trailing Zero Product | 36 | 142
S3702 | 2 | full | Rect Perimeter | 12 | 191
S3941 | 6 | full | Product Then Divide | 12 | 3829/10
S3942 | 3 | proper · ticks ≤ 512 | Product Then Divide | 4 | 259
S3944 | 4 | proper · ticks ≤ 2048, loop-trips ≤ 64, loop-trips ≤ 128 | Product Then Divide | 8 | 764/5
S3945 | 5 | proper · ticks ≤ 4096, probe-cells ≤ 64 | Product Then Divide | 11 | 3259/10
S4132 | 4 | full | Multiply By Quotient | 12 | 3469/10
S4133 | 3 | proper · ticks ≤ 512, loop-trips ≤ 32, probe-cells ≤ 32 | Multiply By Quotient | 4 | 187
S4296 | 3 | full | Dividend | 12 | 124
S4555 | 3 | full | Remainder From Quotient | 12 | 147
S4739 | 3 | full | Scale Fraction | 12 | 135
S4987 | 4 | full | Least Denominator | 12 | 121
S5007 | 2 | full | Improper Test | 12 | 120
S5092 | 3 | full | Benchmark Fraction | 12 | 132
S5160 | 1 | full | Decimal Hundredths | 12 | 163
S5397 | 1 | full | Fraction As Quotient | 12 | 124

### Covers (prerequisite → dependent)

- Compare (S406) → Fraction Compare (S3274)
- Compare (S406) → Angle Classify (S3381)
- Compare (S406) → Improper Test (S5007)
- Compare (S406) → Benchmark Fraction (S5092)
- Round to tens (S419) → Estimate Add (S3119)
- Angle add, Whole-number addition (S445) → Mixed expression (S0)
- Angle add, Whole-number addition (S445) → Fraction add (S1404)
- Angle add, Whole-number addition (S445) → Mixed to improper (S1665)
- Angle add, Whole-number addition (S445) → Add three numbers (S3103)
- Angle add, Whole-number addition (S445) → Estimate Add (S3119)
- Angle add, Whole-number addition (S445) → Mixed Add (S3314)
- Angle add, Whole-number addition (S445) → Rect Perimeter (S3702)
- Angle add, Whole-number addition (S445) → Dividend (S4296)
- Whole-number subtraction (S512) → Missing Angle, Missing addend (S469)
- Whole-number subtraction (S512) → Fraction Sub (S3160)
- Whole-number subtraction (S512) → Remainder From Quotient (S4555)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Mixed expression (S0)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Least common multiple (S1163)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Fraction times whole (S1499)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Mixed to improper (S1665)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Hr to min (S2336)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Fraction Compare (S3274)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Power Ten Product, Rect Area, Trailing Zero Product (S3385)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Product Then Divide (S3942)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Multiply By Quotient (S4133)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Dividend (S4296)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Remainder From Quotient (S4555)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Scale Fraction (S4739)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Least Denominator (S4987)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S594) → Benchmark Fraction (S5092)
- Multiply by 10, Multiply by 100, Whole-number multiplication (S598) → Multiply by 10, Multiply by 100, Whole-number multiplication (S594)
- Primes up to (S799) → Primes up to (S806)
- Primes up to (S806) → Primes up to (S797)
- Divisors (S942) → Divisors (S936)
- Greatest common factor (S1029) → Least common multiple (S1163)
- Greatest common factor (S1029) → Reduce fraction (S2132)
- Greatest common factor (S1029) → Least Denominator (S4987)
- Exact divide (S1174) → Exact divide (S1177)
- Exact divide (S1177) → Exact divide (S1172)
- Division with remainder (S1378) → Multiplicative comparison, Power Ten Division, Rect Side From Area (S133)
- Division with remainder (S1378) → Least common multiple (S1163)
- Division with remainder (S1378) → Improper to mixed (S1820)
- Division with remainder (S1378) → Mixed Add (S3314)
- Division with remainder (S1378) → Least Denominator (S4987)
- Division with remainder (S1380) → Division with remainder (S1378)
- Reduce fraction (S2128) → Reduce fraction (S2124)
- Reduce fraction (S2132) → Reduce fraction (S2128)
- Primality through 100, Primality through 120 (S2524) → Primes up to (S799)
- Primality through 100, Primality through 120 (S2531) → Primality through 100, Primality through 120 (S2524)
- Remainder (S2571) → Divisors (S942)
- Remainder (S2571) → Greatest common factor (S1029)
- Remainder (S2571) → Primality through 100, Primality through 120 (S2531)
- Remainder (S2571) → Is Factor, Is Multiple (S2929)
- Remainder (S2574) → Remainder (S2571)
- Product Then Divide (S3942) → Product Then Divide (S3944)
- Product Then Divide (S3944) → Product Then Divide (S3945)
- Product Then Divide (S3945) → Product Then Divide (S3941)
- Multiply By Quotient (S4133) → Multiply By Quotient (S4132)

### Nonsingleton components

- Mixed expression (S0) · Multiplicative comparison, Power Ten Division, Rect Side From Area (S133) · Compare (S406) · Round to tens (S419) · Angle add, Whole-number addition (S445) · Missing Angle, Missing addend (S469) · Whole-number subtraction (S512) · Multiply by 10, Multiply by 100, Whole-number multiplication (S594) · Multiply by 10, Multiply by 100, Whole-number multiplication (S598) · Primes up to (S797) · Primes up to (S799) · Primes up to (S806) · Divisors (S936) · Divisors (S942) · Greatest common factor (S1029) · Least common multiple (S1163) · Division with remainder (S1378) · Division with remainder (S1380) · Fraction add (S1404) · Fraction times whole (S1499) · Mixed to improper (S1665) · Improper to mixed (S1820) · Reduce fraction (S2124) · Reduce fraction (S2128) · Reduce fraction (S2132) · Hr to min (S2336) · Primality through 100, Primality through 120 (S2524) · Primality through 100, Primality through 120 (S2531) · Remainder (S2571) · Remainder (S2574) · Is Factor, Is Multiple (S2929) · Add three numbers (S3103) · Estimate Add (S3119) · Fraction Sub (S3160) · Fraction Compare (S3274) · Mixed Add (S3314) · Angle Classify (S3381) · Power Ten Product, Rect Area, Trailing Zero Product (S3385) · Rect Perimeter (S3702) · Product Then Divide (S3941) · Product Then Divide (S3942) · Product Then Divide (S3944) · Product Then Divide (S3945) · Multiply By Quotient (S4132) · Multiply By Quotient (S4133) · Dividend (S4296) · Remainder From Quotient (S4555) · Scale Fraction (S4739) · Least Denominator (S4987) · Improper Test (S5007) · Benchmark Fraction (S5092)
- Exact divide (S1172) · Exact divide (S1174) · Exact divide (S1177)

### Isolates

- Fraction to decimal (S2233)
- Decimal to fraction (S2234)
- M to cm (S2236)
- Round to hundreds (S3034)
- Km to m (S3048)
- Decimal Compare (S3362)
- Digit Value (S3366)
- Decimal Hundredths (S5160)
- Fraction As Quotient (S5397)

## Verified CALL graph

Edges point from callee to caller. Counts aggregate all fitting and held-out replays. Bracketed IDs distinguish module variants.

Callee | Caller | Invocations
--- | --- | ---:
Angle add, Whole-number addition [f9820595] | Add three numbers [f70f8822] | 936
Angle add, Whole-number addition [f9820595] | Dividend [ea12e044] | 67
Angle add, Whole-number addition [f9820595] | Estimate Add [56790db1] | 605
Angle add, Whole-number addition [f9820595] | Fraction add [0813579e] | 487
Angle add, Whole-number addition [f9820595] | Mixed Add [9ba4acf3] | 1620
Angle add, Whole-number addition [f9820595] | Mixed expression [401bf167] | 537
Angle add, Whole-number addition [f9820595] | Mixed to improper [fc8a0dfb] | 462
Angle add, Whole-number addition [f9820595] | Rect Perimeter [8b1a0a76] | 1035
Compare [ff632afc] | Angle Classify [240bea62] | 269
Compare [ff632afc] | Benchmark Fraction [1483f84c] | 42
Compare [ff632afc] | Fraction Compare [b844ba51] | 769
Compare [ff632afc] | Improper Test [b4cce269] | 21
Division with remainder [d68fb954] | Improper to mixed [dc0ac7b8] | 446
Division with remainder [d68fb954] | Least Denominator [6c4ff957] | 167
Division with remainder [d68fb954] | Least common multiple [848953cd] | 342
Division with remainder [d68fb954] | Mixed Add [9ba4acf3] | 540
Division with remainder [d68fb954] | Multiplicative comparison [34286f53] | 345
Division with remainder [d68fb954] | Power Ten Division [ce1a3e09] | 21
Division with remainder [d68fb954] | Rect Side From Area [1ba89b7c] | 25
Greatest common factor [5df8564f] | Least Denominator [6c4ff957] | 167
Greatest common factor [5df8564f] | Least common multiple [848953cd] | 342
Greatest common factor [5df8564f] | Reduce fraction [5b2c91dd] | 387
Multiplicative comparison [5bf2ebe1] | Exact divide [d39d6ed3] | 344
Multiplicative comparison [5bf2ebe1] | Multiply By Quotient [d5fc8dba] | 75
Multiplicative comparison [5bf2ebe1] | Product Then Divide [142b850a] | 75
Multiplicative comparison [5bf2ebe1] | Reduce fraction [5b2c91dd] | 774
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Benchmark Fraction [1483f84c] | 42
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Dividend [ea12e044] | 67
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Fraction Compare [b844ba51] | 1538
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Fraction times whole [47286057] | 570
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Hr to min [ee7716b6] | 149
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Least Denominator [6c4ff957] | 167
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Least common multiple [848953cd] | 342
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Mixed expression [401bf167] | 557
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Mixed to improper [fc8a0dfb] | 462
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Multiply By Quotient [d5fc8dba] | 75
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Power Ten Product [bda8a252] | 21
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Product Then Divide [142b850a] | 75
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Rect Area [3b292d9b] | 345
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Remainder From Quotient [d93c6f3d] | 67
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Scale Fraction [88599494] | 222
Multiply by 10, Multiply by 100, Whole-number multiplication [a2bb5845] | Trailing Zero Product [cb88d38b] | 96
Primality through 100, Primality through 120 [054f0f59] | Primes up to [a5781306] | 5151
Remainder [03f7f32a] | Divisors [2ba237b5] | 5050
Remainder [03f7f32a] | Greatest common factor [5df8564f] | 3191
Remainder [03f7f32a] | Is Factor [58533adc] | 510
Remainder [03f7f32a] | Is Multiple [37bce8cf] | 510
Remainder [03f7f32a] | Primality through 100, Primality through 120 [054f0f59] | 118256
Round to tens [18cae338] | Estimate Add [56790db1] | 1210
Whole-number subtraction [208b654d] | Fraction Sub [ea6e41c5] | 484
Whole-number subtraction [208b654d] | Missing Angle [ef6ecb7c] | 21
Whole-number subtraction [208b654d] | Missing addend [6419c19e] | 911
Whole-number subtraction [208b654d] | Remainder From Quotient [d93c6f3d] | 67

### Public dispatcher calls

Callee | Caller | Invocations
--- | --- | ---:
Add three numbers [f70f8822] | Public entry for Add three numbers | 468
Angle Classify [240bea62] | Public entry for Angle Classify | 179
Angle add, Whole-number addition [f9820595] | Public entry for Angle add, Whole-number addition | 872
Benchmark Fraction [1483f84c] | Public entry for Benchmark Fraction | 42
Compare [ff632afc] | Public entry for Compare | 859
Decimal Compare [af3bd9e6] | Public entry for Decimal Compare | 710
Decimal Hundredths [b8492afb] | Public entry for Decimal Hundredths | 14
Decimal to fraction [0f6f7872] | Public entry for Decimal to fraction | 110
Digit Value [770976ff] | Public entry for Digit Value | 563
Dividend [ea12e044] | Public entry for Dividend | 67
Division with remainder [d68fb954] | Public entry for Division with remainder | 518
Divisors [2ba237b5] | Public entry for Divisors | 100
Estimate Add [56790db1] | Public entry for Estimate Add | 605
Exact divide [d39d6ed3] | Public entry for Exact divide | 344
Fraction As Quotient [21451502] | Public entry for Fraction As Quotient | 21
Fraction Compare [b844ba51] | Public entry for Fraction Compare | 769
Fraction Sub [ea6e41c5] | Public entry for Fraction Sub | 484
Fraction add [0813579e] | Public entry for Fraction add | 487
Fraction times whole [47286057] | Public entry for Fraction times whole | 570
Fraction to decimal [6fd16748] | Public entry for Fraction to decimal | 110
Greatest common factor [5df8564f] | Public entry for Greatest common factor | 343
Hr to min [ee7716b6] | Public entry for Hr to min | 149
Improper Test [b4cce269] | Public entry for Improper Test | 21
Improper to mixed [dc0ac7b8] | Public entry for Improper to mixed | 446
Is Factor [58533adc] | Public entry for Is Factor | 510
Is Multiple [37bce8cf] | Public entry for Is Multiple | 510
Km to m [df9c4bf3] | Public entry for Km to m | 145
Least Denominator [6c4ff957] | Public entry for Least Denominator | 167
Least common multiple [848953cd] | Public entry for Least common multiple | 342
M to cm [fbe4fb87] | Public entry for M to cm | 149
Missing Angle [ef6ecb7c] | Public entry for Missing Angle | 21
Missing addend [6419c19e] | Public entry for Missing addend | 911
Mixed Add [9ba4acf3] | Public entry for Mixed Add | 540
Mixed expression [401bf167] | Public entry for Mixed expression | 537
Mixed to improper [fc8a0dfb] | Public entry for Mixed to improper | 462
Multiplicative comparison [34286f53] | Public entry for Multiplicative comparison | 345
Multiply By Quotient [d5fc8dba] | Public entry for Multiply By Quotient | 75
Multiply by 10, Multiply by 100, Whole-number multiplication [30dacc55] | Public entry for Multiply by 10, Multiply by 100, Whole-number multiplication | 442
Power Ten Division [ce1a3e09] | Public entry for Power Ten Division | 21
Power Ten Product [bda8a252] | Public entry for Power Ten Product | 21
Primality through 100, Primality through 120 [054f0f59] | Public entry for Primality through 100, Primality through 120 | 121
Primes up to [a5781306] | Public entry for Primes up to | 101
Product Then Divide [142b850a] | Public entry for Product Then Divide | 75
Rect Area [3b292d9b] | Public entry for Rect Area | 345
Rect Perimeter [8b1a0a76] | Public entry for Rect Perimeter | 345
Rect Side From Area [1ba89b7c] | Public entry for Rect Side From Area | 25
Reduce fraction [5b2c91dd] | Public entry for Reduce fraction | 387
Remainder From Quotient [d93c6f3d] | Public entry for Remainder From Quotient | 67
Remainder [03f7f32a] | Public entry for Remainder | 510
Round to hundreds [9bf23cd5] | Public entry for Round to hundreds | 404
Round to tens [18cae338] | Public entry for Round to tens | 342
Scale Fraction [88599494] | Public entry for Scale Fraction | 111
Trailing Zero Product [cb88d38b] | Public entry for Trailing Zero Product | 96
Whole-number subtraction [208b654d] | Public entry for Whole-number subtraction | 911

## Comparison with Math Academy

Apex captures recognizable arithmetic dependencies. The table compares the observed covers and calls with the concepts named in the public Grade 4 outline. The full Math Academy edge list would be needed to score exact agreement. [Grade 4 topic outline](https://mathacademy.com/courses/4th-grade-math)

| Proposed progression | What this Apex graph actually contains | What the public outline establishes |
| --- | --- | --- |
| Addition → multiplication → fraction comparison | Multiplication directly prepares fraction comparison, joining whole-number comparison as a prerequisite. Addition and multiplication have no directed path between their heads. | Repeated addition is a published multiplication strategy. Fraction comparison has named benchmark and common-denominator strategies. Apex's product-and-compare route checks the ordering result. |
| Subtraction → division with remainder → greatest common factor → least common multiple and fraction reduction | The chain starts at the separate **Remainder** head, which prepares greatest common factor. Greatest common factor directly prepares least common multiple, least denominator and the first proper fraction-reduction stage. The full fraction-reduction stage is two covers downstream. Whole-number subtraction has no path to either division with remainder or the Remainder head. | The outline includes partial quotients, common factors, common multiples and lowest terms. Apex exposes the remainder computation and a GCF-based route, while the outline leaves its exact graph and computational routes open. |
| Division with remainder → divisors and primality → prime enumeration | **Remainder** directly prepares divisors and primality. Primality then prepares listing primes up to a bound. Divisors and primality are siblings, and divisors has no path to the prime list. | The outline places finding factors and distinguishing primes within multiplicative number relationships. Prime-list enumeration is an extra benchmark family. |
| Round to tens → estimate a sum | This is a direct cover, and the estimating controller calls the rounding controller and the whole-number addition controller. Round to hundreds is isolated. | Rounding and estimating sums are both published skills. Their relationship here is the concrete round-then-add method. |
| Multiplication and addition → mixed number to improper fraction | Both are direct covers and both are executed CALLs, implementing the multiply-then-add numerator calculation. | The published course includes conversion from mixed numbers to improper fractions, alongside model and number-line work. |
| Division with remainder and addition → mixed-number addition | Both are direct covers and both are executed CALLs. The division-and-remainder operation supplies the carry from the fractional sum. | The course names like-denominator mixed-number addition. The CALL graph specifies Apex's calculation and the public outline gives the task boundaries. |

Several public tasks share a head. Whole-number addition and angle addition share a dispatch tag, as do multiplication and multiplication by 10 or 100. The generated graph also pools structurally equivalent controllers across different tags. It merges rectangle area, power-of-ten products and trailing-zero products into a stage with the same underlying multiplication preparation. Multiplicative comparison, recovering a side from area and division by powers of ten share another stage downstream of division with remainder. Missing angles and missing addends share a head downstream of subtraction. These merges are defensible for symbolic outputs. A course still needs distinct work on geometric interpretation, place-value strategy, and when to recognize each application.

Progressive scopes appear where preparation is measurable. Multiplication, division with remainder, remainder, divisors, primality and multiplication by a quotient each receive one proper scope. Exact division, fraction reduction and prime enumeration each receive two. Prime enumeration builds from two assessments to eleven and then the full twelve. Product then divide has stages covering four, eight, eleven and twelve assessments. Apex uses measured predicates such as ticks, paper cells and loop trips. Math Academy names thresholds in operand widths and stages in methods and representations.

Exact division forms its own three-stage component. Its controller calls a multiplicative-comparison variant that differs from the public multiplicative-comparison controller. The runtime reuse therefore earns no prerequisite from the public comparison stage. The isolates show further curricular gaps within the passes. Fraction-to-decimal, decimal-to-fraction, decimal comparison and decimal hundredths each stand alone. Digit value and rounding to hundreds are also isolated. Apex has separate symbolic controllers for these operations, while the course explicitly organizes decimals around place-value reasoning and conversion between representations. The selected graph supplies no preparation through those relationships. General decimal arithmetic, wider positional notation, patterns, general unit conversion and mixed-number subtraction remain among the 35 unsuccessful symbolic benchmark families. The 25 visual and 14 verbal course slots include area models, number lines, diagrams, protractors, number names and word problems. Apex supplies no progression through those tasks in this benchmark. [Grade 4 topic outline](https://mathacademy.com/courses/4th-grade-math)

**Verdict.** The graph is a reasonable map of executable symbolic arithmetic and reuse on this finite corpus. Its strongest evidence is where independently checked programs actually call reusable arithmetic and where simpler scopes prepare larger ones. It falls short of a competitive Grade 4 curriculum. Its symbolic coverage is incomplete, several important conceptual sequences are disconnected, and the graph omits visual modeling, verbal modeling and strategy choice, all central to the published course.
