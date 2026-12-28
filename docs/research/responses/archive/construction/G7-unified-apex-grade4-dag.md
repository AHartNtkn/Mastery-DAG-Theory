# G7 · Unified Apex Grade 4 mastery DAG

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

The single end-to-end run at engine commit `30be4ec` verified **74 of 93 symbolic families** and produced a curriculum with **133 stages**, **147 immediate prerequisites** and a peak modeled lesson load of **236.95078125** at a ceiling of **250**. The joint optimization gap was **10.165477%**. With the selected methods fixed, the conditional gap was **0.050521%**. The full run took **1059.441 s** and peaked at **2270.2 MiB RSS**.

## G3 and G7 side by side

| Measure | Before · G3 | After · G7 Unified Engine at `30be4ec` |
| --- | --- | --- |
| Symbolic task families passed | 58/93 | 74/93 |
| Supported exercise types | 54/89 | 70/89 |
| Distinct held-out exercises | 5,091 | 4,976 |
| Verified methods across exercise types | 818 | 1,049 |
| Sampled assessments | 691 | 883 |
| Recorded sample solutions | 9,888 | 12,192 |
| Candidate stages | 5,400 | 6,514 |
| Stages | 63 | 133 |
| Introductory stages | 15 | 66 |
| Immediate prerequisites | 58 | 147 |
| All prerequisites, including inherited ones | 122 | 464 |
| Longest path in stages | 7 | 7 |
| Connected groups, including isolated stages | 11 | 18 |
| Stages in the largest group | 51 of 63 | 99 of 133 |
| Isolated stages | 9 | 7 |
| Linked program size | 149,120 bits | 179,776 bits |
| Execution cost on priced sample | 3,977,305 ticks for 691 exercises | 154708795/1564 expected ticks across 70 equal-exposure exercise types |
| Peak lesson load / ceiling | 447 / 450, per-step load with prior practice credit | 236.95078125 / 250, repetition-discounted load with prior practice credit |
| Optimization status | Feasible | Feasible |
| Final score | `21876002/5` | `1053572039361/2001920` |
| Joint lower bound | `42849961/10` | `118308926939/250240` |
| Joint optimization gap | 2.061718% | 10.165477% |
| Lower bound with methods fixed | Unreported | `1053039766369/2001920` |
| Conditional gap with methods fixed | Unreported | 0.050521% |
| Fitting / held-out exercises passed in final replay | 13,587 / 4,302 | 14,309 / 4,589 |
| Fitting / held-out exercises explicitly declined | 1,973 / 789 | 890 / 387 |
| Verified intermediate calls between skill implementations | 151,056 across 53 pairs | 30,349 across 73 pairs |
| Method discovery wall / peak RSS to that point | 322.440 s / 371.8 MiB | 631.178 s / 440.9 MiB |
| Assessment catalogue wall / peak RSS to that point | 128.169 s / 1,772.0 MiB | 153.263 s / 2046.6 MiB |
| Curriculum optimization wall | 58.217 s | 214.595 s |
| Certification and replay wall | 127.051 s | 55.260 s |
| Total wall | 639.580 s | 1059.441 s |
| Total peak RSS | 2,250.0 MiB | 2270.2 MiB |

[G3 benchmark](G3-apex-grade4-vs-math-academy.md) · [G4 execution-cost reproduction](G4-reuse-duplication-and-identity.md)

At a load ceiling of 220, the solver returned **UNKNOWN** in 82.670 s (36.030 s compiling and 46.480 s searching). At a load ceiling of 250, the solver returned **FEASIBLE** in 131.925 s (33.742 s compiling and 98.179 s searching). Full primality (S2678) had the highest lesson load.

The runner independently checked the selected stages, prerequisites and score, decoded the linked program, checked that calls reached their intended destinations and reproduced the selected assessment solutions. It then checked the final answer and intermediate calls for every supported fitting and held-out exercise. The linked program explicitly declined every exercise of an unsupported type. This accounts for **20,175 distinct exercises** across fitting and held-out sets.

## What improved and what fell short

The 16 newly passing families include two-digit expanded notation in both directions, trading one ten for ten ones, both pattern tasks, estimating products and quotients, and four conversions involving decimals with whole parts. All 58 G3 passes also passed in G7. The changes to the fitting and held-out sets matter especially for the three two-digit place-value tasks and for estimating products.

The 19 families without a method that passed the entire split include place-value operations on wider numbers, rounding at a specified place, estimating differences and sums at a specified place, mixed-number subtraction, fraction decomposition, multiplying and simplifying a fraction, decimal comparison with whole parts, decimal addition, general unit identification and conversion, and several geometry tasks. The latter include fractions of a turn and classifying angles, triangles and quadrilaterals. The transfer tests include unseen unit names, an unseen conversion pair with the ratios absent from the prompt, answer labels for boundary angles that were absent during fitting, and unseen counts of right angles in quadrilaterals. [G6 audit](G6-domain-agnostic-synthesis-coverage.md)

The reference course has 140 published topic slots, with 101 symbolic, 25 visual and 14 verbal in the syllabus inventory's partition. G7's denominator is 93 symbolic benchmark families. Passing one family can establish the answer skill while leaving the course's method or representation unassessed. The course names progressions by operand width, regrouping, partial quotients and representations such as area models and number lines. It also teaches protractor use and contextual problem solving. The public outline supports a comparison at this level. Exact prerequisite agreement would require the course's full prerequisite list. [G3 comparison](G3-apex-grade4-vs-math-academy.md) · [Grade 4 syllabus inventory](../../E3-grade4-math-academy-syllabus.md)

### Connectivity and progression

The largest connected group grew from 51 of 63 stages (81.0%) to 99 of 133 (74.4%). G7 has fewer isolates, down from nine to seven, and more connected groups, up from 11 to 18. Eight of G7's groups connect only two stages of the same skill. The seven-stage primality and prime-listing group and the four-stage divisors group are separate from the main arithmetic group. In G3, the remainder skill linked primality and divisors to the main group. The two-digit expanded-notation directions are isolated, along with narrow fraction and decimal conversions, comparison of decimals below one, and digit value in a two- or three-digit number.

G7 selects 66 introductory stages, up from 15, with one measured-work threshold each. Forty-four cover only one or two sampled exercises, including 29 that cover just one. Division with remainder goes from four to seven to twelve exercises. Prime listing goes from one to two to four to twelve, compared with two to eleven to twelve in G3. Mixed-number addition goes from six exercises capped at 512 machine steps to the full twelve. The thresholds describe the modeled workload. A teacher would still need to identify which operand sizes, representations and strategies distinguish the exercises in each stage.

| Teaching path | Before · G3 | After · G7 Unified Engine at `30be4ec` |
| --- | --- | --- |
| Division, common factors and fraction reduction | The separate remainder skill prepares greatest common factor, which prepares fraction reduction. | Division with remainder (S1658 → S1659 → S1657) prepares greatest common factor (S1304 → S1303), then fraction reduction (S2449 → S2448). This is one of the longest paths, at seven stages. |
| Multiplicative comparison and exact division | Separate prerequisite groups, even though exact division executed a version of multiplicative comparison. | Introductory comparison (S22) directly prepares introductory exact division (S1491). The full exact-division stage (S1490) also requires full multiplicative comparison (S21). |
| Rounding and estimation | Round to tens prepares estimating a sum. Rounding to hundreds is isolated. | Rounding to tens prepares estimating a sum, product and quotient (S719 → S3422, S4954, S5005). Rounding to hundreds prepares introductory product estimation and full quotient estimation (S3352 → S4957, S5005). |
| Mixed-number addition | Whole-number addition and division with remainder prepare a single mixed-number addition stage. | The same skills (S741, S1657) prepare introductory mixed-number addition (S3620), which prepares the full stage (S3619). |
| Primality and prime listing | Remainder prepares primality, which prepares prime listing. | Two stages of primality prepare stages of prime listing in their own group (S2680 → S1056 and S2678 → S1057). |

Whole-number addition, missing addends and multiplication prepare continuing a pattern (S741, S755 and S932 → S4876), a progression unavailable in G3. G7 still has no teaching path from addition to multiplication or from subtraction to division with remainder. Several place-value and decimal relationships remain disconnected. These gaps matter for a course designed around how representations and earlier strategies support later work.

### Optimization, cost and curriculum verdict

The final score is within **0.050521%** of the proved lower bound for the chosen methods. G3 reported no bound for that problem. The joint gap of **10.165477%** exceeds both G3's **2.061718%** and the **1%** target. The run established feasibility at a load ceiling of **250**. The search at **220** ended without a design, so feasibility at that ceiling remains open for this run. The G3 and G7 loads use different rules, and their scores also use different exposure weights.

G7 took **419.861 s longer** than G3 and used **20.2 MiB more peak RSS**. The G7 time includes both ceiling searches and the follow-up search with its chosen methods held fixed.

**Curriculum verdict.** G7 is a more capable symbolic curriculum prototype. It covers more tasks, connects exact division to multiplicative comparison, and builds useful chains through common factors, fraction reduction and estimation. The large number of tiny introductory scopes and the gaps across arithmetic, representations and applications keep it below the Grade 4 course quality bar.

## Benchmark and checks

G7 used the frozen Apex engine at `30be4ec` with the existing working-copy [benchmark runner](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_full.py), SHA-256 `1bf4d839950cf74113db35dc4aa6af15c2755d4eb4d7654284c8fcf2dd6c398b`. The runner supplied exercises and answer checks. Apex selected methods, introductory scopes and prerequisites from their checked execution. It used no supplied worked methods or prerequisite list. Exercises were checked for overlap between fitting and held-out sets even when the same prompt had different internal numbering. A passing method had to answer every exercise in both sets for its task type.

G7 restricts the two-digit expanded notation and trading-one-ten checks to their intended exercise types. Multiplication, rounding to hundreds and estimating a sum in tens can be checked as intermediate work even when the intermediate operands fall outside the listed exercises. The product-estimation exercises include cases in which neither operand rounds to zero at the hundreds place. Fraction-of-a-turn exercises cover a wider set of denominators and require whole-degree answers. These changes alter what passing the benchmark establishes. The before-and-after results describe the two tested setups and cannot isolate the engine's contribution. [G3 benchmark](G3-apex-grade4-vs-math-academy.md) · [G6 audit](G6-domain-agnostic-synthesis-coverage.md)

Each supported exercise type contributes one unit of exposure, split evenly among its sampled exercises. Families that share an exercise type, such as multiplication and multiplication by 10 or 100, share that unit. G3 priced one full run per sampled exercise. G7 charges two score units per stored bit, 150 per stage, and one per prerequisite relationship including inherited relationships. It charges the lesson load plus eight score units per load unit above 50. The load rule discounts repetitions of the same operation, with a constant rate between successive powers of two. It also gives credit for familiar work and for subtasks covered by a mastered skill. Execution ticks still count every step. Neither measure is calibrated to classroom time.

The joint search considers solution methods and teaching stages together. It uses two workers, a 45-second search budget and a 1% gap target. The follow-up search keeps the selected methods fixed and considers alternative stages and prerequisites. Both percentage gaps divide the difference between the final score and the corresponding proved lower bound by the final score. The fixed-method gap applies only to that follow-up problem. The reported solver search time includes the follow-up search, and the total wall time includes both searches, setup, certification and replay.

The run used Python 3.10.12, OR-Tools 9.8.3296 and NumPy 1.26.2. The runner sets a 6 GiB virtual address-space limit. The following invocation ran with assertions enabled and exited successfully.

```sh
PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src:scripts PYTHONHASHSEED=0 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 -Bu scripts/run_apex_grade4_full.py
```

## Unified generated Grade 4 mastery DAG

The graph has 133 stages, including 66 introductory stages. Its 147 immediate prerequisites imply 464 prerequisite relationships in all. The longest path has 7 stages. There are 18 connected groups when the 7 isolated stages are included.

A stage can cover more than one task when the tasks use the same skill. A level counts the stages on the longest prerequisite path to that stage. An introductory stage has one threshold on the work measured in an exercise. The exact load is the maximum modeled work across the stage’s assessed exercises after allowing for preparation from earlier stages.

| Stage | Level | Skill | Scope | Exercises | Exact load |
| --- | ---: | --- | --- | ---: | ---: |
| S22 | 1 | Multiplicative comparison | Introductory · ≤ 64 machine steps | 1 | 47 |
| S451 | 1 | Write a two-digit number in expanded form | Full sampled scope | 12 | 32 |
| S454 | 1 | Write an expanded two-digit number in standard form | Full sampled scope | 12 | 27 |
| S702 | 1 | Compare whole numbers | Introductory · ≤ 64 machine steps | 2 | 52 |
| S720 | 1 | Round to tens | Introductory · ≤ 1 working cell | 1 | 54 |
| S745 | 1 | Add angle measures / Whole-number addition | Introductory · ≤ 1 working cell | 1 | 54 |
| S756 | 1 | Missing addend | Introductory · ≤ 1 working cell | 1 | 55 |
| S940 | 1 | Whole-number multiplication | Introductory · ≤ 2 loop repetitions | 1 | 49 |
| S1209 | 1 | Divisors | Introductory · ≤ 4 working cells | 1 | 57 |
| S1658 | 1 | Division with remainder | Introductory · ≤ 8 working cells | 4 | 125 |
| S2547 | 1 | Fraction to decimal | Full sampled scope | 12 | 50 |
| S2550 | 1 | Decimal to fraction | Full sampled scope | 12 | 63 |
| S2680 | 1 | Primality through 100 / Primality through 120 | Introductory · ≤ 256 machine steps | 3 | 551/4 |
| S3354 | 1 | Round to hundreds | Introductory · ≤ 1 working cell | 1 | 95 |
| S3657 | 1 | Compare decimals below one | Full sampled scope | 12 | 245/2 |
| S3661 | 1 | Find a digit's value in a two- or three-digit number | Full sampled scope | 12 | 120 |
| S5077 | 1 | Separate trailing zeros as a power of ten | Introductory · ≤ 128 machine steps | 2 | 110 |
| S5130 | 1 | Multiply by a power of ten | Introductory · ≤ 2 loop repetitions | 2 | 88 |
| S5193 | 1 | Divide by a power of ten | Introductory · ≤ 1 loop repetition | 2 | 73 |
| S6115 | 1 | Express a fraction in hundredths | Introductory · ≤ 4 loop repetitions | 3 | 156 |
| S6169 | 1 | Convert a mixed number to a decimal | Full sampled scope | 12 | 121 |
| S6173 | 1 | Convert a decimal to a mixed number | Introductory · ≤ 4 loop repetitions | 4 | 154 |
| S6477 | 1 | Write a fraction as division | Introductory · ≤ 4 working cells | 5 | 114 |
| S6510 | 1 | Convert a fraction to a decimal with a whole part | Introductory · ≤ 4 working cells | 4 | 147 |
| S6513 | 1 | Convert a decimal with a whole part to a fraction | Introductory · ≤ 8 loop repetitions | 4 | 170 |
| S18 | 2 | Evaluate expressions with addition and multiplication | Introductory · ≤ 1 distinct lookup position | 1 | 461/4 |
| S23 | 2 | Multiplicative comparison | Introductory · ≤ 4 working cells | 2 | 208/5 |
| S701 | 2 | Compare whole numbers | Full sampled scope | 12 | 131/4 |
| S719 | 2 | Round to tens | Full sampled scope | 12 | 1049/16 |
| S743 | 2 | Add angle measures / Whole-number addition | Introductory · ≤ 128 machine steps | 10 | 145/4 |
| S757 | 2 | Missing addend | Introductory · ≤ 128 machine steps | 4 | 669/20 |
| S945 | 2 | Multiply by 10 / Multiply by 100 / Whole-number multiplication | Introductory · ≤ 4 distinct lookup positions | 5 | 202/5 |
| S1056 | 2 | List primes up to a bound | Introductory · ≤ 8 working cells | 1 | 133/2 |
| S1210 | 2 | Divisors | Introductory · ≤ 512 machine steps | 2 | 9323/80 |
| S1491 | 2 | Exact division | Introductory · ≤ 128 machine steps | 1 | 63 |
| S1659 | 2 | Division with remainder | Introductory · ≤ 512 machine steps | 7 | 1163/8 |
| S1730 | 2 | Add like-denominator fractions | Introductory · ≤ 1 distinct lookup position | 1 | 91 |
| S2682 | 2 | Primality through 100 / Primality through 120 | Introductory · ≤ 2,048 machine steps | 16 | 71797/320 |
| S3352 | 2 | Round to hundreds | Full sampled scope | 12 | 1169/20 |
| S3416 | 2 | Add three numbers | Introductory · ≤ 1 distinct lookup position | 1 | 124 |
| S3423 | 2 | Estimate a sum by rounding to tens | Introductory · ≤ 256 machine steps | 1 | 112 |
| S3442 | 2 | Subtract like-denominator fractions | Introductory · ≤ 1 distinct lookup position | 1 | 129 |
| S5076 | 2 | Separate trailing zeros as a power of ten | Full sampled scope | 12 | 94/5 |
| S5127 | 2 | Multiply by a power of ten | Full sampled scope | 12 | 57/4 |
| S5191 | 2 | Divide by a power of ten | Full sampled scope | 12 | 11 |
| S6114 | 2 | Express a fraction in hundredths | Full sampled scope | 12 | 49/2 |
| S6172 | 2 | Convert a decimal to a mixed number | Full sampled scope | 12 | 105/4 |
| S6475 | 2 | Write a fraction as division | Full sampled scope | 12 | 86/5 |
| S6509 | 2 | Convert a fraction to a decimal with a whole part | Full sampled scope | 12 | 197/10 |
| S6511 | 2 | Convert a decimal with a whole part to a fraction | Full sampled scope | 12 | 117/5 |
| S25 | 3 | Multiplicative comparison | Introductory · ≤ 512 machine steps | 6 | 5051/80 |
| S741 | 3 | Add angle measures / Whole-number addition | Full sampled scope | 23 | 4017/160 |
| S755 | 3 | Missing addend | Full sampled scope | 12 | 1229/40 |
| S932 | 3 | Multiply by 10 / Multiply by 100 / Whole-number multiplication | Full sampled scope | 34 | 9051/128 |
| S1213 | 3 | Divisors | Introductory · ≤ 4,096 machine steps | 8 | 45979/256 |
| S1657 | 3 | Division with remainder | Full sampled scope | 12 | 28931/320 |
| S2678 | 3 | Primality through 100 / Primality through 120 | Full sampled scope | 22 | 303297/1280 |
| S3674 | 3 | Classify angles between 0° and 180° | Full sampled scope | 12 | 235/2 |
| S4957 | 3 | Estimate a product by rounding | Introductory · ≤ 4 loop repetitions | 1 | 114 |
| S5949 | 3 | Recognize an improper fraction | Introductory · ≤ 1 loop repetition | 2 | 105 |
| S15 | 4 | Evaluate expressions with addition and multiplication | Full sampled scope | 12 | 1687/40 |
| S30 | 4 | Multiplicative comparison | Introductory · ≤ 32 loop repetitions | 7 | 3691/80 |
| S143 | 4 | Find a rectangle's side from area | Introductory · ≤ 16 loop repetitions | 2 | 113 |
| S567 | 4 | Trade one ten for ten ones | Full sampled scope | 12 | 79 |
| S839 | 4 | Find a missing angle / Whole-number subtraction | Full sampled scope | 24 | 283/2 |
| S1057 | 4 | List primes up to a bound | Introductory · ≤ 32 working cells | 2 | 331/5 |
| S1208 | 4 | Divisors | Full sampled scope | 12 | 205547/1024 |
| S1304 | 4 | Greatest common factor | Introductory · ≤ 256 machine steps | 1 | 74 |
| S1725 | 4 | Add like-denominator fractions | Full sampled scope | 12 | 81/4 |
| S1878 | 4 | Multiply a fraction by a whole number | Introductory · ≤ 2 loop repetitions | 3 | 91 |
| S2045 | 4 | Convert a mixed number to an improper fraction | Introductory · ≤ 4 loop repetitions | 1 | 100 |
| S2200 | 4 | Convert an improper fraction to a mixed number | Introductory · ≤ 16 loop repetitions | 1 | 84 |
| S2585 | 4 | Convert metres to centimetres | Full sampled scope | 12 | 87 |
| S2650 | 4 | Convert hours to minutes | Introductory · ≤ 8 distinct lookup positions | 1 | 62 |
| S2956 | 4 | Remainder / Find a remainder from a given quotient | Introductory · ≤ 16 loop repetitions | 3 | 98 |
| S3190 | 4 | Test whether a number is a multiple | Introductory · ≤ 256 machine steps | 2 | 118 |
| S3387 | 4 | Convert kilometres to metres | Full sampled scope | 12 | 225/2 |
| S3411 | 4 | Add three numbers | Full sampled scope | 12 | 569/20 |
| S3422 | 4 | Estimate a sum by rounding to tens | Full sampled scope | 12 | 219/10 |
| S3438 | 4 | Subtract like-denominator fractions | Full sampled scope | 12 | 481/20 |
| S3584 | 4 | Compare fractions | Introductory · ≤ 8 distinct lookup positions | 1 | 154 |
| S3620 | 4 | Add mixed numbers | Introductory · ≤ 512 machine steps | 6 | 205 |
| S3687 | 4 | Find rectangle area / Multiply numbers ending in zeros | Introductory · ≤ 4 distinct lookup positions | 6 | 120 |
| S3996 | 4 | Find rectangle perimeter | Introductory · ≤ 8 working cells | 1 | 129 |
| S4876 | 4 | Continue a numerical pattern | Introductory · ≤ 16 working cells | 2 | 125 |
| S4903 | 4 | Identify a numerical pattern's rule | Introductory · ≤ 4 loop repetitions | 2 | 129 |
| S4954 | 4 | Estimate a product by rounding | Full sampled scope | 12 | 819/20 |
| S5005 | 4 | Estimate a quotient by rounding | Full sampled scope | 12 | 701/4 |
| S5059 | 4 | List multiples | Introductory · ≤ 256 machine steps | 2 | 117 |
| S5217 | 4 | Write a repeated addition sequence | Introductory · ≤ 2 loop repetitions | 2 | 122 |
| S5252 | 4 | Write a repeated subtraction sequence | Introductory · ≤ 8 loop repetitions | 2 | 125 |
| S5265 | 4 | Find the dividend from divisor, quotient and remainder | Introductory · ≤ 256 machine steps | 1 | 110 |
| S5706 | 4 | Scale a fraction's numerator and denominator | Introductory · ≤ 256 machine steps | 1 | 121 |
| S5948 | 4 | Recognize an improper fraction | Full sampled scope | 12 | 241/10 |
| S6047 | 4 | Compare a fraction with one or one-half | Introductory · ≤ 256 machine steps | 3 | 118 |
| S21 | 5 | Multiplicative comparison | Full sampled scope | 12 | 13061/128 |
| S136 | 5 | Find a rectangle's side from area | Full sampled scope | 12 | 391/20 |
| S1058 | 5 | List primes up to a bound | Introductory · ≤ 16,384 machine steps | 4 | 31713/320 |
| S1303 | 5 | Greatest common factor | Full sampled scope | 12 | 353/20 |
| S1476 | 5 | Least common multiple | Introductory · ≤ 32 working cells | 1 | 78 |
| S1876 | 5 | Multiply a fraction by a whole number | Full sampled scope | 12 | 149/10 |
| S2042 | 5 | Convert a mixed number to an improper fraction | Full sampled scope | 12 | 73/4 |
| S2196 | 5 | Convert an improper fraction to a mixed number | Full sampled scope | 12 | 181/10 |
| S2648 | 5 | Convert hours to minutes | Full sampled scope | 12 | 13 |
| S2951 | 5 | Remainder / Find a remainder from a given quotient | Full sampled scope | 24 | 41/2 |
| S3189 | 5 | Test whether a number is a multiple | Full sampled scope | 12 | 219/10 |
| S3284 | 5 | Test whether a number is a factor | Introductory · ≤ 256 machine steps | 1 | 97 |
| S3579 | 5 | Compare fractions | Full sampled scope | 12 | 319/10 |
| S3619 | 5 | Add mixed numbers | Full sampled scope | 12 | 37 |
| S3677 | 5 | Find rectangle area / Multiply numbers ending in zeros | Full sampled scope | 24 | 18 |
| S3994 | 5 | Find rectangle perimeter | Full sampled scope | 12 | 579/20 |
| S4875 | 5 | Continue a numerical pattern | Full sampled scope | 12 | 429/16 |
| S5058 | 5 | List multiples | Full sampled scope | 12 | 1937/80 |
| S5214 | 5 | Write a repeated addition sequence | Full sampled scope | 12 | 1241/40 |
| S5248 | 5 | Write a repeated subtraction sequence | Full sampled scope | 12 | 1593/80 |
| S5264 | 5 | Find the dividend from divisor, quotient and remainder | Full sampled scope | 12 | 84/5 |
| S5705 | 5 | Scale a fraction's numerator and denominator | Full sampled scope | 12 | 179/10 |
| S6046 | 5 | Compare a fraction with one or one-half | Full sampled scope | 12 | 88/5 |
| S1055 | 6 | List primes up to a bound | Full sampled scope | 12 | 33771/640 |
| S1475 | 6 | Least common multiple | Full sampled scope | 12 | 321/20 |
| S1490 | 6 | Exact division | Full sampled scope | 12 | 369/20 |
| S2449 | 6 | Reduce a fraction to lowest terms | Introductory · ≤ 512 machine steps | 1 | 92 |
| S3283 | 6 | Test whether a number is a factor | Full sampled scope | 12 | 102/5 |
| S4236 | 6 | Divide a product | Introductory · ≤ 8 loop repetitions | 1 | 102 |
| S4611 | 6 | Multiply by a quotient | Introductory · ≤ 8 loop repetitions | 1 | 103 |
| S4899 | 6 | Identify a numerical pattern's rule | Full sampled scope | 12 | 1939/40 |
| S5926 | 6 | Find the least common denominator | Introductory · ≤ 64 loop repetitions | 3 | 108 |
| S6272 | 6 | Find a rectangle's side from perimeter | Introductory · ≤ 32 loop repetitions | 1 | 157 |
| S2448 | 7 | Reduce a fraction to lowest terms | Full sampled scope | 12 | 199/10 |
| S4231 | 7 | Divide a product | Full sampled scope | 12 | 369/20 |
| S4607 | 7 | Multiply by a quotient | Full sampled scope | 12 | 371/20 |
| S5923 | 7 | Find the least common denominator | Full sampled scope | 12 | 83/5 |
| S6267 | 7 | Find a rectangle's side from perimeter | Full sampled scope | 12 | 693/20 |

### Immediate prerequisites

Each arrow points from a prerequisite to the stages it prepares. Stage names are in the table above.

- S18 → S15
- S21 → S1490, S2449, S4236, S4611, S4899, S6272
- S22 → S23, S1491
- S23 → S25
- S25 → S30
- S30 → S21
- S143 → S136
- S701 → S3579, S3674, S5949, S6047
- S702 → S701, S3584
- S719 → S3422, S4954, S5005
- S720 → S719, S3423
- S741 → S15, S567, S1725, S2045, S3411, S3422, S3620, S3996, S4876, S4903, S5059, S5252, S5265, S6272
- S743 → S741
- S745 → S18, S743, S1730, S3416, S3423
- S755 → S567, S839, S3438, S4876, S4903, S5059, S5217, S5252, S6272
- S756 → S757, S3442
- S757 → S755
- S932 → S15, S1476, S1878, S2045, S2585, S2650, S3387, S3584, S3687, S4236, S4611, S4876, S4954, S5265, S5706, S5926, S6047, S6272
- S940 → S18, S945, S4957
- S945 → S932
- S1056 → S1057
- S1057 → S1058
- S1058 → S1055
- S1209 → S1210
- S1210 → S1213
- S1213 → S1208
- S1303 → S1475, S2449, S5926
- S1304 → S1303, S1476
- S1476 → S1475
- S1491 → S1490
- S1657 → S143, S1304, S2200, S2956, S3190, S3620, S5005
- S1658 → S1659
- S1659 → S1657
- S1730 → S1725
- S1878 → S1876
- S2045 → S2042
- S2200 → S2196
- S2449 → S2448
- S2650 → S2648
- S2678 → S1057
- S2680 → S1056, S2682
- S2682 → S2678
- S2956 → S2951
- S3189 → S3283
- S3190 → S3189, S3284
- S3284 → S3283
- S3352 → S4957, S5005
- S3354 → S3352
- S3416 → S3411
- S3423 → S3422
- S3442 → S3438
- S3584 → S3579
- S3620 → S3619
- S3687 → S3677
- S3996 → S3994
- S4236 → S4231
- S4611 → S4607
- S4876 → S4875
- S4903 → S4899
- S4957 → S4954
- S5059 → S5058
- S5077 → S5076
- S5130 → S5127
- S5193 → S5191
- S5217 → S5214
- S5252 → S5248
- S5265 → S5264
- S5706 → S5705
- S5926 → S5923
- S5949 → S5948
- S6047 → S6046
- S6115 → S6114
- S6173 → S6172
- S6272 → S6267
- S6477 → S6475
- S6510 → S6509
- S6513 → S6511

### Connected groups and isolated stages

- **99 stages** · S15, S18, S21, S22, S23, S25, S30, S136, S143, S567, S701, S702, S719, S720, S741, S743, S745, S755, S756, S757, S839, S932, S940, S945, S1303, S1304, S1475, S1476, S1490, S1491, S1657, S1658, S1659, S1725, S1730, S1876, S1878, S2042, S2045, S2196, S2200, S2448, S2449, S2585, S2648, S2650, S2951, S2956, S3189, S3190, S3283, S3284, S3352, S3354, S3387, S3411, S3416, S3422, S3423, S3438, S3442, S3579, S3584, S3619, S3620, S3674, S3677, S3687, S3994, S3996, S4231, S4236, S4607, S4611, S4875, S4876, S4899, S4903, S4954, S4957, S5005, S5058, S5059, S5214, S5217, S5248, S5252, S5264, S5265, S5705, S5706, S5923, S5926, S5948, S5949, S6046, S6047, S6267, S6272
- **7 stages** · S1055, S1056, S1057, S1058, S2678, S2680, S2682
- **4 stages** · S1208, S1209, S1210, S1213
- **2 stages** · S5076, S5077
- **2 stages** · S5127, S5130
- **2 stages** · S5191, S5193
- **2 stages** · S6114, S6115
- **2 stages** · S6172, S6173
- **2 stages** · S6475, S6477
- **2 stages** · S6509, S6510
- **2 stages** · S6511, S6513
- **Isolated** · S451 Write a two-digit number in expanded form
- **Isolated** · S454 Write an expanded two-digit number in standard form
- **Isolated** · S2547 Fraction to decimal
- **Isolated** · S2550 Decimal to fraction
- **Isolated** · S3657 Compare decimals below one
- **Isolated** · S3661 Find a digit's value in a two- or three-digit number
- **Isolated** · S6169 Convert a mixed number to a decimal

### Verified reuse during execution

Across all supported fitting and held-out exercises, verification checked 30,349 calls between skill implementations in 73 implementation pairs. The table groups them into 73 pairs by skill name. Verification also checked 18,898 calls that started an exercise. A reused implementation can differ from the one chosen to teach the skill of the same name. The immediate prerequisite list describes the teaching order.

| Skill used | Skill using it | Checked calls |
| --- | --- | ---: |
| Add angle measures / Whole-number addition | Add like-denominator fractions | 487 |
| Add angle measures / Whole-number addition | Add mixed numbers | 1,620 |
| Add angle measures / Whole-number addition | Add three numbers | 936 |
| Add angle measures / Whole-number addition | Continue a numerical pattern | 194 |
| Add angle measures / Whole-number addition | Convert a mixed number to an improper fraction | 462 |
| Add angle measures / Whole-number addition | Estimate a sum by rounding to tens | 605 |
| Add angle measures / Whole-number addition | Evaluate expressions with addition and multiplication | 537 |
| Add angle measures / Whole-number addition | Find a rectangle's side from perimeter | 25 |
| Add angle measures / Whole-number addition | Find rectangle perimeter | 690 |
| Add angle measures / Whole-number addition | Find the dividend from divisor, quotient and remainder | 67 |
| Add angle measures / Whole-number addition | Identify a numerical pattern's rule | 50 |
| Add angle measures / Whole-number addition | List multiples | 82 |
| Add angle measures / Whole-number addition | Trade one ten for ten ones | 90 |
| Add angle measures / Whole-number addition | Write a repeated subtraction sequence | 103 |
| Compare whole numbers | Classify angles between 0° and 180° | 179 |
| Compare whole numbers | Compare a fraction with one or one-half | 42 |
| Compare whole numbers | Compare fractions | 769 |
| Compare whole numbers | Recognize an improper fraction | 21 |
| Division with remainder | Add mixed numbers | 540 |
| Division with remainder | Convert an improper fraction to a mixed number | 446 |
| Division with remainder | Estimate a quotient by rounding | 50 |
| Division with remainder | Find a rectangle's side from area | 25 |
| Division with remainder | Find a remainder from a given quotient | 67 |
| Division with remainder | Find the least common denominator | 167 |
| Division with remainder | Greatest common factor | 3,191 |
| Division with remainder | Least common multiple | 342 |
| Division with remainder | Remainder | 510 |
| Division with remainder | Test whether a number is a multiple | 1,020 |
| Greatest common factor | Find the least common denominator | 167 |
| Greatest common factor | Least common multiple | 342 |
| Greatest common factor | Reduce a fraction to lowest terms | 387 |
| Missing addend | Continue a numerical pattern | 428 |
| Missing addend | Find a missing angle | 21 |
| Missing addend | Find a rectangle's side from perimeter | 25 |
| Missing addend | Identify a numerical pattern's rule | 50 |
| Missing addend | List multiples | 82 |
| Missing addend | Subtract like-denominator fractions | 484 |
| Missing addend | Trade one ten for ten ones | 90 |
| Missing addend | Whole-number subtraction | 911 |
| Missing addend | Write a repeated addition sequence | 82 |
| Missing addend | Write a repeated subtraction sequence | 103 |
| Multiplicative comparison | Divide a product | 75 |
| Multiplicative comparison | Exact division | 344 |
| Multiplicative comparison | Find a rectangle's side from perimeter | 25 |
| Multiplicative comparison | Identify a numerical pattern's rule | 21 |
| Multiplicative comparison | Multiply by a quotient | 75 |
| Multiplicative comparison | Reduce a fraction to lowest terms | 774 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Compare a fraction with one or one-half | 42 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Compare fractions | 1,538 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Continue a numerical pattern | 234 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Convert a mixed number to an improper fraction | 462 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Convert hours to minutes | 149 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Convert kilometres to metres | 145 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Convert metres to centimetres | 149 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Divide a product | 75 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Estimate a product by rounding | 105 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Evaluate expressions with addition and multiplication | 557 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Find a rectangle's side from perimeter | 25 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Find rectangle area | 345 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Find the dividend from divisor, quotient and remainder | 67 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Find the least common denominator | 167 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Least common multiple | 342 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Multiply a fraction by a whole number | 570 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Multiply by a quotient | 75 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Multiply numbers ending in zeros | 96 |
| Multiply by 10 / Multiply by 100 / Whole-number multiplication | Scale a fraction's numerator and denominator | 222 |
| Primality through 100 / Primality through 120 | List primes up to a bound | 5,151 |
| Round to hundreds | Estimate a product by rounding | 106 |
| Round to hundreds | Estimate a quotient by rounding | 36 |
| Round to tens | Estimate a product by rounding | 104 |
| Round to tens | Estimate a quotient by rounding | 64 |
| Round to tens | Estimate a sum by rounding to tens | 1,210 |
| Test whether a number is a multiple | Test whether a number is a factor | 510 |

## Task census

Each verified option passed the fitting and held-out exercises for its task input. A single exercise can count toward more than one family when those families share the same input and answer rule.

| Task (benchmark identifier) | Fitting | Held out | Verified options | Held-out condition |
| --- | ---: | ---: | ---: | --- |
| Add three numbers (`Add3`) | 343 | 125 | 4 |  |
| Classify angles between 0° and 180° (`AngleClassify`) | 119 | 60 | 4 |  |
| Classify angles including boundaries and reflex angles (`AngleType`) | 9 | 7 | **0** | Unseen angle labels |
| Compare a fraction with one or one-half (`BenchmarkFraction`) | 24 | 18 | 13 |  |
| Borrow across place values (`BorrowAcrossPlaces`) | 18 | 18 | **0** |  |
| Compare decimals below one (`DecimalCompare`) | 600 | 110 | 1 |  |
| Express a fraction in hundredths (`DecimalHundredths`) | 8 | 6 | 8 |  |
| Compare decimals with whole parts (`DecimalOrder`) | 135 | 38 | **0** |  |
| Add decimals (`DecimalSum`) | 134 | 38 | **0** |  |
| Convert a decimal with a whole part to a fraction (`DecimalToFractionFull`) | 56 | 18 | 1 |  |
| Convert a decimal to a mixed number (`DecimalToMixed`) | 56 | 18 | 1 |  |
| Find a digit's value at a specified place (`DigitAtPlace`) | 21 | 22 | **0** |  |
| Find a digit's value in a two- or three-digit number (`DigitValue`) | 405 | 158 | 1 |  |
| Find the dividend from divisor, quotient and remainder (`Dividend`) | 40 | 27 | 27 |  |
| Estimate a sum by rounding to tens (`EstimateAdd`) | 484 | 121 | 6 |  |
| Estimate a difference by rounding (`EstimateDifference`) | 22 | 18 | **0** |  |
| Estimate a product by rounding (`EstimateProduct`) | 72 | 33 | 7 |  |
| Estimate a quotient by rounding (`EstimateQuotient`) | 30 | 20 | 6 |  |
| Estimate a sum at a specified place (`EstimateSumAtPlace`) | 32 | 18 | **0** |  |
| Write a fraction as division (`FractionAsQuotient`) | 12 | 9 | 9 |  |
| Compare fractions (`FractionCompare`) | 625 | 144 | 6 |  |
| Find the degrees in a fraction of a turn (`FractionOfTurn`) | 23 | 17 | **0** |  |
| Subtract like-denominator fractions (`FractionSub`) | 384 | 100 | 27 |  |
| Convert a fraction to a decimal with a whole part (`FractionToDecimalFull`) | 56 | 18 | 1 |  |
| Recognize an improper fraction (`ImproperTest`) | 12 | 9 | 18 |  |
| Test whether a number is a factor (`IsFactor`) | 384 | 126 | 11 |  |
| Test whether a number is a multiple (`IsMultiple`) | 384 | 126 | 11 |  |
| Find the least common denominator (`LeastDenominator`) | 131 | 36 | 15 |  |
| List multiples (`ListMultiples`) | 12 | 9 | 4 |  |
| Find a missing angle (`MissingAngle`) | 12 | 9 | 23 |  |
| Add mixed numbers (`MixedAdd`) | 432 | 108 | 10 |  |
| Subtract mixed numbers (`MixedSubtract`) | 132 | 37 | **0** |  |
| Convert a mixed number to a decimal (`MixedToDecimal`) | 56 | 18 | 1 |  |
| Multiply by a quotient (`MultiplyByQuotient`) | 48 | 27 | 43 |  |
| Continue a numerical pattern (`PatternGenerate`) | 96 | 33 | 8 |  |
| Identify a numerical pattern's rule (`PatternRecognize`) | 32 | 18 | 7 |  |
| Divide by a power of ten (`PowerTenDivision`) | 12 | 9 | 23 |  |
| Multiply by a power of ten (`PowerTenProduct`) | 12 | 9 | 33 |  |
| Divide a product (`ProductThenDivide`) | 48 | 27 | 43 |  |
| Classify a quadrilateral from its properties (`QuadrilateralType`) | 12 | 12 | **0** | Unseen right-angle counts |
| Find rectangle area (`RectArea`) | 225 | 120 | 32 |  |
| Find rectangle perimeter (`RectPerimeter`) | 225 | 120 | 4 |  |
| Find a rectangle's side from area (`RectSideFromArea`) | 16 | 9 | 25 |  |
| Find a rectangle's side from perimeter (`RectSideFromPerimeter`) | 16 | 9 | 29 |  |
| Remainder (`Remainder`) | 384 | 126 | 41 |  |
| Find a remainder from a given quotient (`RemainderFromQuotient`) | 40 | 27 | 40 |  |
| Write a repeated addition sequence (`RepeatedAddition`) | 12 | 9 | 4 |  |
| Write a repeated subtraction sequence (`RepeatedSubtraction`) | 12 | 9 | 4 |  |
| Round to hundreds (`Round100`) | 284 | 120 | 2 |  |
| Round at a specified place (`RoundAtPlace`) | 15 | 12 | **0** |  |
| Scale a fraction's numerator and denominator (`ScaleFraction`) | 84 | 27 | 29 |  |
| Multiply a fraction and simplify (`SimplifiedFractionProduct`) | 84 | 27 | **0** |  |
| Split a fraction into two addends (`SplitFraction`) | 30 | 27 | **0** |  |
| Separate trailing zeros as a power of ten (`StripTrailingZeros`) | 12 | 9 | 1 |  |
| Multiply numbers ending in zeros (`TrailingZeroProduct`) | 64 | 32 | 10 |  |
| Classify a triangle by its angles (`TriangleByAngle`) | 9 | 9 | **0** |  |
| Classify a triangle by its sides (`TriangleBySide`) | 64 | 33 | **0** |  |
| Convert between units (`UnitConversion`) | 129 | 35 | **0** | Unseen unit pair; ratios absent from prompts |
| Identify what a unit measures (`UnitKind`) | 11 | 11 | **0** | Unseen unit names |
| Rebuild a multi-digit number from place values (`WideContract`) | 5 | 4 | **0** |  |
| Write a multi-digit number as a sum of place values (`WideExpand`) | 5 | 4 | **0** |  |
| Whole-number addition (`add`) | 640 | 232 | 2 |  |
| Add angle measures (`angle_add`) | 615 | 102 | 2 |  |
| Compare whole numbers (`compare`) | 640 | 219 | 2 |  |
| Decimal to fraction (`decimal_to_fraction`) | 83 | 27 | 1 |  |
| Division with remainder (`divide_remainder`) | 384 | 134 | 22 |  |
| Divisors (`divisors`) | 80 | 20 | 18 |  |
| Exact division (`exact_divide`) | 240 | 104 | 35 |  |
| Write an expanded two-digit number in standard form (`expanded_to_standard`) | 68 | 22 | 32 |  |
| Add like-denominator fractions (`fraction_add`) | 384 | 103 | 27 |  |
| Multiply a fraction by a whole number (`fraction_times_whole`) | 531 | 39 | 24 |  |
| Fraction to decimal (`fraction_to_decimal`) | 76 | 34 | 2 |  |
| Greatest common factor (`gcf`) | 256 | 87 | 10 |  |
| Convert hours to minutes (`hr_to_min`) | 80 | 69 | 10 |  |
| Convert an improper fraction to a mixed number (`improper_to_mixed`) | 378 | 68 | 41 |  |
| Convert kilometres to metres (`km_to_m`) | 80 | 65 | 10 |  |
| Least common multiple (`lcm`) | 256 | 86 | 15 |  |
| Convert metres to centimetres (`m_to_cm`) | 80 | 69 | 10 |  |
| Missing addend (`missing_addend`) | 755 | 156 | 14 |  |
| Evaluate expressions with addition and multiplication (`mixed_expression`) | 128 | 25 | 3 |  |
| Convert a mixed number to an improper fraction (`mixed_to_improper`) | 378 | 84 | 19 |  |
| Multiplicative comparison (`multiplicative_comparison`) | 240 | 105 | 35 |  |
| Whole-number multiplication (`multiply`) | 272 | 170 | 11 |  |
| Primality through 100 (`prime100`) | 81 | 20 | 18 |  |
| Primality through 120 (`prime120`) | 81 | 40 | 18 |  |
| List primes up to a bound (`primes_up_to`) | 81 | 20 | 18 |  |
| Reduce a fraction to lowest terms (`reduce_fraction`) | 272 | 115 | 20 |  |
| Trade one ten for ten ones (`regroup`) | 68 | 22 | 36 |  |
| Round to tens (`round10`) | 212 | 130 | 4 |  |
| Write a two-digit number in expanded form (`standard_to_expanded`) | 68 | 22 | 3 |  |
| Whole-number subtraction (`subtract`) | 755 | 156 | 14 |  |
| Multiply by 10 (`times10`) | 16 | 13 | 11 |  |
| Multiply by 100 (`times100`) | 16 | 18 | 11 |  |
