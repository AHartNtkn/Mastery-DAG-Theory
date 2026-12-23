# A4. Symbolic Grade 4 Apex audit

**Draft · Full execution verified, compulsory optimality open**

## Benchmark and reproduction

The benchmark combines the [A2 population and controller rivals](A2-apex-grade4-31-audit.md) with 52 new bare C1 families. There are 83 declarations across both horizons and 82 active question families per horizon. The two primality declarations share a question interface. Each execution prices one active primality horizon, with both acceptance predicates checked on their common inputs. All 52 new families run at both horizons. Their 337 workload rows have six to twelve inputs per family, except the special-angle task, which enumerates its four inputs. The named coverage request exceeds 68 C1 declarations when counted individually; normalized controller heads and selected stages are separate counts.

The [C1 declarations](../../../src/mastery_dag/apex/grade4_full_c1.py) define public inscriptions, structural strata, answer formats, and independent acceptance predicates. Unit conversions provide the written quantity and leave the conversion coefficient to discovery. Numeric angle problems give the total and one part. Rounding estimation gives a place value and uses round-half-up; quotient estimation uses compatible rounded operands. Pattern generation asks for one step with the rule given, and recognition asks for a unique additive or integral-geometric class on the bounded inputs. Expanded notation covers two- and three-digit inscriptions. Decimal work is limited to tenths and hundredths. The workloads are finite diagnostic samples except where a finite support is expressly enumerated.

```bash
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 \
  PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/run_apex_grade4_full.py --discovered-slice
```

The construction uses A2's equal mass within strata and among a question's strata. Identical canonical inscriptions have one execution and conjoined acceptance tests. The high-exposure experiment prices each of the three printed power-of-ten multiplication questions at exposure 200; all other exposures are 1. Balanced uses `H=190, λ=1500, γ=1, c=100`. Scaffolding uses `H=170, λ=150, γ=8, c=50`. All modes use `η=1/10, ρ=0, κ=2, β=1`, 20 attention words, 192 paper cells, a 10,000-tick task limit, a 32,768-bit local entry cap, and one counterfactual probe attempt per key and record. A1 packs the linked code, descriptors, index halfwords, and payload pairs under the image capacities `(16384, 256, 65535, 65535)`.

The paid tag dispatcher chooses an executable controller. `infer_head()` extracts the reached body from the local and relocated images. A proper factor earns credit only from its checked invocation, and A3 chooses the learning order from the resulting paid traces. A verified candidate is a complete C2 execution on the declared rows. An A3 optimum certifies the schedules retained by the bounded search and does not extend those finite-slice claims to every exercise matching a syllabus title.

## Comparison boundary

The public Math Academy outline provides the 140 topic IDs, their course organization, and examples of its teaching progression. Its published technical overview illustrates prerequisite edges in a small graph; it gives no export of the full Grade 4 graph. The head-to-head comparison uses topic granularity, course order, representations, and the traces and covers actually observed in Apex. An edge-by-edge comparison would require Math Academy’s Grade 4 prerequisite list. [Grade 4 outline and outcomes](https://mathacademy.com/courses/4th-grade-math) · [Math Academy's graph description](https://mathacademy.com/how-our-ai-works)

## Full-population C2 execution

Each default installation used one admitted route per dispatch block. The runner decoded the complete binary, verified relocation, and replayed all canonical raw inputs while checking the C1 answer, source sites, taken successors, register state modulo sealed continuation relocation, paper edits, and probes. A separate unrolled controller for the multiplication/division expression exceeded the 32,768-bit local footprint. The smaller interpreter for that relation passed. A full installed image and a feasible acquisition order are separate claims.

| Horizon | Active family declarations | Canonical raw inputs | Retained traces | Potential scopes | Dispatch blocks | Default image bits | Default (C, D, K, Vₚ) | Maximum local bits | Normalized default heads |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 100 | 82 | 922 | 1,675 | 554 | 71 | 192,864 | (5,575, 12, 830, 22) | 31,744 | 68 |
| 120 | 82 | 942 | 1,594 | 554 | 71 | 194,144 | (5,615, 12, 830, 22) | 31,744 | 68 |

Every row below denotes one observed shared executable head in both default images, with equality obtained from `infer_head()`. The two Prime names are finite declarations of one task. A route with guarded shortcuts can distribute a family across more than one head.

```text
add == angle_add
angle_missing == missing_addend == subtract
exact_divide == multiplicative_comparison
expanded_to_standard == mixed_expression
hr_to_min == min_to_sec
kg_to_g == km_to_m == l_to_ml
lcm == least_common_denominator
multiply == pattern_mul == rect_area == times10 == times100 == times1000
prime100 == prime120
```

Discovery enumerates bounded literal words for compatible unary bindings and tests powers of the medium radix by their printed shifts or windows. It fits threshold partitions through C1 acceptance and lowers them to word tests. Its record, expression, and recurrence searches have explicit finite grammars over previously executable operations. For example, the record search tries normalized ratios and arithmetic combinations of visible columns. The C1 input supplies no coefficient bindings, computation trees, or prerequisites. A compiler-certified match and a checked input–output commit are required for factor credit.

The complete route replay matters because fixed bindings and public field permutations can both jump to the same arithmetic instructions. The factor checker verifies the actual caller site as well as the destination of a bound invocation. A plain alias therefore receives the inferred public head without adding a spurious call from that head to itself.

## A3 results and proof status

The unchanged A3 solver was invoked in each requested regime. The faithful runs proved infeasibility. Each compulsory solve was stopped after approximately 15 minutes in the constructor without an exact result. In compulsory mode, separate first-feasibility diagnostics reused A3's exact CP-SAT schedule master and predecessor-ideal extension. They stopped as soon as an order was found and independently certified. All four complete linked candidates were feasible at their original ceilings, with no family removed or reweighted beyond the declared regime.

The compulsory dimensions and compile times below are from those diagnostic masters before search cuts. Their lower bounds are exact schedule-master bounds across the full catalogue. Their upper bounds price independently verified feasible designs. The faithful dimensions come from completed `solve()` calls, and their total includes compilation and search. Runtime is wall seconds with OR-Tools 9.8.3296 and one CP-SAT worker. The interrupted compulsory solves did not return exact search or final model statistics. Their table entries describe the separate diagnostic masters and verified candidates.

| Regime | Mode | Proof status | Master variables / constraints | Compile s | Exact search s | Exact-mode total s | Global lower bound | Replayed candidate J | Candidate bits and counts | V / covers / depth / components / isolates | Proper stages |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: |
| Balanced N=100 | Compulsory | Feasible, optimum open | 2,742 / 13,220 | 41.733 | — | — | `782980283/1512` | `4036554667/7560` | 192,480 · (5,542, 15, 860, 22) | 76 / 72 / 6 / 21 / 20 | 6 |
| Balanced N=120 | Compulsory | Feasible, optimum open | 2,726 / 13,160 | 34.661 | — | — | `1316590469/2520` | `1357146593/2520` | 193,760 · (5,582, 15, 860, 22) | 77 / 73 / 6 / 21 / 20 | 7 |
| High shortcut exposure N=100 | Compulsory | Feasible, optimum open | 2,742 / 13,220 | 32.875 | — | — | `224984489/378` | `577667879/945` | 192,480 · (5,542, 15, 860, 22) | 76 / 72 / 6 / 21 / 20 | 6 |
| Scaffolding N=100 | Compulsory | Feasible, optimum open | 2,742 / 13,256 | 53.529 | — | — | `3376490059/7560` | `3418370191/7560` | 192,480 · (5,542, 15, 860, 22) | 102 / 99 / 8 / 21 / 7 | 32 |
| Balanced N=100 | Faithful | **INFEASIBLE** | 2,742 / 13,226 | 34.590 | 111.577 | 146.524 | — | — | — | — | — |
| Balanced N=120 | Faithful | **INFEASIBLE** | 2,726 / 13,166 | 46.324 | 118.425 | 165.108 | — | — | — | — | — |
| High shortcut exposure N=100 | Faithful | **INFEASIBLE** | 2,742 / 13,226 | 32.655 | 94.039 | 126.989 | — | — | — | — | — |
| Scaffolding N=100 | Faithful | **INFEASIBLE** | 2,742 / 13,262 | 33.251 | 78.799 | 112.338 | — | — | — | — | — |

Shortcut exposure changes the deployment term alone. Balanced N=100 and high-exposure N=100 have the same catalogue, ceilings, and faithful admissibility constraints. Both independent A3 runs returned infeasibility, as expected from their identical feasibility conditions. Scaffolding changes the lesson ceiling and received a separate faithful proof.

The full catalogue has 110 retained schedules distributed over 71 blocks at N=100 and 109 schedules over 71 blocks at N=120. The products of per-block choice counts are 179,159,040 and 89,579,520 before linkage and readiness constraints. A3 defers local lower bounds for head contexts whose choice product exceeds 1,024. Nine potential heads hit this threshold in a Balanced N=120 diagnostic. Completing the deferred bounds for its first schedule tuple raised that tuple's lower bound from `1316590469/2520` to `1356609833/2520`. A stronger tuple bound still leaves all other open tuples in the global proof. An independent diagnostic retained the mandatory full-assessment price even for deferred contexts. Its exact initial CP-SAT lower bound was `1343265929/2520` across the entire N=120 catalogue. Its best independently verified incumbent, priced by the original objective and replayed on all 942 inputs, was `269916613/504`. The initial interval has width 2,506.8. After 11 separately priced schedule tuples its last proved open-master bound was `1347062729/2520`. The next CP-SAT call reached its time limit with a feasible result and no proof. The complete N=120 graph printed below is the first feasible certificate with objective `1357146593/2520`.

The regression run of `scripts/verify_apex.py` passed in 18.06 s. `scripts/run_apex_grade4_31.py` passed all eight exact mode checks and its original objective assertions in 124.89 s. The repository bytecode check found zero `__pycache__` directories and zero `*.pyc` files.

The compulsory scaling gate remains open. The executable and faithful runs establish a substantial increase in checked scope and a concrete limit of the current order search. A full optimality claim requires a certified incumbent and a bound for every remaining schedule and order alternative.

## E3 coverage ledger

This audit classifies 95 topic titles as having a direct symbolic target or a bounded symbolic core, 26 as visual, 10 as verbal or contextual, and 9 as lexical or convention naming. Each of the 95 has at least one checked C2 realization in the combined installation. The request stated a 102-topic symbolic reference count. The 95 checked titles are 93.1% of that reference count, with 41 ledger rows carrying an explicit method, representation, or interface caveat. Counts describe this ledger's title interpretation and finite diagnostic workloads. The public data do not enumerate exercises for the full method-level denominator.

**C2** indicates that the referenced C1 family has a checked controller on its declared rows. **F1** indicates a visual task deferred to diagrammatic representations. A topic can have a C2 numerical core and a deferred modeling component. The inherited `missing_addend` and `primes_up_to` workloads also replay and are supplemental checks.

| E3 ID | Topic | Evidence |
| --- | --- | --- |
| 1.1.1 | Evaluate expressions combining addition and multiplication | `mixed_expression` (C2) |
| 1.1.2 | Evaluate expressions combining multiplication and division | `mixed_expr_div` (C2). Explicit parenthesized exact quotients |
| 1.1.3 | Solve multistep story problems with arithmetic | Excluded · verbal/context |
| 1.1.4 | Further multistep stories using the four arithmetic operations | Excluded · verbal/context |
| 1.2.1 | Read multiplication equations as multiplicative comparisons | `multiplicative_comparison` (C2). Numeric factor query |
| 1.2.2 | Turn comparison statements into equations | Excluded · verbal/context |
| 1.2.3 | Solve stories involving additive and multiplicative comparisons | Excluded · verbal/context |
| 1.2.4 | Produce patterns | `pattern_add` (C2), `pattern_mul` (C2). Rule supplied |
| 1.2.5 | Recognize patterns | `pattern_recognize` (C2). Rule recognition must be checked separately from next-term execution |
| 2.3.1 | Digit values in numerals of at most four digits | `digit_value` (C2) |
| 2.3.2 | Digit values in numerals of at most seven digits | `digit_value` (C2) |
| 2.3.3 | Express whole-number numerals as number names | Excluded · lexical/conventions |
| 2.3.4 | Read number names for whole numbers | Excluded · lexical/conventions |
| 2.3.5 | Standard notation → expanded notation | `standard_to_expanded` (C2), `expand_3digit` (C2). Two- and three-digit inscriptions |
| 2.3.6 | Expanded notation → standard notation | `expanded_to_standard` (C2), `contract_3digit` (C2). Two- and three-digit inscriptions |
| 2.3.7 | Represent one value with different place-value groupings | `regroup` (C2), `regroup_hundreds` (C2). Prescribed equivalent output form |
| 2.3.8 | Further equivalent regroupings by place | `regroup_hundreds` (C2). One borrowing operation |
| 2.3.9 | Regroup by borrowing from another place | `regroup` (C2), `regroup_hundreds` (C2) |
| 2.4.1 | Compare values by digit position | `compare` (C2), `digit_value` (C2). Numerical comparison and value extraction |
| 2.4.2 | Determine which whole number is greater or whether they are equal | `compare` (C2) |
| 2.4.3 | Use digit positions to compare whole numbers | `compare` (C2), `digit_value` (C2). No requirement to identify a determining position in the answer |
| 2.4.4 | Downward rounding of whole numbers | `round10` (C2), `round100` (C2), `round1000` (C2) |
| 2.4.5 | Upward rounding of whole numbers | `round10` (C2), `round100` (C2), `round1000` (C2) |
| 2.4.6 | Round up when the digit being increased is 9 | `round10` (C2), `round100` (C2), `round1000` (C2) |
| 3.5.1 | Add two 2-digit whole numbers | `add` (C2) |
| 3.5.2 | Add a 3-digit number and a 2-digit number | `add` (C2) |
| 3.5.3 | Add 3-digit numbers | `add` (C2) |
| 3.5.4 | Add numbers with at most 5 digits | `add` (C2) |
| 3.5.5 | Add numbers with at most 7 digits | `add` (C2) |
| 3.5.6 | Add three numbers with multiple digits | `add_three` (C2) |
| 3.5.7 | Estimate sums of multi-digit numbers | `estimate_add` (C2). Declared rounding convention |
| 3.6.1 | Subtract two 2-digit numbers | `subtract` (C2) |
| 3.6.2 | Subtract a 2-digit number from a 3-digit number | `subtract` (C2) |
| 3.6.3 | Subtract 3-digit numbers | `subtract` (C2) |
| 3.6.4 | Subtract numbers with at most 5 digits | `subtract` (C2) |
| 3.6.5 | Subtract numbers with at most 7 digits | `subtract` (C2) |
| 3.6.6 | Estimate differences of multi-digit numbers | `estimate_sub` (C2). Declared rounding convention |
| 4.7.1 | Relate a product to its factors | `is_factor` (C2) |
| 4.7.2 | Determine a number’s factors | `divisors` (C2) |
| 4.7.3 | Distinguish primes from composites | `prime100` (C2), `prime120` (C2). Exhaustive at the selected horizon. No separate prime-list topic |
| 4.7.4 | Determine multiples of a number | `multiples_list` (C2) |
| 4.7.5 | Find the smallest common multiple | `lcm` (C2) |
| 4.7.6 | Relate being a factor to being a multiple | `is_factor` (C2), `is_multiple` (C2) |
| 4.7.7 | Find the largest common factor | `gcf` (C2) |
| 4.8.1 | Use place value to multiply by 10, 100, or 1,000 | `times10` (C2), `times100` (C2), `times1000` (C2). Positional representations are covered only if the selected controller uses the corresponding scan |
| 4.8.2 | Use the zero pattern for products with 10, 100, or 1,000 | `times10` (C2), `times100` (C2), `times1000` (C2). Shortcut-sensitive execution |
| 4.8.3 | Rewrite numerals that have trailing zeros | `trailing_zero_form` (C2). Rewriting needs its own output representation |
| 4.8.4 | Compute products of whole numbers with trailing zeros | `multiply` (C2). Numeric product available. Trailing-zero strategy needs trace evidence |
| 4.8.5 | Express multiplication through repeated addition | `multiply` (C2). Numeric product available. Repeated-addition representation requires separate evidence |
| 4.8.6 | Use repeated subtraction to multiply | `multiply` (C2). Numeric product available. Repeated-subtraction representation requires separate evidence |
| 4.8.7 | Estimate products of multi-digit numbers | `estimate_mul` (C2). Declared rounding convention |
| 4.9.1 | Area model for 2-digit × 1-digit products | F1 · visual |
| 4.9.2 | Area model for multi-digit × 1-digit products | F1 · visual |
| 4.9.3 | Place-value method for 2-digit × 1-digit products | `multiply` (C2). Numeric product. No assessed place-value expansion of intermediate products |
| 4.9.4 | Place-value method for multi-digit × 1-digit products | `multiply` (C2). Numeric product. No assessed place-value expansion of intermediate products |
| 4.9.5 | Area model for 2-digit × 2-digit products | F1 · visual |
| 4.9.6 | Place-value method for 2-digit × 2-digit products | `multiply` (C2). Numeric product. No assessed place-value expansion of intermediate products |
| 5.10.1 | Connect division to multiplication | `exact_divide` (C2) |
| 5.10.2 | Use models to explain what a remainder represents | F1 · visual |
| 5.10.3 | Determine what is left over after division | `remainder_only` (C2) |
| 5.10.4 | Name and distinguish the four quantities in division | Excluded · lexical/conventions |
| 5.10.5 | Compute a division result when there is a remainder | `divide_remainder` (C2) |
| 5.10.6 | Decide what a remainder means in a given situation | Excluded · verbal/context |
| 5.10.7 | Use zero patterns to divide by 10, 100, or 1,000 | `div_by_10` (C2), `div_by_100` (C2), `div_by_1000` (C2) |
| 5.10.8 | Use multiplication to divide by a 1-digit number | `exact_divide` (C2). Numeric quotient. Method depends on the selected controller |
| 5.10.9 | Use positional decomposition to divide | `divide_remainder` (C2). Numeric exit only |
| 5.10.10 | Estimate quotients involving multi-digit numbers | `estimate_div` (C2). Declared rounding convention |
| 5.11.1 | Area model for a 2-digit dividend and 1-digit divisor | F1 · visual |
| 5.11.2 | Area model for a multi-digit dividend and 1-digit divisor | F1 · visual |
| 5.11.3 | Further area-model work with multi-digit dividends and 1-digit divisors | F1 · visual |
| 5.11.4 | Partial quotients for a 2-digit dividend and 1-digit divisor | `divide_remainder` (C2). Quotient and remainder only. No partial-quotient transcript |
| 5.11.5 | Partial quotients with a remainder, 2-digit dividend and 1-digit divisor | `divide_remainder` (C2). Quotient and remainder only. No partial-quotient transcript |
| 5.11.6 | Partial quotients for a multi-digit dividend and 1-digit divisor | `divide_remainder` (C2). Quotient and remainder only. No partial-quotient transcript |
| 6.12.1 | Represent fractions with models | F1 · visual |
| 6.12.2 | Show fractions on a number line | F1 · visual |
| 6.12.3 | Write number names for unit fractions | Excluded · lexical/conventions |
| 6.12.4 | Write number names for fractions | Excluded · lexical/conventions |
| 6.12.5 | Read a fraction as a quotient | `improper_to_mixed` (C2). Quotient interpretation on improper-fraction slice |
| 6.13.1 | Introduce improper fractions | `is_improper` (C2) |
| 6.13.2 | Show mixed numbers with models | F1 · visual |
| 6.13.3 | Show mixed numbers on a number line | F1 · visual |
| 6.13.4 | Express division results in mixed notation | `improper_to_mixed` (C2). Fraction written as first input |
| 6.13.5 | Improper fraction → mixed number | `improper_to_mixed` (C2) |
| 6.13.6 | Mixed number → improper fraction | `mixed_to_improper` (C2) |
| 6.14.1 | Use area models to obtain equivalent fractions | F1 · visual |
| 6.14.2 | Work with equal fractions in different forms | `scale_equivalent_fraction` (C2) |
| 6.14.3 | Find the smallest shared denominator | `least_common_denominator` (C2) |
| 6.14.4 | Reduce fractions to simplest form | `reduce_fraction` (C2) |
| 6.15.1 | Determine the order of two fractions | `fraction_compare` (C2) |
| 6.15.2 | Use unit benchmarks to order fractions | `fraction_compare_unit` (C2). Compare a single fraction with one. Ordering two fractions via the benchmark is a separate target |
| 6.15.3 | Use ½ as a reference in fraction comparisons | `fraction_compare_half` (C2) |
| 6.15.4 | Use a shared denominator to compare visual fraction models | F1 · visual |
| 6.15.5 | Use a shared denominator to compare fractions | `fraction_compare` (C2). Numeric ordering can be tested. A shared-denominator explanation is a separate target |
| 6.16.1 | Model addition of fractions with a shared denominator | F1 · visual |
| 6.16.2 | Compute sums of fractions with a shared denominator | `fraction_add` (C2) |
| 6.16.3 | Compute differences of fractions with a shared denominator | `fraction_sub` (C2) |
| 6.16.4 | Solve stories involving fraction sums with a shared denominator | Excluded · verbal/context |
| 6.16.5 | Solve stories involving fraction differences with a shared denominator | Excluded · verbal/context |
| 6.16.6 | Use models to split a fraction into addends | F1 · visual |
| 6.16.7 | Express a fraction as a sum of fractions | `fraction_decompose` (C2). Standalone decomposition asks for addends, not a given sum |
| 6.17.1 | Add mixed numbers whose fractional parts have a shared denominator | `mixed_add` (C2) |
| 6.17.2 | Subtract mixed numbers whose fractional parts have a shared denominator | `mixed_sub` (C2) |
| 6.17.3 | Convert to improper fractions to subtract mixed numbers with a shared denominator | `mixed_sub` (C2). Numeric result. Improper-fraction route requires trace evidence |
| 6.17.4 | Solve stories about adding mixed numbers with a shared denominator | Excluded · verbal/context |
| 6.17.5 | Solve stories about subtracting mixed numbers with a shared denominator | Excluded · verbal/context |
| 6.18.1 | Model a unit fraction times a whole number | F1 · visual |
| 6.18.2 | Model a fraction times a whole number | F1 · visual |
| 6.18.3 | Compute a fraction times a whole number | `fraction_times_whole` (C2) |
| 6.18.4 | Solve stories about multiplying a fraction by a whole number | Excluded · verbal/context |
| 6.18.5 | Use simplification strategies for fraction × whole-number products | `fraction_times_whole_reduced` (C2) |
| 6.19.1 | Fractions with power-of-ten denominators | `scale_equivalent_fraction` (C2), `decimal_fraction_add` (C2). Power-of-ten denominators in a bounded slice |
| 6.19.2 | Locate decimals on a number line | F1 · visual |
| 6.19.3 | Compare decimals through the hundredths place | `decimal_compare` (C2) |
| 6.19.4 | Fraction → decimal | `fraction_to_decimal` (C2). Tenths and hundredths |
| 6.19.5 | Mixed number → decimal | `mixed_to_decimal` (C2) |
| 6.19.6 | Decimal → fraction | `decimal_to_fraction` (C2). Tenths and hundredths |
| 6.19.7 | Decimal → mixed number | `decimal_to_mixed` (C2) |
| 6.19.8 | Compute sums of decimal fractions | `decimal_fraction_add` (C2). Includes unlike denominators |
| 7.20.1 | Length measurement units | Excluded · lexical/conventions |
| 7.20.2 | Mass measurement units | Excluded · lexical/conventions |
| 7.20.3 | Time measurement units | Excluded · lexical/conventions |
| 7.20.4 | Volume measurement units | Excluded · lexical/conventions |
| 7.20.5 | Express metric lengths in smaller units | `m_to_cm` (C2), `km_to_m` (C2) |
| 7.20.6 | Express customary lengths in smaller units | `ft_to_in` (C2), `yd_to_ft` (C2) |
| 7.20.7 | Express volumes in smaller units | `l_to_ml` (C2) |
| 7.20.8 | Express masses in smaller units | `kg_to_g` (C2), `lb_to_oz` (C2) |
| 7.20.9 | Express durations in smaller units | `hr_to_min` (C2), `min_to_sec` (C2), `day_to_hr` (C2) |
| 7.21.1 | Make and read line plots | F1 · visual |
| 7.21.2 | Make and read line plots involving fractions | F1 · visual |
| 7.22.1 | Distinguish points, lines, rays, and line segments | F1 · visual |
| 7.22.2 | Identify angles and quantify their size | F1 · visual |
| 7.22.3 | Relate angle measure to circles | F1 · visual |
| 7.22.4 | Read angle sizes with a protractor | F1 · visual |
| 7.22.5 | Classify angles of 90°, 180°, 360°, and 0° | `angle_classify_special` (C2) |
| 7.22.6 | Distinguish acute, obtuse, and reflex angles | `angle_classify_range` (C2) |
| 7.22.7 | Sort figures by their angles | F1 · visual |
| 7.22.8 | Add angle measures | `angle_add` (C2) |
| 7.22.9 | Solve problems about angles | `angle_missing` (C2). Given the whole and one part. Diagram and context deferred |
| 7.22.10 | Recognize parallel and perpendicular lines | F1 · visual |
| 7.22.11 | Use rectangles as models | `rect_perimeter` (C2), `rect_area` (C2). Numerical rectangle core only. Modeling context and picture deferred |

## Unit-by-unit comparison

| Unit | What Apex demonstrates | What remains outside the demonstrated Grade 4 structure |
| --- | --- | --- |
| 1. Operations and algebraic thinking | Checked evaluation of mixed expressions, an inferred multiplication head shared by rule-driven pattern extension, and bounded classification of numeral triples. | The pattern tasks cover one extension step and a restricted recognition class. The syllabus also develops verbal comparison, equation formation, and multistep problem modeling. |
| 2. The number system | Positional windows recover a digit's value through seven digits. Expansion, contraction, regrouping, and three rounding scales execute with real carries and internal arithmetic. | Expansion is sampled at two and three digits. The order answers do not identify the decisive position, and regrouping uses a prescribed output form. The syllabus gives place-value ideas a wider representational role. |
| 3. Addition and subtraction | Shared Add and Sub heads cross task labels. Three-addend and rounded-estimate controllers execute by composing checked arithmetic. The families expose widths and carry/borrow cases. | Width strata are workload inputs. An educational progression requires observing which automatic scopes the optimization actually selects. Numeric estimates use one declared rule and do not exercise selection of a strategy from context. |
| 4. Multiplication | Divisibility, factors, primes, common factors and multiples, fixed-operand shortcuts, and bounded iterated multiples all execute. The iterator has actual Add calls over consecutive outputs. | The whole-number product relation permits several procedures. It provides no separate assessment of area models, place-value explanations, or the two repeated-operation representations. |
| 5. Division | Remainder and quotient outputs, exact power-of-ten windows, and compatible-number estimates are executable. The binary can distinguish a pure positional shortcut from general division. | A numerical quotient or remainder proves the end value. It leaves the partial-quotient transcript, strategy explanation, model, and interpretation of a remainder in context outside the tested answer. |
| 6. Fractions and decimals | The system reuses LCM for denominator selection. It executes comparisons, mixed arithmetic, reduction, fixed-point conversion, and unlike tenths/hundredths addition. | Fractions and decimals are presented as bounded paper formats. Several benchmark and explanatory tactics permit multiple implementations, and the numerical answer alone cannot establish the method used. Visual fraction and decimal representations carry much of the public course’s progression. |
| 7. Measurement and data | Conversion coefficients and label equivalences emerge from the acceptance predicates. Geometry's numerical core reuses Add, Sub, and Mul. Threshold tests produce angle labels. | Data displays, protractor use, geometric relations, and the physical meaning of measurement units are outside the tested symbolic interface. Rectangle and angle problems start after the quantities have been identified. |

In the N=120 certificate, Add directly prepares multiple-list generation and three-addend addition. Round100 and Round1000 directly prepare all four estimates. DivRem directly prepares remainder extraction and quotient estimation. The same graph has 20 isolates, including digit extraction, numeral expansion and contraction, decimal conversions, and angle classification. It gives limited explicit preparation between representations even where the public syllabus separates and sequences them.

Apex is reasonable as a compiler and compression benchmark for these bounded symbolic tasks. It is not yet competitive with Math Academy as a Grade 4 curriculum. The latter deliberately develops concrete models, choices of strategy, terminology, and problem formulation. Those activities produce distinct assessment and prerequisite obligations even when their final arithmetic uses a controller already present in Apex. The strongest direct evidence here is executable transfer and the reuse of normalized controllers across course units. [Math Academy Grade 4 outcomes](https://mathacademy.com/courses/4th-grade-math) · [Math Academy's description of lesson design](https://mathacademy.com/common-core-standards)

## Balanced N=120 compulsory feasibility certificate

The first feasible A3 order extension of the minimum schedule-master tuple gave exact objective `1357146593/2520`. Its installation has 193,760 bits and `(C,D,K,Vₚ) = (5582,15,860,22)`. Separately, the schedule master proved a lower bound of `1316590469/2520` with 2,726 variables and 13,160 constraints in this pass. These bounds enclose the compulsory optimum. This certificate passed `solver.verify()`, binary decoding, relocation, and full replay of the 942 active raw inputs.

The graph has 77 vertices, 73 covers, depth six, 21 weak components, 20 isolates, and seven proper progressive stages. The scope predicates below are emitted by the measure grid, including predicate aliases for whole-head extensions. The seven proper vertices are V13, V21, V30, V132, V141, V197, and V328.

The shared heads in this installation are V0 (the two Prime declarations), V18 (Add and angle addition), V27 (Sub, missing addend, and angle difference), V34 (Mul, multiplicative pattern extension, rectangle area, and all three printed fixed powers of ten), V83 (exact division and multiplicative comparison), V299 (expanded notation contraction and mixed Add/Mul expressions), and V491 (the three ×1,000 conversions). The selected LCM and least-common-denominator routes have different heads here. The two ×60 routes also have different heads in this installation. The default images show that both equalities are attainable from verified routes. Numerical equivalence does not guarantee that the chosen executables share a normalized head.

```text
V0 {'prime100': 101, 'prime120': 121} M4a-auto=(('ticks', 1024), ('cells', 1), ('loop-trips', 256), ('probe-cells', 64)) N=228/5 R=628
V13 {'prime100': 4, 'prime120': 4} M4a-auto=(('probe-cells', 2),) N=61 R=65
V18 {'add': 21, 'angle_add': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=151/5 R=257
V21 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 {'angle_missing': 7, 'missing_addend': 16, 'subtract': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=469/5 R=264
V30 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V34 {'multiply': 30, 'pattern_mul': 6, 'rect_area': 6, 'times10': 15, 'times100': 15, 'times1000': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=167 R=739
V83 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=29 R=816
V98 {'gcf': 13} M4a-auto=(('ticks', 1024), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=88 R=907
V107 {'lcm': 13} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 256), ('probe-cells', 64)) N=36 R=2664
V116 {'reduce_fraction': 12} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 32)) N=51 R=1799
V122 {'divisors': 22} M4a-auto=(('ticks', 8192), ('cells', 32), ('loop-trips', 1024), ('probe-cells', 256)) N=159 R=6965
V132 {'divisors': 3} M4a-auto=(('loop-trips', 8), ('probe-cells', 16)) N=73 R=154
V138 {'primes_up_to': 17} M4a-auto=(('ticks', 2048), ('cells', 128), ('loop-trips', 128), ('probe-cells', 128)) N=817/5 R=1245
V141 {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=149 R=199
V189 {'improper_to_mixed': 11} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=181 R=519
V195 {'divide_remainder': 17} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=199/5 R=683
V197 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V205 {'compare': 20} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=20 R=303
V235 {'round10': 26} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=182 R=182
V249 {'min_to_sec': 6} M4a-auto=(('ticks', 4096), ('cells', 16), ('loop-trips', 256), ('probe-cells', 32)) N=83 R=439
V261 {'hr_to_min': 19} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=37 R=550
V288 {'m_to_cm': 16} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=38 R=189
V298 {'standard_to_expanded': 20} M4a-auto=(('ticks', 64), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=45 R=45
V299 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=158 R=703
V305 {'regroup': 21} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=26 R=178
V307 {'fraction_to_decimal': 21} M4a-auto=(('ticks', 64), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=61 R=61
V308 {'decimal_to_fraction': 21} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=69 R=69
V310 {'fraction_add': 10} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=47 R=138
V313 {'fraction_times_whole': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=47 R=252
V321 {'mixed_to_improper': 9} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=53 R=412
V327 {'mixed_expr_div': 6} M4a-auto=(('ticks', 2048), ('cells', 32), ('loop-trips', 128), ('probe-cells', 64)) N=197/10 R=1184
V328 {'mixed_expr_div': 4} M4a-auto=(('ticks', 1024),) N=140 R=751
V332 {'pattern_add': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=155 R=155
V348 {'pattern_recognize': 8} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 8)) N=84 R=265
V352 {'digit_value': 8} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 16), ('probe-cells', 0)) N=133 R=133
V360 {'expand_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 16), ('loop-trips', 0), ('probe-cells', 0)) N=102 R=102
V361 {'contract_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=74 R=74
V362 {'regroup_hundreds': 6} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 8)) N=71 R=212
V364 {'round100': 9} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 4)) N=126 R=268
V369 {'round1000': 9} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 4)) N=120 R=240
V373 {'add_three': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 64), ('probe-cells', 16)) N=53 R=494
V377 {'estimate_add': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 8)) N=111 R=429
V380 {'estimate_sub': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=112 R=437
V383 {'is_factor': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=104 R=932
V389 {'is_multiple': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=105 R=790
V395 {'multiples_list': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=140 R=491
V400 {'estimate_mul': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 128), ('probe-cells', 32)) N=116 R=960
V405 {'trailing_zero_form': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 0)) N=161 R=161
V410 {'remainder_only': 7} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=58 R=562
V416 {'div_by_10': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=106 R=106
V420 {'div_by_100': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=101 R=101
V425 {'div_by_1000': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 4), ('probe-cells', 0)) N=96 R=96
V430 {'estimate_div': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=98 R=828
V435 {'is_improper': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 2)) N=93 R=93
V439 {'scale_equivalent_fraction': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=88 R=576
V445 {'least_common_denominator': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=70 R=1089
V450 {'fraction_compare': 8} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=107 R=715
V455 {'fraction_compare_half': 8} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=104 R=184
V458 {'fraction_compare_unit': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 2), ('probe-cells', 1)) N=91 R=91
V461 {'fraction_sub': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=89 R=169
V464 {'fraction_decompose': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=97 R=177
V466 {'mixed_add': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=114 R=1498
V469 {'mixed_sub': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=115 R=1472
V473 {'fraction_times_whole_reduced': 6} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=104 R=2274
V477 {'decimal_compare': 7} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 4)) N=123 R=123
V481 {'mixed_to_decimal': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=123 R=123
V485 {'decimal_to_mixed': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=137 R=137
V489 {'decimal_fraction_add': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=140 R=230
V491 {'kg_to_g': 6, 'km_to_m': 6, 'l_to_ml': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=120 R=120
V501 {'ft_to_in': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=78 R=305
V511 {'yd_to_ft': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=77 R=273
V516 {'lb_to_oz': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 32)) N=81 R=395
V525 {'day_to_hr': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 64), ('probe-cells', 32)) N=84 R=459
V539 {'angle_classify_special': 4} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=162 R=162
V544 {'angle_classify_range': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=149 R=149
V550 {'rect_perimeter': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=92 R=315
V13 -> V0
V18 -> V34
V18 -> V189
V18 -> V197
V18 -> V305
V18 -> V310
V18 -> V348
V18 -> V362
V18 -> V364
V18 -> V369
V18 -> V373
V18 -> V395
V18 -> V455
V18 -> V489
V21 -> V18
V27 -> V13
V27 -> V132
V27 -> V141
V27 -> V189
V27 -> V197
V27 -> V205
V27 -> V305
V27 -> V362
V27 -> V380
V27 -> V461
V27 -> V464
V30 -> V27
V34 -> V107
V34 -> V249
V34 -> V261
V34 -> V288
V34 -> V299
V34 -> V313
V34 -> V321
V34 -> V328
V34 -> V400
V34 -> V439
V34 -> V445
V34 -> V450
V34 -> V466
V34 -> V469
V34 -> V473
V34 -> V501
V34 -> V511
V34 -> V516
V34 -> V525
V34 -> V550
V98 -> V107
V98 -> V116
V98 -> V383
V98 -> V389
V98 -> V445
V98 -> V473
V132 -> V122
V141 -> V138
V195 -> V83
V195 -> V98
V195 -> V328
V195 -> V410
V195 -> V430
V195 -> V439
V195 -> V466
V195 -> V469
V197 -> V195
V328 -> V327
V364 -> V377
V364 -> V380
V364 -> V400
V364 -> V430
V369 -> V377
V369 -> V380
V369 -> V400
V369 -> V430
Weak components = [(0, 13, 18, 21, 27, 30, 34, 83, 98, 107, 116, 122, 132, 138, 141, 189, 195, 197, 205, 249, 261, 288, 299, 305, 310, 313, 321, 327, 328, 348, 362, 364, 369, 373, 377, 380, 383, 389, 395, 400, 410, 430, 439, 445, 450, 455, 461, 464, 466, 469, 473, 489, 501, 511, 516, 525, 550), (235,), (298,), (307,), (308,), (332,), (352,), (360,), (361,), (405,), (416,), (420,), (425,), (435,), (458,), (477,), (481,), (485,), (491,), (539,), (544,)]
Isolates = (235, 298, 307, 308, 332, 352, 360, 361, 405, 416, 420, 425, 435, 458, 477, 481, 485, 491, 539, 544)
```

## Scaffolding N=100 compulsory feasibility certificate

The first feasible A3 order extension gave exact objective `3418370191/7560`. Its image has 192,480 bits and `(C,D,K,Vₚ) = (5542,15,860,22)`. The schedule master independently gave the lower bound `3376490059/7560` with 2,742 variables and 13,256 constraints. The certificate passed `solver.verify()`, binary decoding, relocation, and replay of all 922 active raw inputs.

This graph has 102 vertices, 99 covers, depth eight, 21 weak components, seven isolates, and 32 proper stages. Relative to the Balanced N=120 feasibility certificate, this graph contains substantially more progressive assessments. Its own-stage covers include isolated skills such as fixed-point comparison and angle classification, and multi-stage families such as Mul and divisors. These two certificates cannot isolate the effect of any one parameter because the horizon, ceiling, and weights differ.

The whole-head merges are V0, V18, V27, V34, V83, V299, and V491, with the same family sets as in the N=120 certificate. V21, V30, V35, V302, and V492 assess subsets of those shared heads.

```text
V0 {'prime100': 101, 'prime120': 101} M4a-auto=(('ticks', 64), ('cells', 1), ('loop-trips', 0), ('probe-cells', 1)) N=41 R=41
V18 {'add': 21, 'angle_add': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=151/5 R=257
V21 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 {'angle_missing': 7, 'missing_addend': 16, 'subtract': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=469/5 R=264
V30 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V34 {'multiply': 30, 'pattern_mul': 6, 'rect_area': 6, 'times10': 15, 'times100': 15, 'times1000': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=367/5 R=739
V35 {'multiply': 5, 'pattern_mul': 1, 'times10': 8, 'times100': 8, 'times1000': 4} M4a-auto=(('ticks', 128),) N=199/5 R=128
V42 {'multiply': 1} M4a-auto=(('loop-trips', 4),) N=45 R=65
V83 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=29 R=816
V98 {'gcf': 13} M4a-auto=(('ticks', 1024), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=53/5 R=907
V101 {'gcf': 1} M4a-auto=(('loop-trips', 4),) N=67 R=273
V107 {'lcm': 13} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 256), ('probe-cells', 64)) N=36 R=2664
V116 {'reduce_fraction': 12} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 32)) N=51 R=1799
V122 {'divisors': 22} M4a-auto=(('ticks', 8192), ('cells', 32), ('loop-trips', 1024), ('probe-cells', 256)) N=642/5 R=6965
V129 {'divisors': 1} M4a-auto=(('cells', 4), ('loop-trips', 1), ('loop-trips', 2), ('probe-cells', 8)) N=50 R=71
V133 {'divisors': 11} M4a-auto=(('loop-trips', 64),) N=401/10 R=662
V138 {'primes_up_to': 17} M4a-auto=(('ticks', 2048), ('cells', 128), ('loop-trips', 128), ('probe-cells', 128)) N=212/5 R=1245
V139 {'primes_up_to': 3} M4a-auto=(('ticks', 64), ('cells', 4), ('loop-trips', 1), ('loop-trips', 2), ('probe-cells', 4)) N=44 R=62
V141 {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=31/2 R=199
V189 {'improper_to_mixed': 11} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=469/10 R=519
V190 {'improper_to_mixed': 2} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8)) N=99 R=186
V195 {'divide_remainder': 17} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=199/5 R=683
V197 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V205 {'compare': 20} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=20 R=303
V235 {'round10': 26} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=28 R=182
V239 {'round10': 5} M4a-auto=(('loop-trips', 2),) N=56 R=56
V249 {'min_to_sec': 6} M4a-auto=(('ticks', 4096), ('cells', 16), ('loop-trips', 256), ('probe-cells', 32)) N=83 R=439
V261 {'hr_to_min': 19} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=37 R=550
V288 {'m_to_cm': 16} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=38 R=189
V298 {'standard_to_expanded': 20} M4a-auto=(('ticks', 64), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=45 R=45
V299 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=79/5 R=703
V302 {'expanded_to_standard': 20, 'mixed_expression': 4} M4a-auto=(('cells', 16),) N=109 R=362
V305 {'regroup': 21} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=26 R=178
V307 {'fraction_to_decimal': 21} M4a-auto=(('ticks', 64), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=61 R=61
V308 {'decimal_to_fraction': 21} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=69 R=69
V310 {'fraction_add': 10} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=47 R=138
V313 {'fraction_times_whole': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=47 R=252
V321 {'mixed_to_improper': 9} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=53 R=412
V327 {'mixed_expr_div': 6} M4a-auto=(('ticks', 2048), ('cells', 32), ('loop-trips', 128), ('probe-cells', 64)) N=197/10 R=1184
V328 {'mixed_expr_div': 4} M4a-auto=(('ticks', 1024),) N=140 R=751
V332 {'pattern_add': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=154/5 R=155
V335 {'pattern_add': 1} M4a-auto=(('loop-trips', 1), ('probe-cells', 1)) N=92 R=92
V348 {'pattern_recognize': 8} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 8)) N=84 R=265
V352 {'digit_value': 8} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 16), ('probe-cells', 0)) N=133/10 R=133
V358 {'digit_value': 3} M4a-auto=(('loop-trips', 4),) N=71 R=71
V360 {'expand_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 16), ('loop-trips', 0), ('probe-cells', 0)) N=102 R=102
V361 {'contract_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=74 R=74
V362 {'regroup_hundreds': 6} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 8)) N=71 R=212
V364 {'round100': 9} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 4)) N=171/5 R=268
V367 {'round100': 7} M4a-auto=(('cells', 8), ('loop-trips', 4)) N=78 R=133
V369 {'round1000': 9} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 4)) N=669/10 R=240
V370 {'round1000': 2} M4a-auto=(('ticks', 128), ('cells', 8), ('probe-cells', 2)) N=63 R=124
V373 {'add_three': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 64), ('probe-cells', 16)) N=53 R=494
V377 {'estimate_add': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 8)) N=111 R=429
V380 {'estimate_sub': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=112 R=437
V383 {'is_factor': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=88/5 R=932
V384 {'is_factor': 1} M4a-auto=(('ticks', 128), ('ticks', 256), ('cells', 4), ('cells', 8), ('loop-trips', 2), ('loop-trips', 4), ('loop-trips', 8), ('probe-cells', 1), ('probe-cells', 2), ('probe-cells', 4)) N=84 R=90
V389 {'is_multiple': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=177/10 R=790
V390 {'is_multiple': 1} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 4), ('loop-trips', 8), ('probe-cells', 2), ('probe-cells', 4)) N=85 R=171
V395 {'multiples_list': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=109/2 R=491
V396 {'multiples_list': 1} M4a-auto=(('ticks', 128), ('cells', 4), ('cells', 8), ('loop-trips', 0), ('loop-trips', 1), ('loop-trips', 2), ('loop-trips', 4), ('loop-trips', 8), ('probe-cells', 1), ('probe-cells', 2)) N=75 R=75
V400 {'estimate_mul': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 128), ('probe-cells', 32)) N=62 R=960
V403 {'estimate_mul': 1} M4a-auto=(('probe-cells', 8),) N=70 R=422
V405 {'trailing_zero_form': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 0)) N=377/10 R=161
V407 {'trailing_zero_form': 1} M4a-auto=(('cells', 4),) N=89 R=89
V410 {'remainder_only': 7} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=58 R=562
V416 {'div_by_10': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=529/10 R=106
V417 {'div_by_10': 1} M4a-auto=(('ticks', 64),) N=61 R=61
V420 {'div_by_100': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=479/10 R=101
V421 {'div_by_100': 1} M4a-auto=(('ticks', 64),) N=63 R=63
V425 {'div_by_1000': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 4), ('probe-cells', 0)) N=42 R=96
V426 {'div_by_1000': 1} M4a-auto=(('ticks', 64),) N=64 R=64
V430 {'estimate_div': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=98 R=828
V435 {'is_improper': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 2)) N=93 R=93
V439 {'scale_equivalent_fraction': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=88 R=576
V445 {'least_common_denominator': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=70 R=1089
V450 {'fraction_compare': 8} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=107 R=715
V455 {'fraction_compare_half': 8} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=104 R=184
V458 {'fraction_compare_unit': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 2), ('probe-cells', 1)) N=91 R=91
V461 {'fraction_sub': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=89 R=169
V464 {'fraction_decompose': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=97 R=177
V466 {'mixed_add': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=114 R=1498
V469 {'mixed_sub': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=115 R=1472
V473 {'fraction_times_whole_reduced': 6} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=104 R=2274
V477 {'decimal_compare': 7} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 4)) N=501/10 R=123
V480 {'decimal_compare': 1} M4a-auto=(('probe-cells', 0),) N=85 R=85
V481 {'mixed_to_decimal': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=231/10 R=123
V483 {'mixed_to_decimal': 2} M4a-auto=(('loop-trips', 1),) N=102 R=102
V485 {'decimal_to_mixed': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=239/10 R=137
V487 {'decimal_to_mixed': 2} M4a-auto=(('loop-trips', 1), ('loop-trips', 2)) N=112 R=112
V489 {'decimal_fraction_add': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=140 R=230
V491 {'kg_to_g': 6, 'km_to_m': 6, 'l_to_ml': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=417/10 R=120
V492 {'kg_to_g': 1, 'km_to_m': 1, 'l_to_ml': 1} M4a-auto=(('cells', 1), ('cells', 2)) N=86 R=86
V501 {'ft_to_in': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=78 R=305
V511 {'yd_to_ft': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=77 R=273
V516 {'lb_to_oz': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 32)) N=81 R=395
V525 {'day_to_hr': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 64), ('probe-cells', 32)) N=84 R=459
V539 {'angle_classify_special': 4} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=567/10 R=162
V541 {'angle_classify_special': 1} M4a-auto=(('loop-trips', 1), ('loop-trips', 2), ('probe-cells', 0)) N=100 R=100
V544 {'angle_classify_range': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=164/5 R=149
V545 {'angle_classify_range': 4} M4a-auto=(('ticks', 128),) N=120 R=120
V550 {'rect_perimeter': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=92 R=315
V0 -> V139
V18 -> V42
V18 -> V190
V18 -> V197
V18 -> V305
V18 -> V310
V18 -> V348
V18 -> V362
V18 -> V367
V18 -> V369
V18 -> V373
V18 -> V395
V18 -> V455
V18 -> V489
V21 -> V18
V21 -> V370
V27 -> V129
V27 -> V139
V27 -> V190
V27 -> V197
V27 -> V205
V27 -> V305
V27 -> V362
V27 -> V380
V27 -> V461
V27 -> V464
V30 -> V27
V34 -> V107
V34 -> V249
V34 -> V261
V34 -> V288
V34 -> V302
V34 -> V313
V34 -> V321
V34 -> V328
V34 -> V403
V34 -> V439
V34 -> V445
V34 -> V450
V34 -> V466
V34 -> V469
V34 -> V473
V34 -> V501
V34 -> V511
V34 -> V516
V34 -> V525
V34 -> V550
V35 -> V34
V42 -> V35
V98 -> V107
V98 -> V116
V98 -> V384
V98 -> V390
V98 -> V445
V98 -> V473
V101 -> V98
V129 -> V133
V133 -> V122
V139 -> V141
V141 -> V138
V190 -> V189
V195 -> V83
V195 -> V101
V195 -> V328
V195 -> V410
V195 -> V430
V195 -> V439
V195 -> V466
V195 -> V469
V197 -> V195
V239 -> V235
V302 -> V299
V328 -> V327
V335 -> V332
V358 -> V352
V364 -> V377
V364 -> V380
V364 -> V403
V364 -> V430
V367 -> V364
V369 -> V377
V369 -> V380
V369 -> V400
V369 -> V430
V370 -> V369
V384 -> V383
V390 -> V389
V396 -> V395
V403 -> V400
V407 -> V405
V417 -> V416
V421 -> V420
V426 -> V425
V480 -> V477
V483 -> V481
V487 -> V485
V492 -> V491
V541 -> V539
V545 -> V544
Weak components = [(0, 18, 21, 27, 30, 34, 35, 42, 83, 98, 101, 107, 116, 122, 129, 133, 138, 139, 141, 189, 190, 195, 197, 205, 249, 261, 288, 299, 302, 305, 310, 313, 321, 327, 328, 348, 362, 364, 367, 369, 370, 373, 377, 380, 383, 384, 389, 390, 395, 396, 400, 403, 410, 430, 439, 445, 450, 455, 461, 464, 466, 469, 473, 489, 501, 511, 516, 525, 550), (235, 239), (298,), (307,), (308,), (332, 335), (352, 358), (360,), (361,), (405, 407), (416, 417), (420, 421), (425, 426), (435,), (458,), (477, 480), (481, 483), (485, 487), (491, 492), (539, 541), (544, 545)]
Isolates = (298, 307, 308, 360, 361, 435, 458)
```

## Balanced and high-exposure N=100 compulsory feasibility certificates

The first verified feasibility certificates for these two regimes have identical reported vertices, covers, and components. Each has 76 vertices, 72 covers, depth six, 21 weak components, 20 isolates, and six proper stages. Each image has 192,480 bits and `(C,D,K,Vₚ) = (5542,15,860,22)`. The Balanced objective is `4036554667/7560` and the high-exposure objective is `577667879/945`. The differing objectives reflect differing use weights. These feasible results do not settle whether an optimal high-exposure installation would buy additional guards. Both certificates passed independent verification and full image replay.

The whole-head merges are V0, V18, V27, V34, V83, V299, and V491, with the same family sets as in the N=120 certificate.

```text
V0 {'prime100': 101, 'prime120': 101} M4a-auto=(('ticks', 64), ('cells', 1), ('loop-trips', 0), ('probe-cells', 1)) N=41 R=41
V18 {'add': 21, 'angle_add': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=151/5 R=257
V21 {'add': 5, 'angle_add': 2} M4a-auto=(('cells', 4), ('loop-trips', 4)) N=76 R=76
V27 {'angle_missing': 7, 'missing_addend': 16, 'subtract': 16} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=469/5 R=264
V30 {'missing_addend': 4, 'subtract': 4} M4a-auto=(('cells', 4), ('loop-trips', 4), ('probe-cells', 2)) N=81 R=81
V34 {'multiply': 30, 'pattern_mul': 6, 'rect_area': 6, 'times10': 15, 'times100': 15, 'times1000': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=167 R=739
V83 {'exact_divide': 13, 'multiplicative_comparison': 13} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 64)) N=29 R=816
V98 {'gcf': 13} M4a-auto=(('ticks', 1024), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=88 R=907
V107 {'lcm': 13} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 256), ('probe-cells', 64)) N=36 R=2664
V116 {'reduce_fraction': 12} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 32)) N=51 R=1799
V122 {'divisors': 22} M4a-auto=(('ticks', 8192), ('cells', 32), ('loop-trips', 1024), ('probe-cells', 256)) N=159 R=6965
V132 {'divisors': 3} M4a-auto=(('loop-trips', 8), ('probe-cells', 16)) N=73 R=154
V138 {'primes_up_to': 17} M4a-auto=(('ticks', 2048), ('cells', 128), ('loop-trips', 128), ('probe-cells', 128)) N=212/5 R=1245
V141 {'primes_up_to': 7} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16)) N=92 R=199
V189 {'improper_to_mixed': 11} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=181 R=519
V195 {'divide_remainder': 17} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=199/5 R=683
V197 {'divide_remainder': 6} M4a-auto=(('ticks', 256), ('loop-trips', 4), ('loop-trips', 8)) N=88 R=223
V205 {'compare': 20} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 8)) N=20 R=303
V235 {'round10': 26} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=182 R=182
V249 {'min_to_sec': 6} M4a-auto=(('ticks', 4096), ('cells', 16), ('loop-trips', 256), ('probe-cells', 32)) N=83 R=439
V261 {'hr_to_min': 19} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=37 R=550
V288 {'m_to_cm': 16} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=38 R=189
V298 {'standard_to_expanded': 20} M4a-auto=(('ticks', 64), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=45 R=45
V299 {'expanded_to_standard': 20, 'mixed_expression': 9} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=158 R=703
V305 {'regroup': 21} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 8)) N=26 R=178
V307 {'fraction_to_decimal': 21} M4a-auto=(('ticks', 64), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=61 R=61
V308 {'decimal_to_fraction': 21} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 0), ('probe-cells', 0)) N=69 R=69
V310 {'fraction_add': 10} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=47 R=138
V313 {'fraction_times_whole': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=47 R=252
V321 {'mixed_to_improper': 9} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=53 R=412
V327 {'mixed_expr_div': 6} M4a-auto=(('ticks', 2048), ('cells', 32), ('loop-trips', 128), ('probe-cells', 64)) N=197/10 R=1184
V328 {'mixed_expr_div': 4} M4a-auto=(('ticks', 1024),) N=140 R=751
V332 {'pattern_add': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=155 R=155
V348 {'pattern_recognize': 8} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 8)) N=84 R=265
V352 {'digit_value': 8} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 16), ('probe-cells', 0)) N=133 R=133
V360 {'expand_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 16), ('loop-trips', 0), ('probe-cells', 0)) N=102 R=102
V361 {'contract_3digit': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 0), ('probe-cells', 0)) N=74 R=74
V362 {'regroup_hundreds': 6} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 8)) N=71 R=212
V364 {'round100': 9} M4a-auto=(('ticks', 512), ('cells', 32), ('loop-trips', 32), ('probe-cells', 4)) N=126 R=268
V369 {'round1000': 9} M4a-auto=(('ticks', 256), ('cells', 32), ('loop-trips', 16), ('probe-cells', 4)) N=120 R=240
V373 {'add_three': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 64), ('probe-cells', 16)) N=53 R=494
V377 {'estimate_add': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 8)) N=111 R=429
V380 {'estimate_sub': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=112 R=437
V383 {'is_factor': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=104 R=932
V389 {'is_multiple': 8} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=105 R=790
V395 {'multiples_list': 6} M4a-auto=(('ticks', 512), ('cells', 64), ('loop-trips', 32), ('probe-cells', 16)) N=140 R=491
V400 {'estimate_mul': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 128), ('probe-cells', 32)) N=116 R=960
V405 {'trailing_zero_form': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 0)) N=161 R=161
V410 {'remainder_only': 7} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 32), ('probe-cells', 32)) N=58 R=562
V416 {'div_by_10': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=106 R=106
V420 {'div_by_100': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=101 R=101
V425 {'div_by_1000': 6} M4a-auto=(('ticks', 128), ('cells', 4), ('loop-trips', 4), ('probe-cells', 0)) N=96 R=96
V430 {'estimate_div': 6} M4a-auto=(('ticks', 1024), ('cells', 32), ('loop-trips', 64), ('probe-cells', 32)) N=98 R=828
V435 {'is_improper': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 2)) N=93 R=93
V439 {'scale_equivalent_fraction': 6} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=88 R=576
V445 {'least_common_denominator': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 64), ('probe-cells', 32)) N=70 R=1089
V450 {'fraction_compare': 8} M4a-auto=(('ticks', 1024), ('cells', 16), ('loop-trips', 64), ('probe-cells', 32)) N=107 R=715
V455 {'fraction_compare_half': 8} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=104 R=184
V458 {'fraction_compare_unit': 6} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 2), ('probe-cells', 1)) N=91 R=91
V461 {'fraction_sub': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=89 R=169
V464 {'fraction_decompose': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 8), ('probe-cells', 4)) N=97 R=177
V466 {'mixed_add': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=114 R=1498
V469 {'mixed_sub': 6} M4a-auto=(('ticks', 2048), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=115 R=1472
V473 {'fraction_times_whole_reduced': 6} M4a-auto=(('ticks', 4096), ('cells', 64), ('loop-trips', 128), ('probe-cells', 64)) N=104 R=2274
V477 {'decimal_compare': 7} M4a-auto=(('ticks', 128), ('cells', 1), ('loop-trips', 4), ('probe-cells', 4)) N=123 R=123
V481 {'mixed_to_decimal': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=123 R=123
V485 {'decimal_to_mixed': 6} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 0)) N=137 R=137
V489 {'decimal_fraction_add': 6} M4a-auto=(('ticks', 256), ('cells', 16), ('loop-trips', 16), ('probe-cells', 4)) N=140 R=230
V491 {'kg_to_g': 6, 'km_to_m': 6, 'l_to_ml': 6} M4a-auto=(('ticks', 128), ('cells', 8), ('loop-trips', 4), ('probe-cells', 0)) N=120 R=120
V501 {'ft_to_in': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=78 R=305
V511 {'yd_to_ft': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 16)) N=77 R=273
V516 {'lb_to_oz': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 32), ('probe-cells', 32)) N=81 R=395
V525 {'day_to_hr': 6} M4a-auto=(('ticks', 512), ('cells', 8), ('loop-trips', 64), ('probe-cells', 32)) N=84 R=459
V539 {'angle_classify_special': 4} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=162 R=162
V544 {'angle_classify_range': 12} M4a-auto=(('ticks', 256), ('cells', 8), ('loop-trips', 8), ('probe-cells', 4)) N=149 R=149
V550 {'rect_perimeter': 6} M4a-auto=(('ticks', 512), ('cells', 16), ('loop-trips', 32), ('probe-cells', 16)) N=92 R=315
V0 -> V141
V18 -> V34
V18 -> V189
V18 -> V197
V18 -> V305
V18 -> V310
V18 -> V348
V18 -> V362
V18 -> V364
V18 -> V369
V18 -> V373
V18 -> V395
V18 -> V455
V18 -> V489
V21 -> V18
V27 -> V132
V27 -> V141
V27 -> V189
V27 -> V197
V27 -> V205
V27 -> V305
V27 -> V362
V27 -> V380
V27 -> V461
V27 -> V464
V30 -> V27
V34 -> V107
V34 -> V249
V34 -> V261
V34 -> V288
V34 -> V299
V34 -> V313
V34 -> V321
V34 -> V328
V34 -> V400
V34 -> V439
V34 -> V445
V34 -> V450
V34 -> V466
V34 -> V469
V34 -> V473
V34 -> V501
V34 -> V511
V34 -> V516
V34 -> V525
V34 -> V550
V98 -> V107
V98 -> V116
V98 -> V383
V98 -> V389
V98 -> V445
V98 -> V473
V132 -> V122
V141 -> V138
V195 -> V83
V195 -> V98
V195 -> V328
V195 -> V410
V195 -> V430
V195 -> V439
V195 -> V466
V195 -> V469
V197 -> V195
V328 -> V327
V364 -> V377
V364 -> V380
V364 -> V400
V364 -> V430
V369 -> V377
V369 -> V380
V369 -> V400
V369 -> V430
Weak components = [(0, 18, 21, 27, 30, 34, 83, 98, 107, 116, 122, 132, 138, 141, 189, 195, 197, 205, 249, 261, 288, 299, 305, 310, 313, 321, 327, 328, 348, 362, 364, 369, 373, 377, 380, 383, 389, 395, 400, 410, 430, 439, 445, 450, 455, 461, 464, 466, 469, 473, 489, 501, 511, 516, 525, 550), (235,), (298,), (307,), (308,), (332,), (352,), (360,), (361,), (405,), (416,), (420,), (425,), (435,), (458,), (477,), (481,), (485,), (491,), (539,), (544,)]
Isolates = (235, 298, 307, 308, 332, 352, 360, 361, 405, 416, 420, 425, 435, 458, 477, 481, 485, 491, 539, 544)
```
