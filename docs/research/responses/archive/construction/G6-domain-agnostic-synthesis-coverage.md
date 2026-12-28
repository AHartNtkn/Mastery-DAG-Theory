# G6 · What broadens coverage and gives isolated skills something to call?

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft comparative evidence for [G6](../briefs/G6-domain-agnostic-synthesis-coverage.md).** The combined search passed **71/93** on [G3](G3-apex-grade4-vs-math-academy.md). Two gains failed fresh challenges. I credit **69/93**, a gain of eleven, and **9/9** symbolic controls. Word operations added five, sequence generation three and wider search three. Only DecimalHundredths gained a checked calling alternative among [G4’s seven](G4-reuse-duplication-and-identity.md). These are available programs. [G5](G5-acquisition-load-and-granularity.md) shows why lesson cost and actual prerequisites still require a separate decision.

## Comparable measurements

| Search | G3 pass /93 | After challenges /93 | Newly calling /7 | Control /9 | Seconds G3 + control | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|
| G1 | 58 | 58 | 0 | 3 | 256.771 + 0.497 | 339.2 |
| S0 | 63 | 61 | 1 | 3 | 285.897 + 0.544 | 375.9 |
| S0+S1 | 68 | 66 | 1 | 7 | 286.146 + 0.591 | 375.9 |
| S0+S2 | 66 | 64 | 1 | 4 | 286.477 + 0.586 | 375.9 |
| S0+S3 | 63 | 61 | 1 | 4 | 293.544 + 0.621 | 414.9 |
| S0+S1+S2+S3 | 71 | 69 | 1 | 9 | 294.373 + 0.710 | 414.9 |

I measured shared phases once and summed the included wall times. Peak is the maximum process high-water mark through the included phases. S3 ran last with warm caches. The timings share earlier work across designs. Each extension independently uses the same frozen library. Combined means union of candidates, with no further search composing extensions with each other. Timing includes synthesis, linking and checked grading. It excludes corpus setup, diagnostics and DAG optimization. Hard address-space ceiling 1,800 MiB.

I rebuilt [the full runner’s requests](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_full.py) from scratch. The 93 families share 89 interfaces, 15,560 canonical fitting prompts and 5,091 unseen prompts. All 818 passing programs reproduced the per-family G3 counts. I checked disjointness after canonical numbering per interface. The [G1 §3](G1-universal-non-template-synthesis.md) gate links each candidate and its exact dependencies, checks relocation, then uses the production checked interpreter and original acceptance laws on every fit and unseen prompt for each pass. A single rejection disqualifies the program. Only fitting certificates feed search. Coverage asks whether **any** frozen candidate passes. No claim about picking a winner before grading, independent holdout across different skills, or correctness over an infinite domain.

## What changed in search

* **S0** keeps the [existing expression compiler](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/synthesis/expressions.py). G1 submits expressions without a callable evaluator. I matched fitted bytecode to expression trees and exposed 15 additional flat one- or two-input skills alongside the 14 primary skills. IsFactor and IsMultiple each learned to call the other’s earlier body with swapped inputs. The two alternatives are separate acyclic programs. Exposure can also fail when the called skill accepts too few inputs.
* For problems without a fitted unconditional calling solution, S0 adds a full-fitting-column search. It keeps distinct observed vectors including literal-bearing intermediates, pairs equal unary transforms, and tries nested calls with a fresh field. At depth three it can reuse the inner result or the fresh field with their parent and call any binary skill. Both arms of an equality test can compute values, regardless of output count. S0 tests one expression up to twice. It requires two examples per leaf. The search still bounds shapes, keeps one representative per vector and tests up to 12 distinct dependency sets. Above 128 rows the extra search limits binary outer and literal calls to scans and stops at depth two. G1 still runs in full.
* **S1** searches nonempty word spans, first occurrences of common internal symbols, fixed offsets from either end, trailing runs and cuts or padding by another word’s length minus one. It joins spans directly or around an inferred symbol and can repeat a symbol over a span. Fields can be assembled separately.
* **S2** infers list links, direction, seed, count and step from fitting graphs. A single ordinal symbol plus a fitted offset of −1, 0 or 1 drives a paid 16-position predecessor table. It tests identity or a binary skill in either order, optionally selected by a varying symbol. Recognition tests adjacent transitions and inverse calls on fixed-length lists.
* **S3** additionally mixes predicates down a tree of depth at most four. It ranks distinct splits by the total majority count of the two children, keeps 24 and searches for supported leaves, including computed ones. This adds a real eight-way classifier on the control. It adds no Grade 4 family.

## Mechanical audit and recovered programs

Of 35 misses, **27 produced no candidate for verification**, **three failed fitting** and **five fitted but failed transfer**. Across all 42 audited families eight had no expression output fields. For the other 34 I replayed every expression round, checking ordered library identities and scan tables against the full run. The largest intermediate list before the global 384 cut was 326. Earlier filters (sampled equivalence, 48 per skill and structural restrictions) still matter. The evidence identifies where these finite searches stop. It cannot establish impossibility in a larger grammar.

### Three regressions before transfer

The reservation branch in [requests()](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_full.py) takes every fourth fitting row at offset two and sets the call law to the narrow family check. [The original loader](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_31.py) also accepts wider G1 witnesses. The root can accept their answers while [Family.accepts](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py) rejects **every** answer on those inputs. The outer invocation must satisfy both. This is enough to make all three impossible on unchanged G3.

| Family | Ineligible fit / actual | Ineligible unseen / actual | G3 fitting rejections | G1 / G3 / eligible split verified programs in diagnostic |
|---|---:|---:|---:|---:|
| regroup | 112/180 | 38/60 | 12 | 6 / 0 / 6 |
| standard_to_expanded | 150/218 | 50/72 | 9 | 1 / 0 / 3 |
| expanded_to_standard | 150/218 | 50/72 | 15 | 1 / 0 / 2 |

G3’s reported 68 fitting examples each count eligible rows only. In a separate five-skill run with addition and subtraction, restricting both sides to eligible rows preserved disjointness and recovered all three. Keeping every row and applying the request’s root law uniformly instead gave 6, 9 and 11. Neither changed experiment earns headline credit. The original forward fold, reverse tree evaluation and regrouping calls were generated even on G3.

### Eleven gains that survived

Each row gives one exact checked program in readable notation. Constants below describe learned outputs. No task name, arithmetic constant or preferred program enters the search.

| First gain | G1 stopping point | Discovered computation |
|---|---|---|
| S0 · RectSideFromPerimeter | G1 discards literal-bearing intermediates before composing. | For perimeter p and side y, subtract y from the factor taking 2 to p. |
| S0 · SimplifiedFractionProduct | Neither field matched. The last call needs a non-scan at depth three and child depths 2+1 for the numerator. | For n/d and k, form t = multiply(n,k), h = gcf(t,d). Return the quotient fields of divide_remainder(t,h) and divide_remainder(d,h). |
| S0 · PatternRecognize | Ten final-round conditions matched the operation, none returned the step. | On a,b,c,d, if the quotient of c by b is 1, return (28, missing_addend(a,b)), else (29, multiplicative_comparison(a,b)). S2 independently found the test b + (b−a) = c with outputs (28,b−a) and (29,quotient(b,a)). |
| S1 · StripTrailingZeros | Neither field matched. Three fitting rows per field lacked any supported S0 arm. | Split off the maximal terminal run of 0. Return the prefix and 1 followed by the run. |
| S1 · MixedToDecimal | Two fixed graph splits fitted, both fixed the only two-symbol whole to 16. | On (w,n,d) join w to n padded on the left with 0 to length len(d)−1, inserting symbol 15. |
| S1 · FractionToDecimalFull | Two fitted graph splits made the same 16 assumption. | Insert 15 into the numerator immediately before its last len(d)−1 symbols. |
| S1 · DecimalToMixed | One fitted graph split used initial 1 to identify the longer whole. | Split at 15 into u,v. Return u, v trimmed of leading 0s keeping one symbol minimum, and 1 followed by len(v) zeros. |
| S1 · DecimalToFractionFull | Same failed initial-symbol test in its one fitted body. | Return the concatenation uv and 1 followed by len(v) zeros. |
| S2 · ListMultiples | Nine fitting output shapes, no flat fields or fitting structural generator. | Start at n, emit k terms, adding n between terms. |
| S2 · RepeatedAddition | Six shapes, same gate. | Emit k fresh copies of n by the identity step. |
| S2 · RepeatedSubtraction | Nine shapes, same gate. | Start at learned 0, emit k+1 terms adding n, prepending each term. |

### Two split passes rejected as shortcuts

* **EstimateProduct** had only three fitting answers. G1 could not put the computed product in an arm. S0 found “if position = 1 multiply the two round10 results, else 0”. All 16 hundreds fits and nine hundreds holdouts were zero. Even full-column equivalence merges the hundreds computation with a constant here. All seven passing bodies failed the challenge at (192,56,2), whose answer is 20,000.
* **FractionOfTurn** had eleven fitting answers and no G1 field match. One S0 program returns n times the remainder of d by 9 if d is divisible by 4, else 4n. This works on denominators 60, 90 and 120. All three passing bodies failed on 24/240, whose answer is 36. This probes beyond the three denominators of the finite benchmark.

### The other 19 misses

For each design the complete failure set is the three regressions plus the following 19, plus every gain whose first extension is absent. The challenge-adjusted count also excludes both shortcuts. An **uncovered** row below means no candidate arm in the expanded pool agrees there and on at least one other fitting row. Zero uncovered rows still requires a realizable partition.

| Family | Observed obstruction |
|---|---|
| EstimateSumAtPlace | Four fitting answers disable G1’s library split. All seven S0 fits failed on transfer at EstimateAdd(24,7), outside its finite call domain. The hundreds fit also contains only zero. |
| EstimateDifference | Three answers allow the G1 split, but arms lack the rounded difference. Eight S0 fits failed transfer. The hundreds arm returns zero on (52,7,2) instead of 100. |
| EstimateQuotient | 23 answers. S0 found the intended two rounded divisions. Six candidates hit Round100(297) → 300 outside its accepted rows and one failed a missing-addend call. S3 also exceeded local storage on one proposal. |
| DigitAtPlace, RoundAtPlace | 18 and 12 distinct answers. Respectively 13/21 and 3/15 rows uncovered. S1’s fixed offsets and length cuts cannot use the value of the position word as a moving index. |
| BorrowAcrossPlaces | Twelve output shapes, no flat goal. No count and stationary step matched the two position-dependent edits. |
| WideExpand | Four shapes. Inputs reach seven symbols beyond G1’s three-symbol orbit search. No two-symbol fold witness or S2 count matched. |
| WideContract | Only three common item paths. One repeated constructor and depth up to seven fail the tree search. Two of five rows uncovered. |
| SplitFraction | Nested pair of fractions has no flat output fields. No structural candidate, and the sequence and span searches do not construct this nested pair. |
| MixedSubtract | G1 matched only the denominator. S3 found 0, 3, 2 expressions for whole, numerator and denominator. No guard tree assembled the borrow-adjusted whole. |
| PatternGenerate | No flat goal across 24 shapes. S2 inferred both steps. Twelve bodies failed fitting calls. Four reached the held multiplication 19,765,032 × 7 in either order. The result 138,355,224 is correct but the operand exceeds 9,999,999. |
| DecimalSum | 134/134 rows uncovered. S1 can cut and join spans but cannot add aligned fields and carry. |
| DecimalOrder | No intermediate survived G1’s final first depth. All rows separately coverable, no tree fits. DecimalCompare’s wider law requires both words to start with 0 and the point. |
| UnitKind, UnitConversion | Three of 11 and 40 of 129 rows uncovered. UnitKind holds out entire symbols. The public tokens supply no conversion ratios. |
| AngleType | Three fitting classes, no fitting tree. Four other answer labels occur only at unseen boundaries 0, 90, 180 and 360. |
| TriangleByAngle | Four G1 fits used the quotient of third by first. All failed transfer. Five S0 fitting rejections and four transfer failures, including assigning the right-angle label to (100,22,58). |
| TriangleBySide | Four classes disable G1 library splits. All 64 rows individually coverable, no supported depth-four partition among the selected tests. |
| QuadrilateralType | Seven classes. Six singleton labels leave six of twelve fitting rows uncovered. The second coordinate changes from {0,4} to {1,2}. |

## Why the seven lacked calls

G1’s standalone builders do not invoke a library skill. These measurements explain why the expression search supplied no alternative. Final-round counts below are retained first- and second-depth intermediates before the global cut.

| Isolate | Mechanical evidence |
|---|---|
| fraction_to_decimal, decimal_to_fraction | One fixed graph split each. 20/274 and 1/0 intermediates, no complete field solution. S1 gives standalone alternatives. |
| DecimalCompare | One passing scan. Excluding itself left 0/0 intermediates. S3 found no complete partition. |
| DigitValue | One two-word selector. 20/282 intermediates, no matching expression, 67 uncovered rows in the wider pool. |
| Round100 | Two standalone scans. 4/25 intermediates, no matching expression, 155 uncovered rows. |
| FractionAsQuotient | Both fields are projections. G1 forces direct copies even with 53 and 55 call-shaped matches before pruning. S0 also found only copies after excluding unchanged-argument results. |
| DecimalHundredths | Round zero could append a symbol conditionally. Later rounds had two final-round denominator call matches but no numerator. S0 computed both arms. |

One checked DecimalHundredths body tests Round100(d) = 0 separately for both fields. If true it returns (multiply(n,d), multiply(d,d)), otherwise (n,d). The eight fitting prompts executed 16 rounding and eight multiplication calls directly from this body. Six unseen prompts executed 12 and six. This proves reuse, with no claim that rounding is the natural prerequisite.

## Controls, stress and reproduction

An independent library uses three letters, a pairwise recoloring, a first-letter color test, records separated by a symbol, linked lists and an eight-label classification of triples. G1 passed recoloring, color and next-term prediction. S1 added fields, swap, join and last symbol. S2 generated ribbons by repeatedly calling recoloring, transferring from counts 2–4 to 5–6. S3 called color on each of three independent words and branched to eight labels. The control uses 930 fitting and 1,408 unseen prompts. Record fields grow from lengths one and two to three. Equal-width and recurrence constraints remain tied.

I substituted a wrong expected answer on one held prompt per distinct passing extension body and per baseline control winner. All 61 Grade 4 and ten control checks rejected it after fitting. Two further swap tests each transferred from 36 pairs to 576 with new letters and lengths, then rejected rotated held answers. Crossing the original fitting and unseen generator axes produced 249 fresh simplified products, 66 cases per full word conversion, 34 each for recognition and estimated products, 21 per sequence generator and 17 for perimeter recovery. All passed. The grids yielded no fresh trailing-run or turn examples. Scaling operands or denominators separately exposed the two shortcuts above. The tests falsify specific shortcuts. They cannot rule out all overfitting.

From repository revision `24146cf`, Python 3.11.0rc1, use the temporary files in this workspace. The files are ephemeral. Names in diagnostic scripts select measurements only. The proposers receive fitting graphs and fitted skills.

```sh
export PYTHONPATH="$PWD/src:$PWD/scripts:$PWD" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
ulimit -v 1843200
D=/tmp/g6
python -Bu "$D/base.py" grade > "$D/base.log"
python -Bu "$D/base.py" control > "$D/control.log"
python -Bu "$D/study.py" grade > "$D/g.log"
python -Bu "$D/study.py" control > "$D/c.log"
for f in validate audit_struct audit_expr audit_labels audit_verify audit_fail audit_calls audit_stress cross test_words
do
  python -Bu "$D/$f.py" > "$D/$f.log"
done
python -Bu "$D/audit_gaps.py" grade > "$D/gaps.log"
```

`base.py` records the production proposals and replay outcomes. `lib.py`, `search.py`, `words.py` and `seq.py` implement the experiments. `audit_stress.py` reconstructs the membership and timing table from the saved phase results. `audit_fail.py` repeats rejections with the first rejecting skill visible.
