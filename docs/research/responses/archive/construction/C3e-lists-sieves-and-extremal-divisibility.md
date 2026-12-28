**Tentative baseline (audited by orchestrator · Revision 1) · Baseline 569be6d**

# C3e. Learning when to stop and which words to keep

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[Brief](../briefs/C3e-lists-sieves-and-extremal-divisibility.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [C3a](C3-finite-slice-skill-discovery.md) · [C3b](C3b-compositional-skill-discovery.md) · [C3c](C3c-structured-and-unary-discovery.md) · [C3d](C3d-division-and-inverse-product.md)

Fit stopping, selection and routing against whole answers. Through 100, marking costs 102 extra cells
and 3,149 extra ticks on the largest batch but saves 608 library bits. Both methods fit C2.

## 1. Evidence and contract

Assume C1 provenance, effective finite slices, canonical successor words and effective acquisition of solved rows.
For fixed records and finite ordered lists give the fitter public field paths, solved spellings,
a finite alphabet, the codec and typed partial operations from frozen preparations. Require a certificate
for every extension of their support. Neither operation names nor intermediate labels enter the search.
Only offline preparation, row production and certification use the subject interpretation.

Use the [Grade 4 signatures](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py). Each root bears the printed tag.
Fields use slots 0 and 1, successor uses 2. Each character has its own occurrence in printed order.
Tag and paths recover the template including punctuation. No length, padding or scratch is given.
Check exact constructor slots, canonical words, termination and disjoint occurrences throughout the submitted tree.
Fraction is 36 with numerator and positive denominator. Lists use 38(head,tail) and nullary 39.
The benchmark requires **strictly increasing** enumeration, stronger than C1's general order freedom.

| Tag | Public input | Required output |
| --- | --- | --- |
| 49 GCF | $1\le x,y\le100$ | greatest positive common divisor |
| 50 LCM | same | least positive common multiple, at most $xy$ |
| 57 Reduce | one Fraction $(x,y)$, $0\le x\le1000$, $1\le y\le1000$ | equal Fraction with coprime fields and denominator at most $y$ |
| 48 Div | $1\le h\le100$ | all positive divisors of $h$ |
| 47 PrimeUpTo | $0\le h\le100$ | all primes in $[1,h]$ together |

Use C2 §4. Charge all 16 data registers plus PC, two instruction words and probe latch.
Start from the public root in register 0, otherwise null, blank paper and a fresh clock.
Count detached cells, every branch, failed attempt, guard, transfer and Stop. Enforce $(20,192,20000,32768)$
globally and $(20,192,10000,16384)$ per skill including nested work. Check tags before using slice invariants.

Freeze the maps specified by the earlier certificates. Reconstitute their entries in the chosen alphabet.
C3a's $F_c(a,b)=(u,c')$ satisfies $a+b+c=u+10c'$ and $I_c(b,a)$ satisfies $a-b-c=u-10c'$.
The learned codec pads on the left with the symbol for zero. C3b's suffix map shortens a path by one
action, fixing the empty ID. Its Mul fold inserts the blank on the right between paths.
C3d's printed prefix fold appends the arriving letter to the residual and a blank to the count,
then advances by $I$ and $F$ until subtraction fails. ExactDiv exposes the count on exact inputs.
Use internal argument order dividend, divisor even though public tag 51 prints the divisor first.

## 2. Search on two live words

For a two-field row start with its printed pair $s$. Choose a test slot $i$, singleton letter $d$,
return slot $j$, prepared binary output projection $p$ and source slots $k,l$ independently.
If $s_i=(d)$ return $s_j$. Otherwise replace $s$ simultaneously by
$$
(s_1,\ p(s_k,s_l)),\qquad i,j,k,l\in\{0,1\}.
$$
Reject an undefined application, oversized word or repeated nonterminal pair. For a box of $B$ words
this takes at most $B^2$ updates per row and candidate. The seen set is offline. Accept only whole-column
agreement, then require a termination and effect proof or exhaustive bounded certification for deployment.

Fit on $[1,6]^2$ using width two, the two column directions, product, both division outputs and exact quotient.
Of $16\cdot10\cdot6=960$ candidates one survives. Return the first word if the second is the blank singleton,
otherwise update using DivRem's second output on $(0,1)$. Thus $(48,18)$ visits $(18,12),(12,6),(6,0)$.

**Certificate.** With live $(u,v)$ and $v>0$, the pair contract gives $u=qv+r$ with $0\le r<v$.
A positive integer divides both old fields iff it divides both new ones, by subtraction and addition of $qv$.
The second value strictly decreases. From any nonnegative pair other than $(0,0)$ the last pair is $(g,0)$
with $g>0$, whose common divisors are exactly the divisors of $g$. This proves maximality and licenses
the new skill also at $(0,y)$ for $y>0$. There the very first update gives $(y,0)$.

## 3. Reuse the discovered column

Take C3c whole-column search with two initial sources, no literals and at most three calls. In preparation order
use the new binary skill, exact quotient and product. For every plan try all ordered pairs of available indices
including repeats, lexicographically. Append a result column only if defined everywhere and new within the plan.
Test joint output by routing each target column to its first equal source. Finish the first successful depth,
then take the first hit. At depth $m$ there are at most $\prod_{i<m}3(2+i)^2$ plans before pruning.

Use the same rectangle except reserve $(4,6)$ for LCM. For Reduce use the full rectangle plus $(0,1..6)$.
All benchmark seeds and tests for these three tasks are outside their respective fits.

| Target | Rows | Retained plans at depths 0, 1, 2, 3 | Hits at 3 | First plan after $g=\mathrm{GCF}(x,y)$ |
| --- | ---: | --- | ---: | --- |
| LCM | 35 | 1, 8, 94, 1758 | 16 | $a=\mathrm{ExactDiv}(x,g)$, return $\mathrm{Mul}(y,a)$ |
| Reduce | 42 | 1, 7, 79, 1453 | 4 | same $a$, return $(a,\mathrm{ExactDiv}(y,g))$ |

**Certificate.** Put $x=ga,y=gb$. Both divisions are exact and $\gcd(a,b)=1$, since any common
factor above one would enlarge $g$. For positive inputs $ya$ is common and every common multiple $yk$ satisfies
$a\mid bk$, hence $a\mid k$ by coprimality. This proves leastness and $ya\le xy$.
The reduced pair satisfies $ay=bx$, $1\le b\le y$ and coprimality. At $x=0$ it is $(0,1)$.

## 4. Learn an enumeration and its selection together

For one input word $h$ start at $x=h$. Choose a singleton stop, a binary box action, either argument order
and a fixed singleton for the other argument. Visit each word before stepping, excluding the stop.
Reject failure or repetition before the stop. Prepending selected words reverses visit order.
Reject unless every answer is a subsequence in that order. This pruning is necessary for either realization below.
Simple paths make membership labels unambiguous. With alphabet size $s$ and $k$ box maps there are
$2ks^2$ paths to try per row, each of length at most the box size. Fit in width two, deploy in width three.

Use $F,I$ and test the same alternatives for both tasks. Div fits on $2..30$ except 12 and 25 (27 rows).
Batch fits on $0..99$ except 1 and 30 (98 rows). Each has just one survivor among 400 path choices.
It uses $I(1,x)$ and stops before 0. The column equations prove that on the deployment slice the visits
are precisely $h,h-1,\ldots,1$, empty at zero. Thus every required element is available once, in reverse order.

**Pointwise selection.** Compare a frozen one-word classifier on $x$ to either output label, or apply a
frozen two-word, two-output operation to any ordered pair from $(h,x)$ including repeats and compare either
output to any singleton. Require all calls defined and exact membership on every visit. With C3a RR Prime
and C3d DivRem each task tests 82 predicates. Each has a unique hit.

- Div selects the second field of DivRem$(h,x)$ equal to 0. The positive parameter guarantees termination.
  C3d's whole-word closure suffices. Its count cannot affect the residual or exit, so omit all count work.
  Preserve $h$ in registers 1–3, current word in 4–6 and trial residual in 7–9, low first.
  Subtract by three $I$ probes into 10–12, branching on borrow in 13. Commit by copying back only on reset.
  Test the last committed residual on failure. It is zero iff $x$ divides $h$.
- Batch selects RR's yes. Restore the key from the first one or two significant symbols with blank tests.
  Use the frozen unary and binary rectangles. Their support includes 100, which shares its key with 10.
  This preparation already learned every individual decision through 100. The batch holdout tests assembly
  of all the answers together. RR alone first conflates opposite labels at 10 and 101.

**Paper selection.** Independently require the reversed paths to be prefixes of one longest word sequence $D$.
Membership at each position must agree wherever visited. Div fails this test (2 occurs for 2 but is omitted for 3).
For Batch, $D=(1,\ldots,99)$. Let $E$ contain exactly the omitted positions. Fit $E$ by a union of
sets generated from prepared transitions. Only the offline search sees these membership bits.

Try every singleton and, for every $f\in\{F,I\}$ and independent $d,b\in D$, the strict forward orbit
of $b$ under $x\mapsto f(d,x)$ until failure or first exit from $D$. Reject cycles and retain only nonempty
sets contained in $E$. This takes at most $2|D|^2$ walks of at most $|D|+1$ attempts each.
Use C3b's greedy newly covered count per syntax cost, $|b|$ for a point and $1+|d|+|b|$ for a walk.
Break ties by larger support then generation order (points, then $F,I$, parameter then seed in path rank order).
Points ensure progress. Among 5,621 pure candidates the selected walks all use $F$.

| Parameter | Seed | Support | Newly covered |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 48 | 48 |
| 3 | 3 | 32 | 16 |
| 5 | 5 | 18 | 6 |
| 7 | 7 | 13 | 3 |
| point | 1 | 1 | 1 |

**Compile by position.** Repeat the prefix check on the unlabelled deployment paths, requiring an extension of $D$.
Number positions from one. For each walk infer a common positive displacement $j$ from all in-range edges.
Check on every position that its image has rank $i+j$ exactly when in range and lies outside otherwise.
Require the seed rank and displacement to have singleton representatives in the initial segment of the path,
whose successive countdowns reach the stop in exactly their ranks. Reject unsupported covers.
This permits unequal seeds and strides. Neither squares, factors, survivors nor a grid layout enter the fit.

Build a doubly linked chain from an upper sentinel down through the stop, one initially clear cell per position
plus both boundaries. Walk up from the stop to a point and set its label, or walk to a seed, then set a label
after each further full stride. A hop follows a link, tests sentinel identity and advances a copied countdown
by the learned unary probe and a blank test. Equal seed and stride share a literal. Unroll point distances.
On a short chain terminate at the sentinel (a final point write there is harmless). No links are indexed.
Reset the word to $h$ and follow the opposite links in visit order, selecting clear labels. The chain stays detached.

Induction on hops gives exactly the orbit truncated to this prefix. Positive displacement prevents re-entry.
Idempotent writes realize union. Here the walks mark $2d,3d,\ldots$ for $d=2,3,5,7$.
Each mark beyond 1 exhibits a proper divisor. Every composite through 100 has a prime factor at most 10,
so none survive. This proves the extension to 100 independently of the training match.
A control fitting prefixes through 40 with omissions $\{8\}\cup\{4,7,10,\ldots\}$ had no predicate fit.
Paper found seed rank 1, stride 3 and point 8 and passed through 60 in both encodings.

**Common exit invariant.** Load by shifts and reads. Allocate NIL and keep the list head in register 0.
The unary countdown table is the verified restriction $I_0(1,a)=I_1(0,a)$, with $I_0(0,a)=(a,0)$
licensing high skips. Charge every probe and borrow test. Compare all necessary fields against the padded stop,
including at entry if reachable. For each hit prepend a fresh canonical word and CONS.
After each visit the chain enumerates exactly the selected part already visited, in increasing order.
At exit the truth and coverage arguments above discharge Exhaustive list, including empty outputs.
Lowering supports this countdown with RR, second-output equality on positive divisors or rank walks.
Other fits can fail compilation. Order is unnecessary here.

## 5. Arithmetic lowering and full-slice bounds

The arithmetic image shares the prefix routine between DivRem and ExactDiv. Registers 1–2 take arguments
and return quotient and residual. Reverse the divisor onto paper. For each driver letter push the letter
onto the reverse residual, extend the spare and push a blank quotient digit (heads 3–5).
Trial subtraction writes only the spare. On success swap heads and advance the new quotient digit.
Since the previous residual is below the divisor, at most nine advances occur. Reverse and trim both chains.
Registers 6–11 hold cursors, state and cues. Use 13 for local returns and 15 for division or product.
GCF takes its return in 12, tests the singleton by label and null successor, saves the second handle in 14,
calls the pair routine and restores that handle as the first. Public GCF copies its result to owned paper.
Records retain $g,a$ in 12,14 as needed. Reload fields from 0. Mul reverses its first argument,
pushes a blank per driver letter and adds along the suffix path in place, extending for carries.

For dividend and divisor widths $m,k$ let $s_i$ be quotient digits padded to $m$, $q,r$ the results,
$J(x)=6(m-|x|)+2+2[x=0]$ the trim cost and $H_i=5+[i\ge k]+11i+2\min(i,k)$ the trial cost.
Division from entry through return allocates $3m+k$ cells and takes
$$
D=19+6k+22m+J(q)+J(r)+\sum_{i=1}^m((s_i+1)H_i+11s_i).
$$
Reversal and initialization cost $8+6k$, stages 12 each before trials, swaps and count advances 11 per success,
finishing $11+10m$ before trims. A trial initializes four registers, visits $i$ columns and checks exits.
For $m,k\le w\le4$, bounding $J\le6w-2$ and $H_i\le6+13i$ gives
$D\le B_w+(17+13w)\sigma(q)$ with $B_{1..4}=(74,146,231,329)$ and digit sum $\sigma$.

Write $x_0,x_1,\ldots,x_h,0$ for the successive fields, $x_1,\ldots,x_h>0$, initial bound $N$.
Back substitution gives $x_1\ge F_i x_i$ for Fibonacci numbers $F_1=F_2=1$.
Indeed $x_{j-1}\ge x_j+x_{j+1}$ for $2\le j\le h$. Use widths $w_0=|N|$,
$w_i=|\lfloor N/F_i\rfloor|$ through the last $F_i\le N$. The product of positive quotients is at most $N$
by telescoping successive ratios (skip a possible initial zero quotient). Checking $2^{\sigma(q)-1}\le q^3$
for $1\le q\le1000$ bounds total digit sum by $h+\lfloor\log_2 N^3\rfloor$.
GCF costs $5+\sum_{i=0}^{h-1}(6+D_i)$ with $D_i$ for $(x_i,x_{i+1})$.
Sum $B_{w_i}$ and $3w_i+w_{i+1}$ over these calls, charging digit sums at the largest coefficient.

| $N$ | Call bound | Digit sum bound | GCF ticks bound | Cells bound |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 11 | 30 | 3,324 | 82 |
| 1000 | 16 | 45 | 6,143 | 149 |

Each exact call costs at most $231+56\cdot27=1743$ ticks through width three.
At dividend 1000 its possible exact quotients have digit sum at most eight. A zero dividend also fits
the bound with a four-digit divisor. Thus Reduce costs at most $28+6143+2\cdot1743=9657$ ticks and
$1+149+32=182$ cells. The meter matched all 50 reduction rows plus eight stress cases in both encodings,
including $610/987$ at 4,592 ticks and 147 cells. For LCM allow 2,300 ticks and nine cells for Mul
(at most 18 path steps, each at most six columns of 17 ticks plus eight overhead, under 200 for setup and finish).
Adding one exact call and under 100 wrapper ticks gives at most 7,467 ticks and 103 cells.
Public GCF needs under 100 extra ticks and at most three extra cells. Joint dispatch adds four ticks here.

## 6. Decoded replay

Temporary Python packed little-endian binaries and interpreted the decoded bytes. Use five high opcode bits,
four-bit registers, seven-bit symbols, ten-bit targets and eight-bit descriptor addresses.
Place descriptors after the first unconditional exit, relocating targets. Check operand widths, code transfers,
index extents and offsets. Intern equal pairs across tables. For instructions, descriptors, even-padded positions
and payloads $(C,D,K,V)$ charge $32(C+D)+16(K+V)$ bits. Only Probe indexes symbols.

| Standalone image | $C,D,K,V$ | Bits | Rows | Peak cells / ticks |
| --- | --- | ---: | ---: | ---: |
| Arithmetic (eight tags) | 222,5,410,20 | 14,144 | 278 | 49 / 2,645 |
| Div | 61,3,210,20 | 5,728 | 100 | 31 / 6,948 |
| Batch Filter | 53,3,110,12 | 3,744 | 101 | 72 / 1,229 |
| Batch Mark | 87,1,10,10 | 3,136 | 101 | 174 / 4,378 |

All benchmarks and transfers passed. Tables use standalone costs and exclude the eight extra stress cases.

| Task | Held-out inputs | Answers | Ticks/cells |
| --- | --- | --- | --- |
| GCF | (12,18), (5,7), (24,24), (45,75), (84,98) | 6, 1, 24, 15, 14 | 596/24, 497/17, 242/10, 796/34, 784/26 |
| GCF | (48,18), (84,60) | 6, 12 | 680/24, 696/26 |
| LCM | (4,6), (5,7), (8,8), (75,100), (97,98) | 12, 35, 8, 300, 9506 | 576/19, 904/23, 289/10, 1205/42, 2645/36 |
| LCM | (12,18), (15,20) | 36, 60 | 918/34, 1036/34 |
| Reduce | 6/8, 11/13, 42/70, 0/12 | 3/4, 11/13, 3/5, 0/1 | 739/21, 1333/42, 1409/49, 383/19 |
| Reduce | 18/24, 42/56, 0/8, 9/10 | 3/4, 3/4, 0/1, 9/10 | 1190/38, 1225/41, 289/13, 1147/28 |
| Div | 1, 12, 84, 97 | [1], [1,2,3,4,6,12], [1,2,3,4,6,7,12,14,21,28,42,84], [1,97] | 54/3, 645/14, 5619/31, 6430/6 |

Div(100) took 6,948 ticks and 25 cells. Both batch images at 100 attained their listed peaks and returned
$[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]$.

**Controls.** Refit after renaming every digit $d\mapsto9-d$, including the prepared maps and all solved words.
Blank became 9 and countdown parameter 8. Each linked image passed 479 prompts with unchanged costs under renaming.
For each image and encoding flip hidden eligibility, acceptance and expected answer between paired runs on
GCF(84,60), Reduce(0/8), Div(100), Batch(100), GCF missing its second field and unknown tag 99.
All six matched at each tick on PC, instruction, registers and allocation count, then final paper, root and costs.
Indeed equal public states force corresponding observations, edits and resource stops by C2 induction even off slice.

## 7. Joint C5 comparison

Use the C3c and C3d C5 pricing, encoded directly in CP-SAT in `/tmp`. Require one linked atom.
Pool identical tables, relocate code and add six slots for reading the tag, testing 47 then 48 and clearing
the scratch register at each entry. This costs three ticks for Batch, four otherwise.
Charge each skill its entire component and all dispatch slots, at most 14,336 bits. Charge global storage once.

Take Add, Sub, Mul, DivRem and ExactDiv on $[1,6]^2$ wherever promised. Include the §2–3 training and held-out
rows once each and both entire list slices. In order Add, Sub, Mul, DivRem, ExactDiv, GCF, LCM, Reduce, Div, Batch
the row counts are $(36,21,36,36,14,43,42,50,100,101)$. Linked tick totals for the first nine are
$(2298,1293,5115,4384,2194,14601,25787,30335,318415)$. Batch totals are 64,945 Filter and 224,883 Mark.

| Atom | $C,D,K,V$ | Peak $P,T$ | $L$ | Batch(100) ticks |
| --- | --- | --- | ---: | ---: |
| Filter | 342,8,520,22 | 72,6952 | 19,872 | 1,232 |
| Mark | 376,6,420,20 | 174,6952 | 19,264 | 4,381 |

One deployment per task requires its head. Each learned head takes one rehearsal requiring its direct supports
strictly earlier. Bind both modes to the installed image. Minimize their measured ticks plus one per learned
skill and one per strict pair under transitivity and asymmetry. Independent closure gives 21 pairs and 11 covers.
Add and Sub denote column actions. The covers are Add, Sub → DivRem → {GCF, ExactDiv} → {LCM, Reduce}
(all cross edges), Add → Mul → LCM and Sub → Div. Div uses the inverse pair directly. Batch includes its
specialized unary map and either RR or the marking code internally. Offline use of an action costs no order edge.

With `PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src /usr/bin/python3`, single-worker solver wall times were
0.005477792 s at default caps and 0.004612801 s at $P=72$, both **OPTIMAL** Filter, objective and bound
$2(469367)+10+21=938765$. At $L=19264$ Mark was **OPTIMAL** in 0.004366555 s at $2(629305)+31=1258641$.
Div(100) fixes both workload peaks, so tightening the common clock cannot separate these images.
Tight caps certify only these workloads. The order and optimality are relative to these implementations and prices.
