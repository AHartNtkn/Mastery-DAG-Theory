**Tentative baseline (audited by orchestrator · Revision 1) · Baseline 340e467**

# C3d. Discovering two outputs from one stopping time

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[Brief](../briefs/C3d-division-and-inverse-product.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [C3a](C3-finite-slice-skill-discovery.md) · [C3b](C3b-compositional-skill-discovery.md) · [C3c](C3c-structured-and-unary-discovery.md)

**Result.** One output column identifies a partial action by where it stops.
Its path lengths then constrain a second action without any intermediate training labels.
Fitting the same pair across successive cuts of a word gives two ways to execute the relation.
On $999/7$ they cost 8,416 and 541 ticks. The second covers all four Grade 4 families
at their actual bounds by proof, including seven-digit inputs. The first exceeds the skill clock at $170/1$.

## 1. What the search receives

Assume C1 provenance, effective finite slices, unique public spellings and a total offline acceptance test.
Use C3a's nonempty successor words over a common finite alphabet $\Sigma$ and C3c's fixed record shapes.
The new fit receives two input and two output word columns, with their printed order, and frozen C2 actions.
Only offline row production, grading and proofs interpret the subject. The fit uses symbol equality, word boundaries,
the prepared codec and transitions. No operation names, inverse equations, progress measures or path lengths are labels.

Require a lossless blank codec and a partial word interface with a charged structural exit.
Here each eligible operation emits one letter per aligned pair, low end of the codec first, from a fixed start state.
After $W$ events on padded operands, reset means success and any other terminal state means failure.
Keep the old word on failure. This contract must hold on the whole box, including unsuccessful calls.
A missing C1 row or violated promise cannot implement a test. A classifier or variable-length fold
without this interface supplies no action in this search. The experiment needs only two C3a directions.

**Preparation.** Refit C3a on the 10,000 forward triples through two given digits, projecting both inverse ports.
Of 20 codecs one round-trips, reverse with blank 0. Residual widths are $1,2,2,1$ with $100,200,2$ edges.
One of four two-state assignments fills the four tables consistently. Freeze them before the new fit.
Write $F_c(a,b)$ and $I_c(a,z)$ for the two directions, each returning $(u,c')$.
Independently check all 400 cells after reading their labels as digits.

$$
a+b+c=u+10c'\quad(F),\qquad z-a-c=u-10c'\quad(I).
$$

Weighting and summing cancels internal states. Starting at zero, terminal nonzero therefore detects
overflow and underflow respectively at any width. This proves the extended interface including failed trials.
For either map a high blank in the fixed argument must act identically at reset to skip the remaining live suffix.
Check this property for each selected orientation. State IDs and printed symbols have separate roles.

## 2. Factor the output columns, then fit a cut

Set $W$ to maximum input width in training. Normalize after each operation and reject unrepresentable words.
Try either input as driver $v$, leaving the other as parameter $x$. For each prepared binary map $f$ form

$$
s\mapsto f(s,b)\quad\text{and}\quad s\mapsto f(b,s),\qquad b\in\{x\}\cup\Sigma .
$$

A letter denotes a singleton word. A prepared unary map could contribute its single action directly.
For each candidate $g$ start at $v$ and follow successful edges up to the first failure.
Reject any required $g$-orbit with a repeated word. Record the last word and number of edges $j$ per row.
Match the entire last-word column against either output. For every match try every action $h$ independently
and every letter seed $e$. Require $h^j(e)$ defined and equal to the other output on every row.

More generally let $C_x(s,t)$ return $(g^j(s),h^j(t))$ with $j$ determined by $g$ starting at $s$.
The first candidate runs $C_x(v,e)$. The learner need never store $j$.
Attempt one step of $g$ on scratch. On failure return both live words. Otherwise advance $h$ once
and commit the two results together. Failure of $h$ is unresolved. Induction on successes gives exactly $C_x$.
This explains simultaneous outputs even when the second action revisits a word or changes several letters.

**Extension search.** For each fitting pair try both driver traversals. Start with $C_x(a,e)$ on the first letter.
For each further letter $a$, independently transform each old output by identity or insertion on either end
of $a$ or any fixed letter, then normalize. Apply $C_x$ to the two transformed words.
Run the entire fold and compare only the final ordered tuple. No prefix answer or step count is supplied.
Keep the first fit in each regime. Order drivers and outputs as printed, operations in preparation order,
live slot first then second, parameter before letters, letters and seeds by symbol ID.
Try printed traversal first, identity then left then right insertion, arriving symbol before literals.

For $s=|\Sigma|$, $K$ binary maps and $B=2K(s+1)$ actions, try $2B$ first actions with driver choice,
at most $4B^2s$ pairs including output assignment and seed, then $2(2s+3)^2$ folds per surviving pair.
Each row needs at most $W$ closures per fold and at most $s^W$ distinct first words per closure.
A box step costs $O(W)$ table accesses. The exponential bound matters even with early rejection.
These are finite hypothesis classes. Training agreement certifies neither extrapolation nor the compiler's width choices.

## 3. What was identified

Use canonical $(n,d)$ with $0\le n\le30,\ 1\le d\le9$. Reserve the union of benchmark and requested
test pairs in this box across all four tasks, also excluding rows with a reserved nonempty driver prefix
at the same $d$. In logical order the reserved pairs are
$(14,3),(12,3),(3,5),(0,4),(21,7),(5,5),(0,8),(7,5),(23,6),(10,5),(29,4)$.
The prefix rule also excludes $(30,5)$. Produce one answer per remaining prompt offline by Euclidean division (267 rows).
Every benchmark prompt, including its seeds, stays outside the new fit. The earlier Add fit is separate.

| Search | Trials | Outcome |
| --- | ---: | --- |
| First action with driver | 88 | 30 cyclic, one matching action and output |
| Second action with seed | 440 | 1,304 row checks, two matches |
| Traversal and two insertions | 2,116 | 4,194 row checks, six matches |

Test rows by increasing $n,d$, stably putting largest input widths first for extension. Stop at first disagreement.
The first action takes the first input to the second output by $g(s)=I(d,s)$.
The other starts at 0 and uses $h(t)=F(t,1)$ or its cue transpose. These coincide by the cell certificate.
For each orientation the sole printed fit appends the arriving letter to the first live word and the blank to the second.
The two reverse fits prepend the arriving letter and either leave the second word alone or prepend blank.
They lose information on $100/3$. The suffix `00` normalizes to `0`, so the next insertion gives `10`
and the answer $(3,1)$ instead of $(33,1)$. Printed-first selection precedes transfer testing.

**Certificate for the selected fits.** Call the live words $R,Q$ in stopping-action order.
For a represented value $N=dQ+R$, a successful step replaces $(R,Q)$ by $(R-d,Q+1)$.
The equation for $I$ summed over the live width makes this possible exactly when $R\ge d$.
If the canonical parameter has more letters than that width it already exceeds $R$.
Positive $d$ makes $R$ strictly decrease, and the rejected scratch word never enters the invariant.
At exit $0\le R<d$. Two decompositions would give a multiple of $d$ strictly between $-d$ and $d$
as their remainder difference, hence the same remainder and quotient.

The single run starts at $(n,0)$. For the printed fold let $N$ be the prefix processed so far.
The two fitted insertions give $(10R+a,10Q)$, representing $10N+a$. This also describes the first letter
from $(0,0)$. Since $10R+a<10d$, each stage succeeds at most nine times.
Starting with a blank low letter in $Q$, those advances never carry beyond it.
Thus the counts are exactly the successive digits of the quotient padded to driver width.
For example $372/6$ ends its three stages at $(Q,R)=(0,3),(6,1),(62,0)$ with $0,6,2$ advances.
Keep the original C1 obligation live. Each committed prefix pair is a fresh term with the proved relation.
The final pair discharges Unique. Only the certificate uses order, place weights and the decreasing measure.

## 4. Route the other tasks

Use the [benchmark signatures](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py) and C3c's public layout.
Field slots are 0, 1, 3 and successor is 2. The question tag and ordered fields recover the printed template.
Use separate occurrences per character, no alignment marks, canonical naturals and no extra links or sharing in answers.
The four public questions have the following readings, with $d>0$ throughout.

| Tag | Givens in public order | Response | Further restriction |
| --- | --- | --- | --- |
| 52 DivRem | $n,d$ | Pair 35 $(q,r)$ | $n=dq+r,\ r<d$ |
| 51 ExactDiv | $d,n$ | word $q$ | $d\mid n,\ dq=n$ |
| 41 MultComp | base $d$, target $n$ | word $q$ | $d\mid n,\ dq=n$ |
| 56 ImproperToMixed | one Fraction 36 $(n,d)$ | Mixed 37 $(q,r,d)$ | $n\ge d,\ n=dq+r,\ r<d$ |

The first three bound both inputs by 9,999,999. Fraction fields are each at most 1,000.
Produce each target column independently on the promised part of the same training inputs.
Flatten public word paths in field order. Try direct routing, then all four ordered argument pairs including repeats.
Join against the two-output training relation, requiring every key supported. Append both result columns.
Try every ordered choice of sources for the answer leaves, checking the whole answer jointly.
This conservative join can miss calls on unseen keys. The join and support test stay offline.

For each task one of four bindings has full support. Each exact mode has 85 rows, $2+4$ output trials
and sole plan $(1,0)\mapsto(2)$, numbering inputs 0,1 then results 2,3.
Mixed has 225 rows, $8+64$ trials and sole plan $(0,1)\mapsto(2,3,1)$.
Both exact tags share the same code. The promise and uniqueness force $r=0$, even at target zero.
For Mixed, copy the denominator to fresh paper. The pair certificate gives the required fraction equality
and proper numerator. No reduction is required. These proofs extend the joins to the full promised slices.

## 5. Lowering and exact charges

Lower the selected printed right insertions and the whole-word fit with the same two-buffer loop.
Require the fitted first action to use a parameter, the second a singleton, and the seed one letter.
Require a proof that leftover parameter letters imply failure, and that dynamic widths, high padding
and the second action's carry handling preserve the fitted effects. Reject unsupported fits.
Here at stage $i$ the prefix and both accumulators fit $i$ letters since $R,Q\le N$. In the single run $Q\le n$.
High blanks are harmless by the cell equations. A carry on the growing second word consumes a new blank.
The search box bounds fitting only. No runtime width, zero test on a numerical value or counter is supplied.

The Python prototype in `/tmp` packs and decodes little-endian C2 binaries before replay.
Use 32-bit instructions, high five bits opcode, operands from the low end, ten-bit targets,
four-bit registers, three-bit slots and eight-bit register/literal selectors outside Probe.
Probe uses descriptor, first cue, second cue and two destinations in $8,4,7,4,4$ bits.
Check operand ranges, targets, descriptor spans and pool offsets. Read cues before writing results.
Four 32-bit C2 descriptors address dense row-major indexes of 100 sixteen-bit offsets each.
Intern 20 distinct symbol pairs globally. With $C$ instructions charge $32(C+4)+16(400+20)$ bits.
The single and prefix images have $C=172,176$, hence **12,352 and 12,480 bits** including all six modes.

| Prefix PCs | Decoded work |
| --- | --- |
| 0–7 | Read tag, branch in order 20,22,52,51,41,56 or fail. |
| 8–54 | Add and Sub load in cue order, reverse both, call the corresponding column action, prepend and trim. |
| 55–78 | Load fitted paths, call 79, route results, build constructors and submit. Exact tags enter at 62. |
| 79–100 | Reverse parameter, push seed. Read and advance driver. After the first event push the learned second insertion. Push first letter or insertion and a spare cell. |
| 101–117 | Copy three cursors and reset state. Scan into spare via I, defaulting exhausted cues to blank. Exit on leftover parameter or nonreset. |
| 118–133 | Swap live and spare, advance second chain via F, extending on carry as needed. Retry at 101. |
| 134–154 | Continue if driver remains. Otherwise reverse both live chains in place, trim to singleton minimum and return. |
| 155–175 | Fresh chain copy, then F and I at 166 and 171. Each branches by state, probes one table and returns. |

Registers 0–5 hold root, driver cursor, reversed parameter, live first word, spare and second word.
6–8 are cursors or temporaries, 9 state, 10–11 cues with result in 10, 12 idle, 14 tag.
13 and 15 hold sealed inner and outer returns. All 16 count plus PC, two instruction words and probe latch.
The tag check dominates entry. On supported calls digit cues guarantee hits. Preserve the root for public copies.
Single pushes the entire driver and spare before attempting the first step at 98. Its F and I enter at 162 and 167.
In both images each successful and failed attempt pays for every visited column, including calls and returns.

**Exact meter.** Let $m,k$ be widths of $n,d$, $|x|$ canonical length and $u=|q|$ for single or $m$ for prefix.
Write $J(w,x)=6(w-|x|)+2+2[x=0]$ for trim. Let $B=11,9,10,19+7k$ for tags 52,51,41,56 respectively,
including dispatch, field paths, call, routing and Stop. A denominator copy costs $7k-1$ inside the last charge.
For single take just stage $(i,s_i)=(m,q)$, for prefix all $i=1,\ldots,m$ with padded quotient digits $s_i$.
Set $D_i=6+[i\ge k]+12i+2\min(i,k)$. Before external cutoff the counts are

$$
\begin{aligned}
P &= k+2m+u+[\mathrm{pair\ or\ mixed}]+k[\mathrm{mixed}],\\
T &= B+7k+4+H+11+5(m+u)+J(m,r)+J(u,q)\\
  &\quad+\sum_i\big((s_i+1)D_i+12s_i\big)+E .
\end{aligned}
$$

For single $H=9m,\ E=11\sum_{j\ge1}\lfloor q/10^j\rfloor+3(u-1)$. For prefix $H=13m-3,\ E=0$.
Reversal and seed cost $7k+4$. $H$ loads the driver and controls stages. Finishing reverses at five ticks per cell.
An attempt costs four initializations, twelve per column plus two per present parameter letter,
then the final loop test and one or two exit tests. Each success adds three swap copies, two initializations
and seven ticks to update the low letter of $Q$. Each further carry costs eleven plus three on allocation.
Counting crossings of powers-of-ten boundaries gives $E$. Detached cells remain charged.

**Coverage.** In the prefix image $m,k\le7$ imply $P\le36$ and $D_i\le7+14i$.
Thus $T\le68+53+88+161+10(49+14\cdot28)+12\cdot63=5536$.
This conservative bound proves full coverage of all four slices within $(20,192,10000,16384)$
for each entire run and image, hence also within $(20,192,20000,32768)$.
For DivRem with $m=3,k\le3$ the exact prefix maximum is 1,431 at $999/1$.
At $k=1$ any smaller quotient saves at least $D_1+12=33$ against at most 14 extra trim ticks.
At $k\ge2$ the first stage has no success, so $T\le145+20+10(35+49)+18\cdot12=1221$.
For single DivRem at $100\le n\le999,\ d=1$, the formula becomes
$159+57n+11(\lfloor n/10\rfloor+\lfloor n/100\rfloor)$.
It increases strictly. Widths one and two are below 10,000 by substitution.
Replay brackets the two cutoffs at 169/170 (9,979/10,047) and 340/341 (19,946/20,003 required).
The second failure stops at 20,000. Single $999/1$ would need 58,290 ticks despite only 11 cells at completion.

## 6. Replay and preparation comparison

Start each prompt with only the root, blank paper and fixed image. Check canonical spelling, exact slots,
disjoint owned occurrences and the task equations after submission. Both images passed every training row
and all 18 benchmark prompts. Entries below give **ticks / allocated cells**. Arguments use logical $n,d$.

| Task | Input | Answer | Single | Prefix |
| --- | --- | --- | ---: | ---: |
| DivRem | 14,3 | 4,2 | 289 / 7 | 326 / 8 |
| | 105,8 | 13,1 | 901 / 10 | 436 / 11 |
| | 99,9 | 11,0 | 625 / 8 | 220 / 8 |
| | 372,6 | 62,0 | 3751 / 10 | 606 / 11 |
| | 750,15 | 50,0 | 3165 / 11 | 467 / 12 |
| | 999,7 | 142,5 | 8416 / 11 | 541 / 11 |
| | 999,1 | 999,0 | timeout / 10 | 1431 / 11 |
| | 9999999,1 | 9999999,0 | timeout / 18 | 4979 / 23 |
| ExactDiv | 12,3 | 4 | 289 / 6 | 326 / 7 |
| | 96,4 | 24 | 1219 / 7 | 386 / 7 |
| | 372,6 | 62 | 3749 / 9 | 604 / 10 |
| | 1164,97 | 12 | 1053 / 12 | 525 / 14 |
| MultComp | 1700,17 | 100 | 7420 / 13 | 366 / 14 |
| Mixed | 7,5 | 1,2,5 | 125 / 6 | 126 / 6 |
| | 29,4 | 7,1,4 | 439 / 8 | 476 / 9 |
| | 105,8 | 13,1,8 | 916 / 11 | 451 / 12 |

MultComp also passed the first three exact examples at exactly one extra dispatch tick and equal paper.
For audit the other benchmark pairs were DivRem $(12,3),(3,5),(149,12),(0,4)$, ExactDiv $(84,7),(0,8),(120,8)$,
MultComp $(21,7),(5,5),(121,11)$ and Mixed $(23,6),(10,5)$. Prefix also passed Mixed $(1000,1),(1000,1000)$.
The formula matched all 2,884 division-family replays across both images and encodings, clipping time at 20,000
and comparing completed paper counts. Samples and cutoff probes supplement the width proof.

**Controls.** Refit everything under $a\mapsto9-a$. All 400 cells and both sets of fits conjugated,
blank and seed became 9, the advancing literal became 8 and the routes stayed fixed.
The same 1,213 distinct prompts per image including Add and Sub gave identical decoded outcomes, ticks and cells.
This tests one renaming. No numeral order or arithmetic occurs in the fitter or decoded interpreter.
Pair opposite hidden eligibility and acceptance on DivRem $14/3$, Mixed $7/5$, missing field, cue 77,
unknown tag and zero divisor. All six pairs per image and encoding matched on every PC, instruction,
register and paper state and on final root and costs. Identical public states force identical next observations,
edits and stops by C2 induction even off promise. This checks isolation separately from provenance.

Observed wall times in ms for original / renamed were 18.902 / 17.179 for initial row production,
53.922 / 38.989 for bootstrap and certificate, 141.994 / 117.347 for pair and extension search,
2.292 / 1.988 for target production and routing, 1.859 / 1.542 for both assemblies and decodes.
The two-encoding Python run including training, transfer, cutoff and firewall checks took 1.927606 s.
Separate formula verification and C5 are outside that time.

**C5.** Use C3c's joint pricing on the common skill-feasible workload. Take Add on the 267 training inputs
and Sub where $n\ge d$, then each listed target's training, benchmark and requested examples once each,
keeping the $999/1$ timeout as a separate feasibility test. MultComp shares the exact body and has no separate price.
In order Add, Sub, DivRem, ExactDiv, Mixed the prompt counts are $(267,225,277,92,230)$.
Single totals are $(17199,15399,98380,48221,81903)$, prefix $(17199,15399,70483,27472,68605)$.

Use one indivisible atom per image under 16,384 bits. Both together cost 24,832 so schedules cannot mix.
Each deployment needs its head. Each rehearsal needs its direct callees. Charge the measured ticks for each,
one per skill and one per strict ordered pair. Add and Sub denote the prepared directional column actions
with their public controllers. At $12/3$ each target calls the pair routine once, invoking the shared F four times
and I ten times for single or eleven for prefix. Exact and Mixed reach both actions through the pair routine.

With `PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src /usr/bin/python3` the faithful C5 solver returned **OPTIMAL**.
Prefix objective and bound were $2(199158)+5+8=398329$ against single $2(261102)+5+8=522217$.
Compilation took 0.002981047029606998 s, solve 0.002290975069627166 s and full call 0.2569577789399773 s.
Independent closure and reduction give eight strict pairs and four covers
**Add, Sub → DivRem → ExactDiv, ImproperToMixed**. The choice compares two actual implementations.
The covers express their call contracts. Neither the solve nor the search proves universal prerequisite necessity.
