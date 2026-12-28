**Tentative baseline (audited by orchestrator · Revision 1; pending Sol production verification) · Baseline 9b29e73**

# C3b. Discovering skills by iterating learned actions

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[Question](../briefs/C3b-compositional-skill-discovery.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [C3a](C3-finite-slice-skill-discovery.md)

Fixing one argument of a frozen operation gives a directed graph on words.
Search for paths that explain **many rows at once**.
For a word answer, one path must transform a whole column of answers into another.
For a decision, one destination pulls back along paths to a set of prompts with the same answer.
A path that fits a column needs a way to apply it on longer words.
A set computed offline needs a terminating membership test on the learner.

## 1. Boundary and preparation

Assume C3a §1's effective finite slices, public successor words, bounded answer enumeration and total offline verifier.
Use its disjoint printed fields, root tag and successor-only input, and submit one canonical chain or isolated Boolean.
The examples use C1's decimal Unique and Prime Decision questions with the indicated bounds.
The root and field order recover the printed template. Each written character has its own occurrence.
There is no alignment, padding, extra mark, choice of spelling by truth or test of slice membership on entry.
Larger test bounds change only the offline set of prompts. Each run starts from blank paper.

The search takes solved rows and frozen, typed C2 operations. It uses word equality, public cuts and joins,
and the actual finite transitions of those operations. It has no access to the verifier's implementation.
Require every use beyond an earlier training slice to have a checked extension contract.
A partial action may expose a structural exit such as a terminal machine state. A violated mathematical promise
alone supplies no such exit. Charge the test and prove its meaning even on the unsuccessful path.

Bootstrap on C3a's width-two addition relation. The 10,000 forward rows already contain the complete
pooled triples. Refit the 20 codecs, residuals and layer injections with the frozen 001 cue routing.
One state fails the width bound. Of four two-state assignments one survives, with reverse traversal,
blank 0, widths 1,2,2,1 and 100,200,2 edges.
Write the resulting two pairs of maps as $F_q(a,b)$ and $I_q(a,z)$, each returning a symbol and a state.
Use C3a §5's cell certificate and place-weight induction. They license general word applications
and a fixed-width variant. On $w$ reverse columns the low word and terminal state satisfy respectively
$A+B=U+10^w q$ and $Z-A=U-10^w q$ for initial state zero.
Thus accepting only terminal zero implements a partial function on the entire width box in either direction.
These equations explain the fitted maps. Only the maps and codec enter synthesis from this preparation.
The two searches below are independent. Mul receives $F$ alone. Prime receives $F,I$.

## 2. Paths between answer columns

Take a two-field Unique task on a full finite rectangle. Try each field as driver, writing $Y_v(x)$
for the solved word at driver $v$ and other input $x$. Require all letters as one-character drivers.
Make a vertex for each such letter $a$, carrying the entire vector $Y_a$.
For each type-compatible prepared binary word operation $f$, generate actions on a current word $s$ of the forms
$$
s\mapsto f(s,r)\quad\text{or}\quad s\mapsto f(r,s),
\qquad r\in\{x\}\cup\Sigma.
$$
Add $a\xrightarrow{g}c$ exactly when $g_x(Y_a(x))=Y_c(x)$ **for every** $x$, with all uses defined.
From each constant column with value $e$, take first breadth-first paths to all letters. Reject a root if any letter is unreachable.
Write $P_{a,x}$ for application of the actions along the chosen path to $a$, in order.
The path for the root is empty. Equal columns, branching, cycles and repeated actions need no special rule.

Try reading the driver in either direction. Try $J$ equal to identity or insertion of any one letter at
either end of a word followed by the prepared codec's normalization. For each longer training driver split
off the last letter visited, leaving $v$ in printed order. Reject missing $v$ and require
$$
Y_{v\cdot a}(x)=P_{a,x}(J(Y_v(x)))
$$
throughout, where $\cdot$ denotes extension at the chosen end. Keep the first fit in generation order.
Start with $e$, execute the first letter's path, then apply $J$ and the next path at each step.
Induction on visited length proves the training result. The edge tests give the base case and the extension
tests give the step. The edge tests alone certify paths only from $e$.

With alphabet size $s$, $k$ operations and $m$ rows per column the graph takes $2ks(s+1)m$ action
evaluations per orientation before matching vectors. Each viable root gives $2(1+2s)$ extension tests on
the rectangle with at most $s-1$ actions per row. Alternative paths are pruned even when they could extend better.
Select on row agreement before lowering. Reject an unsupported fit or an over-budget image.

## 3. Mul from the forward pair alone

For $0\le x,y<100$ enumerate canonical answers through four symbols (twice the given cap), stopping
at the first acceptance in original shortlex order. This cost 24,512,500 tests. Only that offline test and
subsequent grading evaluate $xy$. Try the second field as driver first, current word as first argument first,
$x$ before literals, then increasing symbol IDs. Try printed traversal first, identity then left then right insertion.

The 440 action vectors gave 76 labelled edges, including self loops. Each orientation had one constant root.
Both breadth-first trees reached every vertex. Of 84 folds, exactly two survived 18,092 individual row
comparisons with early rejection, one per orientation. The first reads $y$ as printed, starts at the word 0
and appends the blank 0 on the right between letters. Every nonempty path uses the same action $s\mapsto F(s,x)$,
where $F$ denotes the forward word operation. The path to the letter denoting $d$ has length $d$.
For instance the whole column for 3 is obtained by applying the action to the column for 2.
The fit for 23 additionally checks the path for 3 starting at the transformed column for 2.
No product table, multiplication carry, loop bound per letter or privileged boundary operation was offered.

**Compilation restriction.** The prototype lowers printed traversal with a one-symbol seed, identity or
right insertion, and distinct suffix-closed paths using a single action on the two live words.
Check these properties on the fit. Identify each path by its letter and tabulate the remaining suffix
after one action in a unary index, fixing the empty path. Test the empty ID by equality.
The learner gets the next ID only by a charged probe. No instruction interprets the ID as a count.
Use the forward C3a tables unchanged in a new callable in-place word routine. Link only those two descriptors
from the earlier task. The input loader, call convention, paper edits and path controller all cost extra.

**Certificate.** The action takes the preserved reverse chain for $x$ and a nonempty reverse accumulator.
It overwrites the latter by the low-to-high transitions of §1, extending by blank when needed.
The previous cell exists whenever extension occurs. On exhaustion a nonzero state consumes a blank pair
and resets, by the cell certificate. High blank padding is immaterial, so normalization may wait until submission.
After visiting printed prefix $v$ the represented value is $x\llbracket v\rrbracket$.
Indeed insertion multiplies the current value by ten and the fitted path adds $x$ exactly $d$ times,
giving $x(10\llbracket v\rrbracket+d)$. The zero seed handles the first letter without insertion.
Keep the full Unique obligation live and interpret intermediate sums as fresh terms. Reverse and trim to
one canonical answer at the end. This proves the value for arbitrary widths conditional on resources.

The unbounded graph escapes C3a's synchronous finite-state class. In reverse blank-padded triples restrict
to $(000)^*(110)(000)^*(001)$, writing each event as three digits. The two inputs are equal powers
of ten. With $m\ge1$ events before $110$, exactly $m-1$ copies of $000$ must intervene before $001$.
Distinct $m$ require distinct continuations, impossible for finitely many states. This concerns a family
of word relations. No single bounded slice has that obstruction.

## 4. Replay and Mul controls

Use the C2 §4 calibration and C3a §3 encoding. Charge every image and whole enclosing run against both
$(20,192,20000,32768)$ and $(20,192,10000,16384)$. All rows use $A=20$ including idle registers.
Write $(C,D,K,V)$ for instruction slots, descriptors, even-padded positions and globally interned pairs.
Bits are $32(C+D)+16(K+V)$ including holes and all exits. One tick per instruction including Stop.
Paired comparisons use identical prompts and caps, changing only the indicated implementation.
$\Delta$ is replacement minus prepared, per prompt. Neither side gets free storage.

| PC | Prepared Mul image, tag 24 |
| --- | --- |
| 0–12 | Read and check tag, follow both fields. Reverse $x$ by test, read, allocate, link, copy, follow, jump. Allocate seed and jump to 16. |
| 13–22 | Allocate, link and copy insertion. Read and advance driver. Test empty path, otherwise probe suffix, call 37 and jump back to test. On empty loop to 13 if driver remains. |
| 23–36 | Clear head. Reverse links by follow, set, two copies and branch. C3a six-slot trim loop, submit, Fail. |
| 37–49 | Copy two heads and initial state. Test accumulator, input and state as needed. Extend by allocate and link. Read accumulator, default other cue to blank, test, read and advance if present. |
| 50–58 | Branch on state zero to its probe, otherwise probe state one and jump past zero. Write, save previous cell, advance, jump to 40. Return on exhaustion with state zero. |

Registers 0–4 hold root, reversed input, driver cursor, accumulator and path ID. Registers 5–7 serve as
cursors and previous cell, 8–10 as cues and state, 11 as sealed return and 12 as scratch.
The tag check dominates every call. On supported letters path shortening terminates independently of paper allocation.
For $12\times13$, the prefix gives 12, insertion gives 120, and three calls give 156.
The four calls, 15 probes, reversal and all other work total 224 ticks and five cells.

**Without prepared Add.** Keep the learned controller and earlier offline facts fixed. Supply neither
forward descriptor to the replacement learner. For each $(q,b)$ form the column $(F_q(a,b))_a$ offline.
There are eleven distinct columns. Try ordering them from the identity column $(a,0)_a$ so that a single
partial map $h$ on pairs advances every component to the next column. Depth-first append unused columns,
rejecting inconsistent assignments to $h$ immediately. Of 265 attempted extensions 36 were consistent
and one path completed (0.23 ms, potentially factorial). Induction along it proves exact reconstruction.

Replace PCs 50–53 by six slots. Probe $(q,b)$ for the path position into register 8, clear state,
exit on the origin ID, otherwise probe a unary predecessor, probe $h$ on the current pair and jump to test.
This stores no joint lookup on the two input letters. All 20 selector positions, ten predecessor positions
and 20 positions for $h$ including one hole are charged. Also replay a second alternative that simply
interns columns and uses two successive probes, selector then $(a,\mathrm{ID})$. That retains binary facts.
These compare installed resources given the same discovery evidence. Neither measures rediscovery of the
outer algorithm in ignorance of addition.

| Implementation | $C,D,K,V$ | Bits | Full $10^6$ ticks | Full probes |
| --- | --- | ---: | ---: | ---: |
| Prepared forward | 59,3,210,20 | 5,664 | 946,459,199 | 75,181,133 |
| Iterated $h$ | 61,4,60,21 | 3,376 | 1,790,208,772 | 475,060,093 |
| Interned columns | 57,3,140,21 | 4,496 | 928,769,719 | 136,862,266 |

| Disjoint inputs | Exact each | Peak $P$ | Peak ticks prepared / iterated / interned | Calls each, total |
| --- | ---: | ---: | ---: | ---: |
| $x,y<100$ | 10,000/10,000 | 6 | 987 / 2,447 / 953 | 90,000 |
| $100\le x<1000,\ y<100$ | 90,000/90,000 | 8 | 1,235 / 3,412 / 1,184 | 810,000 |
| $x<1000,\ 100\le y<1000$ | 900,000/900,000 | 9 | 1,967 / 5,251 / 1,889 | 12,600,000 |

At $999\times999$ the prepared run returns 998001 with 27 calls and 161 probes.
The iterated replacement gives $\Delta=(0,0,3284,-2288)$ there. Across all prompts it saves the same bits
and costs 0–3,284 extra ticks, strictly more on 999,000. Per column it adds $1+4i-[q=1]$ ticks at path
position $i$. Interning instead saves 1,168 bits and one jump for every incoming state one, 0–78 ticks per
prompt. Prepared tables lose that comparison despite requiring fewer probes.

**Renaming and wall time.** Refit with every public digit $d$ encoded by $9-d$, including all training
answers and the earlier task. Blank, seed and empty path moved to 9, insertion moved with them and path
lengths reversed across symbol IDs. Both prepared and interned images again passed the full million
with identical aggregate costs. There were 18,282 row comparisons due to changed traversal of sorted keys.
This checks one conjugation. Generation-order tie breaks need not commute with every renaming.

In seconds, rebuilding C3a from its triples, acquiring Mul and fitting including assembly took
0.058, 0.633, 0.109 respectively (renamed 0.059, 0.639, 0.110). Paired training replay of the two images
took 4.13 s and the two transfer blocks 1.87 and 26.96 s. The separate prepared/iterated run took
0.054, 0.558, 0.095 s to the same assembly boundary, then 5.31, 2.98 and 41.45 s for replay.
Freeze before the last two blocks in each run. These are observed wall times, separate from learner ticks.

## 5. Pulling back a decision along paths

For a Boolean question on one word, use the maximum training width $w$ and the codec's padded box
$B=\Sigma^w$. Require injective padding on observed words. For every prepared binary action in both
orientations and every observed word $d$, fix one argument to $d$. Build the resulting partial map
$g:B\rightharpoonup B$ by its checked fixed-width transitions. Reject any cycle anywhere in $B$.
For each observed $b$ form the atom
$$
S(g,b)=\{x\text{ in training}:g^j(x)=b\text{ for some }j\ge1\},
$$
using padded equality. Include singleton equality atoms too. The strict step convention distinguishes
an initial equality from a return. Neither $b=d$ nor any relation between them is required.
For $m$ prompts and $k$ binary operations this tries $2km$ maps, each with $|B|$ evaluations and
linear graph checking, then at most $m|B|$ forward steps per surviving map to fill destination buckets.
The box grows exponentially with width. Acyclicity supplies a termination proof without a runtime counter.

For each answer retain only atoms whose support is nonempty and contained in its rows. Greedily cover those rows by maximum newly covered
count per syntax cost, breaking ties by larger original support then generation order.
Charge $|b|$ for equality, $1+|d|+|b|$ for an orbit, counting letters. Try equalities first, then
$F(x,d),F(d,x),I(x,d),I(d,x)$ in this run, $d,b$ in shortlex order.
Choose smaller total syntax cost, preferring the negative class on ties. This is a search preference, with exact C2 accounting
afterwards. Singletons guarantee a finite cover but can exhaust storage. Purity gives soundness on each
hit and covering forces a hit for every row of the chosen class. No generalization follows from purity.

## 6. Prime from the forward and inverse pairs

Train only on $0,\ldots,100$. The offline labels use C1's predicate. An exploratory check on these same
labels used arithmetic to model the earlier maps when comparing ranking ideas. Both measured fits below
rebuild every edge from frozen transitions, with no masks or constants imported from that check.
Width three gives 1,000 possible scratch words. Of 404 maps, 104 had cycles.
The remaining 30,300 orbit atoms plus 101 equalities gave the following counts before compilation.

| Answer | Pure atoms | Distinct supports | Chosen atoms | Syntax cost |
| --- | ---: | ---: | ---: | ---: |
| no | 8,484 | 2,167 | 6 | 14 |
| yes | 2,409 | 158 | 14 | 37 |

The no cover selected $I(d,x)$ reaching $b=d$ for $d=2,3,5,7$, with supports of size 49,32,19,13
and successive gains 49,16,6,3, then equality with 0 and 1. The complete masks stay offline.
Reorder the two equalities first. Each orbit starts again at the original input and tests its destination
only after a successful step. Stop with no at any hit and yes after all misses.

**Certificate.** Each step with terminal zero gives $r'=r-d$ by §1. A nonzero state signals
underflow and ends the orbit without using its low word. Thus a hit after $j\ge1$ steps means exactly
$n=(j+1)d$. Conversely that equality forces the hit, since every preceding subtraction succeeds.
The untested atoms remain represented by the program counter and preserved input. Every failed test
rules out the tested case. Every composite through 120 has a prime factor at most $\sqrt{120}<11$,
and every orbit hit exhibits a proper factor. With the two singletons this covers exactly the negative class.
At 121 the frozen test says yes. Its first gap is exactly $11^2$, despite ample machine space and time.

**Lowering.** Support up to three columns, one-letter orbit parameters, two states and a verified
identity on high blank arguments at state zero. Longer literals were eligible in search. A winning orbit
outside this compiler's fragment would fail lowering. Registers 1–3 preserve the input low first,
4 holds cursor then $d$, 6–8 the current word, 9 state, 12 blank, 13 result and 15 the return.

| Slots | Prepared Prime image, tag 23 |
| ---: | --- |
| 12 | Read and check tag, follow field, copy three blanks. Loop by null test, two shifts by copy, read, follow, jump. |
| 8 | For each equality branch onward at any mismatch low first, otherwise jump to hit. |
| 12 | For each orbit copy $d$, call common body and test result for hit. Equal parameters share a register. |
| 5 | Allocate and submit yes or no, plus Fail. |
| 17 | Copy blank and three input symbols. Probe $I_0$ on units. Twice branch to comparison on state zero, else probe $I_1$ with blank. Exit false on final nonzero. Compare against $(d,0,0)$ low first, looping on any mismatch. Copy flag and return on either exit. |

The identity $I_0(0,a)=(a,0)$ licenses both high-column skips. In the replacement keep both forward
tables installed as on the prepared side. Replace each inverse probe by two operand copies to 10–11,
a call through 14 and copy back. For each state unroll ten forward probes with literal second cues,
each followed by an equality branch, then jump to the shared Fail. Each of ten shared success blocks copies the matching
literal and returns. Register 0 is reusable after field access. All 200 inverse entries satisfy
$I_q(a,z)=(u,h)\Rightarrow F_q(a,u)=(z,h)$, with each forward row a permutation on first outputs.
Thus the scan always recovers both results and needs no stored inverse facts.

| Image | $C,D,K,V$ | Bits | $0..100$ peak / total ticks | $0..120$ peak / total ticks |
| --- | --- | ---: | ---: | ---: |
| C3a RR with same forward tables | 14,4,300,22 | 5,728 | 10 / 1,000 | fails at 101 |
| Prepared inverse | 54,4,400,20 | 8,576 | 495 / 18,558 | 597 / 25,950 |
| Scan forward | 125,2,200,20 | 7,584 | 3,135 / 99,161 | 3,839 / 142,967 |

All use one paper cell. RR uses C3a §6's reported ticks and 2,144 standalone bits with forward storage
added for comparison. Its truncated key identifies 10 with 101. Both iterative images achieved 121/121,
including the 20 unseen prompts. At 101 they took 535 and 3,368 ticks. At 119 the scan gives
$\Delta=(0,0,3242,-992)$. Over the slice the tick difference ranges from 0 to 3,242 and sums to 117,017.
Prepared execution made 254 calls and 7,353 probes versus 7,607 calls and 40,126 probes for the scan.

Label acquisition and fit took 0.457 s, both assemblies finished by 0.458 s, training replay by 0.522 s
and transfer by 0.550 s, excluding the shared bootstrap. Search ranking mattered. An exploratory unit-cost
fit on the same training rows (0.412 s) chose five negative atoms, using $F(x,1)$ reaching 2 in place
of the two equalities. This entails long walks to overflow. Its prepared image used 8,992 bits and passed
through 120 with peak 3,542 and total 120,719 ticks. It also failed at 121.

## 7. Verification boundary

Python in `/tmp` assembled decoded images and drove a compiled C2 tick loop. A Python interpreter
cross-checked outputs and costs on all training runs of the main images, all Prime transfers and selected
Mul transfers. Each main sweep paired executions of the **same** image with opposite hidden eligibility
and acceptance bits outside the interpreter. Compare PC, all data registers and allocation count every tick,
then full paper, root, stop state and costs. All matched, including six extra raw trials per Mul image
and five per main Prime image covering malformed or out-of-slice inputs. Grade only after execution.

For any fixed raw input and image, equality of instructions and corresponding operands forces identical
observations, probes, edits and resource stops by C2 §1, inductively pairing fresh cells. The argument
covers arbitrary hidden predicate changes. It says nothing about retraining or the provenance of the fields.

The handoff is two separate workloads, their guarded transfers and alternative replays. Neither the cover
ranking nor the path pruning proves optimality or necessity. Only images with proved reachable calls and
successful exhaustive bounded discharge qualify. Failure to find or lower a fit settles only this search.
