**Tentative baseline (audited by orchestrator · Revision 1) · Baseline 86f3a94**

# C3c. Discovering word scans and compositions over public structure

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[Brief](../briefs/C3c-structured-and-unary-discovery.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [C3a](C3-finite-slice-skill-discovery.md) · [C3b](C3b-compositional-skill-discovery.md)

**Result.** A cut through a word can expose a repeatable state transition. A cut through a record or tree
can expose an entire word obligation that an earlier skill solves. Both searches below use solved rows offline.
The first identifies transitions by equal continuations. The second identifies calls by agreement across rows.

The [benchmark](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_c1.py) has **13** distinct families in the requested scope,
counting by public question tag. Unit 1 contributes one, Unit 2 five, Unit 6 five and Unit 7 two.
All passed held-out probes. One legal mixed expression exceeds the skill clock (§6). Printed-factor probes are extra.

## 1. Interface and charges

Assume C1 provenance, effective finite slices and effective acquisition of accepted spellings within a stated cap.
A row contains the raw givens and a nonempty set of acceptable public answers, uniform over realizations.
Use all alternatives where spelling matters. A functional experiment may acquire its unique spelling directly.
Only the offline producer and grader know the subject relations. Preserve public roles when fitting projections.
No computation trace, inferred subanswer, length, padding, operator interpretation or eligibility bit enters the prompt.

Use disjoint successor words, fixed ordered constructor fields and finite binary trees with distinguishable
internal labels and word leaves. The benchmark uses the question label at the root, field slots 0,1,3 and successor 2.
Each written occurrence is separate. The output must have exactly its required shape, with no sharing or extra links.
Check the delivered incidences against the benchmark renderer and grade submitted structures by its acceptance test.
An entry tag test dominates each controller. Internal calls rely on proved format and promise invariants.
A mismatched tag fails. An invalid raw prompt gets no admission signal or correctness guarantee.

Use C2 §4 throughout. Charge 16 data registers including idle ones plus PC, two instruction words and probe latch.
Keep $(A,P,T,L)=(20,192,20000,32768)$ and also test each **whole** advertised run and image against
$(20,192,10000,16384)$. Detached cells still count. Every instruction including each branch and Stop costs one tick.
The Python assembler packs little-endian 32-bit instructions (high five bits opcode, operands from the low end),
then $D$ descriptors, even-padded dense indexes and a shared pool of symbol pairs. Decode the bytes before execution.
With $C$ code slots, $K$ padded positions and $V$ distinct pairs, charge $32(C+D)+16(K+V)$ bits.
Check typed operands, targets, dimensions, offsets and ownership. This is a C2 encoding, with no claim of production byte identity.
Only Probe indexes symbols. Control uses equality, explicit links and charged literals.

## 2. Fold an observed relation

Take $r=1,2$ nonempty input words over one contiguous alphabet of at most 16 symbols. Fix one answer per row,
either a word on that alphabet or a terminal label. Try printed then opposite traversal and each possible blank $d$.
In traversal order pad at the end. Decode by stripping terminal blanks down to one symbol and restoring printed order.
Require lossless round trips on every field. Let $W$ be maximum training input width.

For words try $k=0,1,2$ in order and $p=0,\ldots,k$. Put $f=k-p$, $H=W+f$.
Encode inputs to $H$ and answers to $H+p$, rejecting overflow. Require the first $p$ answer symbols all equal $d$.
Set them aside and zip the remaining channels. Thus a fixed prefix in traversal order costs $p$ explicit emissions,
and $f$ extra input events can drain state. For labels use $p=f=0$ and retain the label after the last event.

At depth $i$ summarize each observed zipped prefix $u$ by the **set** of its remaining suffixes with terminal label
(or a common end marker). Keep support exactly. An edge on $e$ leads to the left derivative by $e$ since
$R_{ue}=\{v:ev\in R_u\}$. Equal residuals therefore have identical outgoing labelled continuations.
Unequal sets are distinguished by their symmetric difference. This proves minimality for reconstructing that cut only.

For $s$ from the maximum layer width through 8, inject each layer's classes into $[0,s)$ by $\lambda_i$.
Fix the root to 0 and a word's terminal class to 0. Try the shared start first, then a separate first-event table.
For every edge $c\xrightarrow{(x,y)}c'$ impose
$$
F_{\lambda_i(c)}(x)=(y,\lambda_{i+1}(c')).
$$
Here $x$ is the input tuple. At a separate start use $F_*$ at depth zero only. For a classifier omit $y$,
store a dummy first payload component and assign $G(\lambda_H(c))$ the residual's label.
This scanner requires every state to receive a final label, hence $s$ equals terminal width in the classifier search.
It can miss classifiers needing several distinguishable states with the same final answer.

Reject conflicts, incomplete tables and failure of blank stability. Require $F_0(d^r)=(d,0)$ for words
and identity on $d^r$ in every recurrent classifier state. Each table, including any start table, needs observed
evidence for every cue. Try classes by first lexicographic prefix and fresh state names in first-use order.
Prune by edge count and conflicts. Test the first complete fold of each codec at actual lengths, keeping the first fit.
For layer widths $w_i$, at most $\prod_{i=1}^H(s)_{w_i}$ assignments per start choice precede pruning,
where $(s)_j$ counts injections. The alphabet limit bounds each probe axis. The state cap controls search separately.

**Lowering and proof.** Follow printed cursors or reverse each field onto paper. Emit the prefix, then read one
symbol per live cursor with blank for exhaustion. Dispatch by state to a unary or binary probe, prepend any emission
and repeat through the longest input plus exactly $f$ blank events. Test word reset, trim and reverse links if needed.
For a label, probe $G$ once and allocate the singleton. Charge the start distinction as a separate control value and table.
Induction on edges gives the assigned states and observed emissions through $H$. With labels, blank stability permits
early exhaustion. With words, test the shorter run separately since reaching zero later need not imply earlier reset.
Retain the original obligation through scratch work. On a verified spelling its emitted prefixes constrain the open
word without excluding truth. A terminal label discharges only at the end. Folding alone proves no extrapolation.

## 3. What the scans learned

Use the complete width-two box of pairs for comparison and all 100 words through width two for rounding.
For hours use the 80 numbers below 100 whose last symbol is neither 2 nor 5, reserving 12 and 25.
For each shift use all ten singletons. For a constant public field specialize on its observed spelling and check
every symbol and the final null online. The two shortcuts keep the printed second word and tag 24 in separate images.
The unit questions have one field. No factor is appended to them.

All winners traverse in reverse with blank 0. Trials count codecs through first success. Attempts count partial
layer injections after symmetry pruning. Fit times in milliseconds exclude row generation and binary replay.

| Scan | Trials / attempts | Layer widths | Edges by layer | $p,f$ | Fit ms |
| --- | ---: | --- | --- | --- | ---: |
| Order | 11 / 2 | 1,3,3 | 100,300 | 0,0 | 40.674 |
| Round | 62 / 7 | 1,2,2,1 | 10,20,2 | 0,1 | 2.083 |
| Metres | 66 / 1 | 1,1 | 10 | 2,0 | 0.799 |
| Hours | 65 / 3 | 1,6,6,1 | 8,60,6 | 1,1 | 2.788 |
| Printed ×10 | 63 / 1 | 1,1 | 10 | 1,0 | 1.069 |
| Printed ×100 | 66 / 1 | 1,1 | 10 | 2,0 | 0.802 |

**Post-fit certificates.** Check the following identities on every stored transition after interpreting the digits.
Order starts at equality. Equal cues retain the previous label, unequal cues replace it by their own order.
Thus the most significant unequal pair seen determines the label. Three distinct answers require three final states.
The shift tables copy their cue. Each prefixed blank contributes one low zero, and trimming handles the zero word.
Hours gives $6a+q=u+10q'$ on all 60 cells, with $q=0,\dots,5$. Multiply by place weights and telescope.
The flush emits the remaining carry and resets. The prefix contributes the other factor of ten.

Round learns $F_*(a)=(0,[a\ge5])$ and $a+q=u+10q'$ on its two recurrent tables.
Hence it emits a zero unit and adds the first flag to the remaining high word, including overflow.
**Two recurrent states require three effective configurations.** On cue 1 the first step, ordinary step and carry
step must emit 0, 1 and 2 respectively (compare 1, 10 and 15). A homogeneous two-state synchronous emitter
with that alignment cannot do this. The first table is inferred by the same edge equations and paid in full.

| Image | Train + unseen | $C,D,K,V$ | Bits | Peak cells / ticks |
| --- | ---: | --- | ---: | ---: |
| Order | 10000 + 6 | 45,4,304,6 | 6528 | 15 / 198 |
| Round | 100 + 9 | 41,3,30,11 | 2064 | 15 / 171 |
| Metres | 10 + 4 | 40,1,10,10 | 1632 | 16 / 139 |
| Hours | 80 + 6 | 53,6,60,60 | 3808 | 16 / 193 |
| Printed ×10 | 10 + 4 | 45,1,10,10 | 1792 | 9 / 93 |
| Printed ×100 | 10 + 4 | 51,1,10,10 | 1984 | 10 / 99 |

All passed. Examples include $99<100$, $1000>999$, seven-digit equality, $195\mapsto200$ and $9995\mapsto10000$.
$99\mapsto100$ is training. Twelve metres gives 1200. Hours gives 720, 1500 and 6300 on 12, 25 and 105.
Both shortcuts transferred to 9999 and rejected a different factor. The cell proofs cover wider values conditional
on resources. At seven input digits these scans need at most 16 cells and fewer than 500 ticks by inspection
(two reversals at $7m+2$ each, at most nine steps of at most 30 ticks, trim and fixed overhead).

## 4. Synthesize calls by columns

Freeze typed partial word operations, their C2 bodies and their extension proofs before fitting a new task.
Use a column of spellings indexed by training prompt for each public field path. A call applies the same operation
pointwise to operand columns. Reject any undefined use. Retain an output tuple only if it belongs jointly to each
row's answer set. This prevents mixing individually valid fields from incompatible answers.
The hypothesis space distinguishes fixed constructor shapes from recursive ones by public syntax alone.

**Preparation.** Refit C3a on all 10,000 width-two forward triples (70.978 ms). Project each fitted cell
$(a,b)\mapsto(z,r)$ at state $q$ also as $(z,a)\mapsto(b,r)$. Check both dense directions and all 5,050
promised differences offline. The cell equation $a+b+q=z+10r$ gives both the sum and $z-a-q=b-10r$.
Refit C3b §2 on the width-two product rectangle using just the forward pair. Of 440 action vectors, 76 edges
and 84 extension trials, two folds survived 18,092 row comparisons (85.241 ms). Freeze the first.
It reads the second word as printed, inserts the learned blank between paths and calls the in-place Add action
through a learned suffix index. C3b §3's prefix induction licenses the path evaluator used during synthesis.

**Word representation.** Also freeze a reversible codec on short blocks. Fit C1 canonicalization on all 110
one- and two-symbol words by trying each edge and each blank for stripping to a singleton minimum.
Only left and 0 agree throughout (20 trials, 0.227 ms including inverse checks and assembly).
At given width, filling that edge back to width recovers each original block. This agrees with the Add codec.
Expose this action on a public window. Skip 0–2 successors, take up to one or two symbols, require nonempty,
then normalize or fill to the requested take width. The same 20-slot routine reads at most two labels,
tests for a missing second symbol and for blank, and builds a fresh result. It receives cursor, skip, take
and destination width in registers 1,2,4,5 and returns the chain in 6. Every call pays for its arguments.
This is a representation skill. Using it gives no evidence for an arithmetic prerequisite.

**Fixed shapes.** Require a common output constructor skeleton. First seek a plan using representation calls only.
Try one block of rows, then each split by one public field having exactly two observed lengths.
Implement the split by following the smaller length and testing null. Prove the supported lengths offline.
For each output leaf try a common answer literal or a common observed prefix of length 0–2 followed by
one window on any input path. Each prefix must leave a nonempty suffix in some accepted spelling on every row.
Filter each leaf by projected answers, join the survivors within a block, then combine valid blocks.
Minimize blocks, total window calls, literal symbols in that order. Use enumeration order for ties throughout.

| Task | Partitions / blocks tried | Windows + literals | Leaf joins tried / valid | Plans | Fit ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Expand | 1 / 1 | 48 + 1 | 6 / 6 | 6 | 0.879 |
| Fraction to decimal | 3 / 5 | 360 + 0 | 6 / 6 | 3 | 1.040 |
| Decimal to fraction | 2 / 3 | 144 + 4 | 24 / 12 | 27 | 1.121 |

For each row enumerate all 90 expanded or 110 corresponding fixed-format answers offline.
The winning expansion places singleton windows 0 and 1 around the observed literal 10 as $(a\times10)+b$.
The forward decimal plan splits on denominator length, prefixes the observed zero and point, and takes the numerator
at width one or padded to two. The reverse splits on word length, skips two symbols, normalizes the tail and
supplies the respective observed literal 10 or 100. Value equality allows multiple answers, including for zero.

**Word calculations.** Where no routing plan fits, try straight-line programs of zero through two calls.
Sources are whole field paths, then observed words of length at most two occurring on at least two distinct rows
among inputs and outputs, in shortlex order. Append a fresh result after each call. Try each frozen operation
in library order and all ordered source indices including repeats. Here the library is Add, Sub, Mul.
A unary entry would take one index. For $n$ initial sources and arities $r_j$ there are at most
$\prod_{i=0}^{h-1}\sum_j(n+i)^{r_j}$ length-$h$ schedules before output selection.
Skip a second call independent of the first if the first matches no output. Such a first call would be dead.
For singleton target columns take the first matching source for each leaf. Enumerate the first successful depth
fully and choose its first hit. This minimizes calls in this grammar. Compiler rejection gives no global lower bound.

| Task | Failed windows | Sources | One / two call trials | Hits | Search ms | Selected output fields |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Regroup $(t,u)$ | 72 | 10 | 300 / 16398 | 4 | 39.538 | $t-1,u+10$ |
| Sum $(a,d),(b,d)$ | 96 | 8 | 192 / 0 | 2 | 0.339 | $a+b,d$ |
| Times $(a,d),w$ | 72 | 9 | 243 / 0 | 2 | 0.395 | $aw,d$ |
| Improper $(w,a,d)$ | 72 | 9 | 243 / 12558 | 4 | 23.357 | $a+wd,d$ |

Each task also tries the empty plan. Counts give distinct trials per depth. Times include prefix regeneration.
Failed routing took under 0.14 ms each. The selected programs above imply the benchmark relations directly.
Sub is defined by positive $t$. No input requires lowest terms. Training augments the benchmark seeds as follows.
Regroup adds $(4,0),(6,0),(1,7),(8,1)$. Sum adds $(a,b,d)=(0,6,2),(5,0,3),(2,2,4)$.
Times adds $(a,d,w)=(3,4,0),(0,3,7),(4,3,5)$. Improper adds $(0,1,2),(2,0,3),(3,4,5),(1,1,7)$.

## 5. One recursive binding, finite control

For a binary tree with word leaves try all maps from observed internal tags to prepared binary operations.
Evaluate from the leaves, checking only the final answer against the row. No internal values are training labels.
Require a unique surviving binding here. For each of MixedExpr and expanded-to-standard the two benchmark seeds
plus two further rows selected the same sole map of nine, $32\mapsto\mathrm{Add},33\mapsto\mathrm{Mul}$.
The extra trees were $5+7\times8$, $6\times4+9$ and the expansions of 49 and 10 respectively.
Fit took 0.146 and 0.093 ms. Structural induction with the two operation contracts now proves the expression value.

In all arithmetic controllers register 0 keeps the prompt, 12 stays null, 1–2 pass arguments and 3 receives
a fresh word. Register 15 holds the sealed return, 11 the nested Add return in Mul. Calls preserve 13–14.
For records these hold up to two results. Reload field paths, construct literals, copy projected public words
to fresh paper and link the output constructor. Reject any unsupported sharing, depth or register requirement.
Induction over calls gives the fitted columns, with the original obligation live until submission.

For trees use 13 for the deepest frame and 14 for the first. Allocate one paper cell per internal occurrence,
labelled by its observed operator, with up, down and left-value links. Descend left. Copy a leaf to owned paper.
On return to a frame with no left value, install the result there. Recover the right child by starting at the public
root and walking down the active frames, following left when the saved value is null and right otherwise.
Stop at the deepest frame. On return with left present, take both results, pop, dispatch the saved tag by equality,
call the bound routine and propagate its result. At empty stack submit. Stale down links below the top are ignored.
Thus the active path always describes the pending contexts. Retracing follows exactly one public child link
per active frame at each switch to a right subtree. No frame stores a prompt reference or a return PC.

## 6. Frozen replay, limits and C5

Standalone images include dispatch, dependencies and exits. Counts below separate fitting prompts and disjoint tests.
Formatting holds out the benchmark tests and both format endpoints. Contract and Regroup test all remaining prompts.
These five rows cover their entire domains. In general require discharge and resource checks throughout a claimed
slice by exhaustive replay or proof. The finite searches can fail even when a feasible program exists.

| Task | Train + test | Bits | Peak cells / ticks | Immediate prepared actions |
| --- | ---: | ---: | ---: | --- |
| MixedExpr | 4 + 4 | 8640 | 38 / 1853 | Add, Mul |
| Expand | 86 + 4 | 1440 | 6 / 38 | Window twice |
| Contract | 4 + 86 | 8640 | 15 / 242 | Add, Mul |
| Regroup | 6 + 84 | 9216 | 14 / 169 | Add, Sub |
| Sum | 5 + 2 | 5824 | 17 / 181 | Add |
| Times | 5 + 3 | 7776 | 15 / 926 | Mul |
| Improper | 5 + 2 | 7968 | 25 / 351 | Mul, Add |
| Fraction to decimal | 106 + 4 | 1824 | 4 / 34 | Window |
| Decimal to fraction | 106 + 4 | 1856 | 6 / 41 | Window |

All passed, including $(3,4)\mapsto(2,14)$ in training and $(5,9)\mapsto(4,19)$ held out.
Additional tests were $123+45\times6$, $12\times34+567$, $99\times99+123\times45$,
$999/1000+1000/1000$, $(999/1000)\times1234$ and mixed $(100,99,100)$.
Two further trees **outside** the benchmark syntax, $(123+45\times6)(7+8)$ and $(99+1)(4+5)+12(3\times4)$,
gave 5895 and 1044 at 38/1096 and 49/1348 cells/ticks. A legal sum of two $9999999\times9999999$
products takes 116 cells and 19,022 ticks. It answers under the global meter but fails the 10,000-tick skill gate.

**Fraction bounds.** In Times and Improper the multiplicand and driver widths satisfy $m\le4,n\le7$.
After driver digit $j$ the accumulator has at most $m+j$ cells by the prefix bound and monotone addition.
Each of at most nine actions there costs at most $13(m+j)+11$ ticks including path control, plus four
per newly extended cell. Extensions total at most $m+n$. Allow $7m+2$ for reversal, $7n+2$ for
driver and seed, $11(m+n)+3$ for finishing. Thus Mul costs at most 7,497 ticks and $2m+n$ cells.
One Add through width 11 costs under 500 ticks and at most 34 cells by §2. Record code and copying
cost under 100 ticks and five cells at denominator width four. These bounds cover all three fraction plans.

**Joint solve.** Link Add, Sub, Mul, MixedExpr, Regroup, Sum, Times and Improper in this dispatch order.
Inline word copies need $(C,D,K,V)=(267,5,410,20)$, 15,584 bits, with descriptors out of eight-bit range.
Sharing one copy subroutine across three record exits gives $(251,5,410,20)$, 15,072 bits.
This fills all 256 low slots in the code-first layout. The eight-bit restriction applies to descriptor addresses.
Replay from blank using benchmark seed plus held for Add, Sub and Mul and the table above for the five composites.
In dispatch order the eight tick totals are 1245, 642, 3246, 5092, 15410, 741, 1907 and 1877.
Peak use is 38 cells and 1866 ticks per prompt. Mul calls the certified in-place Add action 57 times on its own rows.

Price one mandatory joint atom, one rehearsal per skill using its observed direct supports and one deployment
per task requiring its head. Charge linked ticks twice, plus one per skill and one per strict ordered pair.
Faithful C5 returned **OPTIMAL**, objective and bound $2(30160)+8+10=60338$.
Compilation took 0.002366146 s, solver time 0.001342243 s and the full call 0.209602 s.
Independently closing the nine direct edges and reducing the order gives seven covers and depth three.
The covers are Add → {Mul, Regroup, Sum}, Sub → Regroup and Mul → {MixedExpr, Times, Improper}.
MixedExpr and Improper each call Add directly as well. These two edges are transitive.
This fixed catalogue tests support accounting. It cannot establish necessity across alternative implementations.

**Controls.** Refit after $d\mapsto9-d$ and swap the two expression tags. Blank becomes 9, the binding reverses,
and the renamed images pass 86 hour and ten tree runs. Pair fixed-image executions with opposite hidden eligibility
and acceptance on two valid prompts, an absent field, an out-of-alphabet cue, an unknown tag and paper exhaustion.
All six pairs agree tickwise on PC, instruction, registers and paper and on final output and costs.
Indeed, equal public states force identical instructions and observations, pairing fresh cells even on malformed inputs.
This leaves provenance separate. The temporary Python run took 1.966 s with the prescribed interpreter and CP-SAT path.
