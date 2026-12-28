**Tentative Stage-1 baseline (C3a: direct relational quotient discovery; audited by orchestrator) · Baseline ecf72e9**

# C3. Discovering skills by factoring finite relations

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[Question](../briefs/C3-finite-slice-skill-discovery.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [Reconnaissance §5A](R0-relational-cognition-recon.md)

**Claim.** Cut a verified finite relation at a public observation boundary.
Histories can share a continuation when their remaining relations coincide.
Try reusing the resulting interfaces across positions and choices of given ports.
Compile the alternatives and retain only images that discharge every prompt within budget.
The set can be empty. Even decidable finite tasks can exceed C2's description capacity.

The concrete search handles nonempty successor words, with two compilation rules governed by response shape.
A word to be built can participate in the same cuts as the givens. A literal decision can terminate a cut.
This domain-independent search has a restricted scope. It excludes general graph traversal and arbitrary program induction.
The experiments use separate workloads and images. All three word modes share one image.

## 1. What may cross the boundary

Require effective enumeration of the exact C1 public slices, the formats and a total offline test $V(p,a)$
of C1 acceptance, including uniformity over realizations. Apply C1's independent provenance audit first.
Here the raw root bears the printed template tag. Its field slots in printed order point to the first characters
of the given words. Each occurrence exposes its label and successor only. There are no length or alignment handles.
The template reconstructs punctuation, blanks and roles uniquely. One occurrence per written character,
disjoint fields, canonical spelling and no variant selection make this reversible.
Submit a successor word or one isolated Boolean. Promises filter the offline enumeration only.

Obtain a finite relation by testing bounded format spellings. No success within the cap means search failure.
For the functional word formats below take the first success in shortlex order.
Record a solved row in *relation port order*, forgetting which field was open. Keep the public routing of each mode.
Pool rows only for the same relation and compatible port formats. A projection does not enlarge a task's slice.
For Decision record the given word and its truth label from the offline test. No evaluator code enters fitting.

## 2. One operation on relations

For a finite relation $E\subseteq X\times Y$ at a chosen cut put
$$
R_x=\{y:(x,y)\in E\},\qquad x\sim x'\ \Longleftrightarrow\ R_x=R_{x'}.
$$
Use exact sets including support. Missing observations do not certify negative answers.
The quotient followed by membership in the selected residual reconstructs $E$.
Any deterministic summary from which the full residual can be recovered separates unequal residuals
(by a distinguishing element of the symmetric difference). This minimality is local to the cut and the observed relation.
A promise, another order or a different output contract may permit a smaller answering program.

For ordered events, split after each prefix $u$. Reading $e$ changes $R_u$ to
$\{v:ev\in R_u\}=R_{ue}$, hence each supported edge is well defined on classes.
For a rectangular decision block, take one coordinate as $X$ and the other coordinate **together with the answer**
as $Y$. Grouping equal answer vectors is exactly the same operation. A constant residual can close immediately.

Search over cuts, encodings of their classes and reuse of their transition functions.
Expose skills at complete transfers (advance a residual or determine an answer).
Each needs an observable entry, supported calls, a declared effect on the remaining obligation and a charged implementation.
Keep register shuffles, projections and loop plumbing internal. Recurrence of an instruction string earns no skill.
Share an implementation only with matching interfaces and equal actions, including exits, on its claimed support.

## 3. Frozen search and cost model

Use C2 §4 throughout, with $(A,P,T,L)=(20,192,20000,32768)$ and
$(a,p_*,t,\ell)=(20,192,10000,16384)$. In a storage sweep intersect both bit caps with the stated budget.
Count the complete image and the entire enclosing run against **each** supported skill ceiling here.
This conservative test includes callers, failed tests and all paper, even detached cells.
All 16 data registers count, plus PC, two instruction words and probe latch. Start with only the root in register 0.
Use symbols 0–9 for the public alphabet, 10 and 11 for no and yes, 20–23 for the printed modes in experiment order.
Symbol 127 is miss. State and class IDs can reuse symbols in separate registers. Handles are opaque.

Use C2's 32-bit instructions and descriptors, eight slots per cell, 16-bit positions and pair payloads.
Place $C$ instructions then $D$ descriptors ($C+D\le256$ here), then row-major indexes and a common payload pool.
Count holes, round each index up to an even number of positions and intern identical ordered pairs.
For padded position count $K$ and distinct pairs $V_c$, charge $B=32(C+D)+16(K+V_c)$ bits.
A unary probe uses a fixed second cue. Check dimensions at most 16 per axis, typed operands and address ranges.
Python interprets decoded instructions, descriptors, offsets and payloads. The bit count is the C2 encoding cost.
Each instruction takes one tick including branches, jumps, failed operations and Stop.

For each fitting image replay from blank on the entire training workload. Reject any wrong or unresolved answer,
unsupported transfer or budget excess. Minimize $(\sum_p T_p,B)$ lexicographically with generation order for ties.
Equal weight per public prompt is an explicit operational comparison. Retain alternatives for different weights and budgets.
This gives a winner only among generated programs. Freeze the search and compiler before transfer testing.

## 4. Reusing a cut across positions

Fit a ternary Unique relation on a common contiguous alphabet $\Sigma$, $|\Sigma|\le16$, two given fields per mode.
Use an answer search horizon of maximum given width on the slice plus one.
Let $H$ be the longest **accepted** field including answers. Fix these search limits before fitting.

1. Try both common chain orders (as printed, opposite), each with every $d\in\Sigma$ as blank.
   Extend each traversal at its end with $d$ to length $H$. Decode by stripping terminal $d$ while length exceeds one,
   then undo the traversal. Demand exact round trips on every training field.
   Zip the three traversals. An event is now an observed triple of symbols.
2. Form §2 classes separately at every depth $0,\dots,H$ using all pooled rows.
   Record the supported edges $(c,e,c')$ between adjacent layers. Number classes by first lexicographic prefix.
3. For state counts $s=1,2$ try every injection of each layer's classes into $[0,s)$,
   fixing both singleton endpoint classes to 0. Reject $s$ if any layer is too wide. For every edge, in **every** mode
   with printed ports $i,j$ and open port $k$, impose the same equation at every depth $h$,
   $$
   F_{ij\to k}(\lambda_h(c),e_i,e_j)=(e_k,\lambda_{h+1}(c')).
   $$
   Reject conflicting values, any unfilled cell of $[0,s)\times\Sigma^2$ in any mode,
   or $F(0,d,d)\ne(d,0)$. No guess fills an unseen transition.
4. Try both physical cue orders independently per mode. Transpose table axes and route fields accordingly.
   Intern equal tables, then equal ordered vectors of table references indexed by state.
   Share field loaders for equal permutations and one loop for all modes. Compile and replay each choice.

**What this establishes.** Induction on training prefixes gives exactly the assigned state and open symbols
for the $H$ events of each accepted row. Folding layers may license additional paths.
The online loop has no $H$ counter. Process through the longer given, using $d$ for exhausted cursors,
then process one all-blank input pair, require state 0 and decode. This allowance of one extra output symbol
is a hypothesis checked by replay. Stability at 0 does not imply reset from every state.
Shorter runtime streams and arbitrary extensions need separate evidence.

**Slice contract.** For a prompt of maximum given length $k$, use the same codec at length $k+1$.
Read the length-$i$ emitted prefix offline by reversing the labels from the current output head.
Initially leave the obligation unrestricted. After any emission keep precisely the pairs $(w,x)$ admitting
a legal spelling of $x$ in $w$ of length at most $k+1$ whose traversal encoding extends the emitted prefix.
Each emission refines this constraint. Successful replay proves retention at every cut for Unique
because decoding strips only trailing blanks and re-encoding the submitted word recreates the entire stream.
The state selects a transition and need not identify a full residual across depths.

**Compilation.** In printed order take public cursors directly. For opposite order push each chain to paper.
Always prepend output cells. Strip blank heads down to one cell, then reverse the surviving links in place
only if emission was in printed order. These are implementations of the codec for arbitrary labels.
Neither traversal direction, padding value, number of states, state updates nor inter-mode sharing is supplied by Add.

## 5. Decimal falsifier

Use exactly C1's ordered modes $x+y={?}$, $x+{?}=z$, $z-y={?}$, including zero, shorter words and both promises.
The offline predicate reads canonical words and checks $x+y=z$. With **given** width at most two,
shortlex search through width three made 1,000,000, 171,700 and 171,700 predicate tests respectively.
All 20,100 prompts yielded 10,000 distinct triples. Three-character sums occur as answers only.
No width-three given, evaluation score or supplied local arithmetic fact entered search.

Nineteen of twenty codecs failed round trip. The survivor traversed in reverse with blank 0.
At $H=3$ the four layers had $(1,100,10000,10000)$ prefixes and $(1,2,2,1)$ classes.
The interior layers’ residual sizes were $(100,100)$ then $(1,1)$. Edge counts were $(100,200,2)$.
One state failed the cut bound. Three of four two-state labellings conflicted. The survivor used $(0,1)$
at both interior cuts. As a control, refitting after renaming every symbol $d\mapsto9-d$ learned blank 9
and conjugated all 600 directional cells exactly, leaving the state names unchanged.

For reproducible layout, visit modes in order, swap bits lexicographically (0 keeps printed order).
Emit loaders in first-use order, jumping to common initialization except on the last.
Sort table vectors by increasing number of modes using each vector, ties by first use. Test their tags except the default last group.
Lay the groups in reverse order, test state 0 for two-state groups, lay probes in descending state order.
Jump to the common push after each probe except the last. All eight images passed training.

| Swap masks | $C,D,K,V_c$ | Bits | Total ticks | Peak ticks in mask order |
| --- | --- | ---: | ---: | --- |
| 000, 111 | 61,6,600,20 | 12,064 | 1,892,792 | 109,109 |
| 011, 100 | 64,6,600,20 | 12,160 | 1,902,792 | 109,109 |
| 001, 010, 101, 110 | 58,4,400,20 | 8,704 | 1,877,652 | 106,107,107,106 |

**Frozen 001.** Both inverse modes now use the very same two tables with cues (known addend, total).
The forward pair and inverse pair share payloads. A direct C2 whole-prompt index for just the 90 by 90
two-character forward givens already costs at least $16\cdot8100=129600$ bits in positions alone,
even granting free addressing. This comparison concerns literal lookup, with no lower bound claimed for other programs.

| PC inclusive | Decoded winner, in execution order within each block |
| --- | --- |
| 0–9 | Read tag, three equality branches, fail. Two field follows per loader, first loader jumps. |
| 10–24 | Twice loop over test null, read, allocate, link, copy head, follow, jump. Copy initial state. |
| 25–35 | Set empty. Per cursor set blank, test null, if present read, follow and clear empty. |
| 36–45 | Test forward tag, test state in selected group, probe pair (output, next state), jump unless falling through. |
| 46–50 | Allocate, link, copy output head. Loop if nonempty, fail on nonzero final state. |
| 51–57 | Read, stop on nonblank, follow, stop on null tail, copy head, jump back. One shared Stop. |

Register 1 holds tag, 2–3 field cursors, 4–5 stacks, 6–7 label and fresh cell or tail,
8–9 cues, 10 state, 11 output, 12 empty flag. Initial heads are null. Unknown tags fail in five ticks.
For lengths $m,n$, $k=\max(m,n)$, let $j$ count iterations except forward with incoming state zero,
including the extra iteration in the same rule. Let $J$ charge six per stripped head then two on nonblank or four on lone blank.
Counting the blocks gives $P=m+n+k+1$ and $T=e+5+10(m+n)+12(k+1)+j+J$, with $e=(5,6,6)$ by mode.

| Given width cap | Mode | Correct / tested | Peak $P,T$ | Total ticks | State 0 / 1 probes |
| --- | --- | ---: | --- | ---: | ---: |
| 2 | Forward | 10,000 / 10,000 | 7,95 | 898,282 | 20,450 / 9,450 |
| 2 | Each inverse | 5,050 / 5,050 | 7,106 | 489,685 | 13,070 / 2,025 |
| 3 | Forward | 1,000,000 / 1,000,000 | 10,128 | 122,096,332 | 2,545,400 / 1,444,500 |
| 3 | Each inverse | 500,500 / 500,500 | 10,145 | 64,999,435 | 1,551,395 / 445,500 |

The inverse modes independently gave identical statistics. Python checked both cost formulas on every run.
Both bounds used the same JSON image with SHA-256 `88675e9119e97c0253a2c7b5795df49d00790594b64abc502bde39b21aefb55e`.
The larger slice includes the smaller. Each inverse visited only 45 of 100 state-1 positions at width two,
then all 100 at width three. Projecting complete relation events supplied the other entries.
All 400 positions were exercised across the larger workload with zero misses.

**Local certificate, checked after fitting.** On all 400 stored cells, for cues $a,b$, incoming $q$ and result $(u,r)$,
the forward pair satisfies $a+b+q=u+10r$ and the inverse pair $b-a-q=u-10r$.
At PC 25 the skill takes the live stacks, output, tag and state on controller-reachable entries.
The tag guard dominates entry. Null tests implement the boundary cases. The dispatch selects by tag and state alone.
One iteration consumes one symbol per present stack, prepends $u$ and replaces $q$ by $r$.
It exits back to PC 25 or, on the terminal event with state zero, to PC 51. The reset failure resolves no task.
After $i$ iterations let $U_i$ be the emitted low part, and $A_i,B_i$ the low input parts with blank extension.
Then $A_i+B_i=U_i+10^i q$ or $B_i-A_i=U_i-10^i q$ by multiplying each cell equation by its place weight.
Thus narrowing the open value modulo $10^i$ to $U_i$ retains the true singleton. Unread stacks represent the remaining givens.
The inverse promise precludes a negative difference and hence a final borrow after both givens.
The extra event and checked zero state give exact equality. Trimming preserves value and yields canonical spelling.
This proves a common local effect independently of the names assigned by the fit.

## 6. Literal answers and a change of strategy

For a Decision on one chain, seek the least $h=0,1,2$ making the answer constant on each
truncated key $w[:h]$. Short words retain their length. At depth $h$ there is no further end test.
The observation horizon here is one probe's arity, a search restriction independent of the predicate.
Emit a literal for depth zero. Otherwise split observed key lengths by a null test when needed.
Use a unary table for singletons. Require a full rectangle of observed two-symbol keys if present,
with all cue spans at most 16. Compute §2 residual classes on both axes of that rectangle.

Generate the Cartesian product of the following choices per axis in the indicated order.

- **R** retains the raw symbol.
- **Q** maps it by unary probe to its class ID. Number distinct vectors in order of first symbol,
  moving constant classes to the end stably. Store pairs (ID, 0).
- **E** applies when constant and nonconstant classes coexist. Store the answer as the second component
  for each constant class. Test those IDs and exit directly with that component. Only other classes continue.

Run E projections first, then Q, first axis first within ties. Probe the remaining rectangle on the resulting cues.
Two keys mapped to the same pair have equal answers by changing one coordinate at a time within its class.
Early discharge uses a vector constant over the entire opposite axis. These are the local transfer proofs.
The represented constraint at each cut is the set of rows consistent with the observed key or its retained summary.
Each reachable continuation contains the actual row and preserves its truth label. At a leaf the label is forced.
A public tag test guards the whole skill. The shorter-key branch and class tests select its exits.

**Prime.** Use all canonical words for $0\le n\le100$ with the C1 Decision literal as label.
Only the offline evaluator tested $n\ge2$ and absence of an exact divisor in $2,\ldots,n-1$.
Depths zero and one failed. Depth two yielded 100 keys because 10 and 100 agree.
The $9\times10$ block has six row classes and five column classes.
One column class $\{0,2,4,5,6,8\}$ has constant answer no. No row class is constant.
The fit found this set entirely from equal vectors. It applies only after observing a second character.

In all six images read and compare tag (mismatch reaches Fail on tick three), follow field, read first,
follow and test for null. On null probe unary, allocate and submit. Otherwise read second, apply the chosen
projections and tests, probe unless already determined, allocate and submit. Each branch has its own allocation and Stop.
There are 14 base slots including Fail. Each projection adds one slot and each constant exit test one.
Each image returned 25 yes and 76 no, all 101 correct, with $A=20$, peak $P=1$ and no misses.

| Axes | $C,D,K,V_c$ | Bits | Max ticks | Total ticks |
| --- | --- | ---: | ---: | ---: |
| RR | 14,2,100,2 | 2,144 | 10 | 1,000 |
| RQ | 15,3,66,7 | 1,744 | 11 | 1,091 |
| RE | 16,3,56,7 | 1,616 | 12 | 1,127 |
| QR | 15,3,80,8 | 1,984 | 11 | 1,091 |
| QQ | 16,4,60,8 | 1,728 | 12 | 1,182 |
| QE | 17,4,54,9 | 1,680 | 13 | 1,163 |

**Budget proposition.** With other limits fixed, comparing feasible rows proves the winner is RR from 2,144 bits,
RQ at 1,744–2,143, RE at 1,616–1,743 and none below 1,616.
Python swept caps 32,768, 1,800, 1,650 and 1,600. In RR all 91 longer prompts take the binary lookup.
In RE a learned single-coordinate decision settles 55 of them. The other 36 each visit a different position of the $9\times4$ residual table.
Hence the cap changes actual control flow and which associations must be retrieved. Both methods retain bounded facts.

**Exact horizon.** Sweeping the prefix sufficiency test over bounds 0 through 101 first fails at 101.
The public words 10 and 101 force opposite answers after the identical two observations.
No function of that truncated key can succeed there. The generator returned zero images.
Other filters such as rectangular support can fail separately at smaller bounds.
This establishes no C2 impossibility. This search has no repeated decision scan or generated arithmetic subcalls.
It discovered neither a sieve nor trial division. Whether bootstrapping is needed for those methods remains open.

## 7. Guarantees and handoff

**Termination.** For $M$ prompts and at most $W$ answer candidates per prompt, acquisition takes at most $MW$
terminating tests. For $R$ solved rows, explicit prefix/suffix storage takes $O(RH^2)$ symbols per codec.
For $m$ word modes and cut widths $r_i$ of the codec maximizing the sum below, at most
$$
2|\Sigma|\,2^m\sum_{s=1}^2\prod_{i=1}^{H-1}(s)_{r_i}
$$
word layouts arise, with falling factorial $(s)_r=s!/(s-r)!$ for $r\le s$ and zero otherwise.
There are at most nine decision layouts. Each image costs at most $MT$ interpreter steps for training.
Layer assignments alone can grow exponentially with depth. The finite bound gives no practical scalability guarantee.

**Soundness.** The cut proofs justify the local transfers on their stated supports. In general, check claimed
entry and exit readings on every reachable invocation, including the terminal event, or prove them by induction.
Keep the original obligation live through scratch operations. Require actual C1 discharge on every final spelling.
Determinism and exhaustive replay then imply coverage and the measured maxima on that exact slice.
An empty result witnesses only exhaustion of this search. A new bound requires new evidence.

**Firewall.** The interpreter receives the image, public structure and meters alone. For fixed raw input and image,
pair corresponding handles. Instruction, equality outcome, observed slots, probes, edits, fresh allocations and resource stops
agree inductively by C2 §1. The argument includes malformed inputs and arbitrary hidden verdict changes.
Python paired runs with opposite offline eligibility and acceptance and changed expected spelling, grading only after execution.
It compared tick, PC, instruction and operands, all data registers and allocation count at each step,
then final paper, submitted root, output and costs. All 20,121 and 2,001,021 Add pairs and 648 Prime pairs matched,
including seven additional raw trials per mode, bound and image (among them absent fields, oversized words and unknown tags).
The comparison tests runtime isolation. It cannot establish provenance or invariance under retraining.

**For Sol and C5.** Preserve the enumerator, verifier and search settings offline. Export the frozen C2 image,
layout and calibration, supported entry PCs, guards, register readings, local certificates and per-prompt replays.
Index the traces by image, public mode, bound and raw prompt. Include misses, edits, live costs and unresolved exits.
Keep acceptance evidence separate. Retain alternative controllers with their own footprints, including the unshared layouts.
For a preparation comparison regenerate and replay both controllers on identical prompts from blank at the same caps,
holding other preparations fixed. Report feasibility and C2 §5 deltas only for paired successes.
No prerequisite, necessity claim or DAG objective follows from winning this workload.
