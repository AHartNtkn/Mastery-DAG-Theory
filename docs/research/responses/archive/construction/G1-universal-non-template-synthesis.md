# G1 Rev 2. Learning bounded programs from public graphs

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for review** · [Brief](../briefs/G1-universal-non-template-synthesis.md) · [C1](C1-semantic-relational-input.md) · [C2](C2-bounded-cognitive-machine-and-skills.md) · [A1](A1-apex-unified-mastery-dag.md) · [A3](A3-scalable-apex-cpsat-encoding.md)

**37/37 with a passing frozen candidate, 35/37 by smallest fitted image.** Of 87 fitted programs, 76 passed every fitting and unseen prompt. Eleven exhausted a resource on transfer. No target used a whole-domain table. Separately, 72 linked blocks with variable proper stages closed at 131,326.6. The synthesis and scheduling experiments use different catalogues. Neither proves a general curriculum optimum.

## 1. Public evidence and ten operations

Fix a finite public incidence vocabulary, bounds on inscriptions, a finite prompt population and an effective offline acceptance test uniform over latent realizations of each public prompt. Conjoin obligations on indistinguishable prompts. Enumerate bounded answers in canonical size and serialization order or take independently checked solved rows. Unknown cannot certify. The learner sees fitting prompts with accepted graphs, ordered ports, opaque request IDs and the public medium. No evaluator, task-dependent productions, result types, thresholds, difficulty labels or decomposition hints enter the search. In the experiment take the first witness. Infer common topology, fields and letter alphabets from those graphs. The router alone may use request tags.

Strict lets, register tuples and lexical binding are syntax. Values are public or local symbols, nullable handles and owned mutable paper handles. The complete instruction grammar is below. An invalid operation, missed probe or exhausted budget fails. The checker rejects C2’s miss symbol even when a subsequent branch could mask it.

| Form | Effect and C2 implementation |
|---|---|
| Literal(a) | COPY or immediate symbol. Test null directly or get an empty slot from fresh storage. |
| Follow(h,k) | FOLLOW one named slot. |
| ReadLabel(h) | READ a nonnull handle. |
| Alloc(a) | ALLOC a fresh cell with empty slots. |
| Link(h,k,g) | LINK an owned cell to paper or null. |
| Relabel(h,a) | RELABEL an owned cell. |
| IfEq(x,y,u,v) | Compare like symbols or handle identities by EQ and JUMP. Evaluate one arm. |
| Table(T,x,y) | PROBE a paid finite rectangle for two symbols. |
| Loop(b,z,cond,step) | Initialize the tuple once. While the guard holds, replace it by the step result. Fail if still enabled after b updates. |
| Call(j,args) | Supply a borrowed envelope, CALL a lower-rank verified entry and receive its fresh result. |

Use paid temporaries for simultaneous updates. Lower Loop by checked unrolling, or a back edge when a verified bound or the enclosing tick meter enforces the limit. In the experiment $b=20{,}000$ and every iteration costs a tick or more. A spine fold carries a cursor advanced by Follow. A stationary transducer carries cursors, state and output. A general loop can change several words until a learned test holds. A bounded tree fold at depth $d$ dispatches on labels, invokes depth $d-1$ on children and combines their resulting handles. Expand depths into distinct ranks or traverse with a bounded explicit stack and a Loop. Fail on overflow. No primitive recursion oracle is needed.

**Lowering and scope.** Relate environments by register values and an injective mapping of live handles preserving incidences, aliasing and ownership. Direct C2 semantics preserve the relation for the first eight forms, extending it on allocation. Induct on remaining iterations and then on call rank using §3. Reject overflowing allocations of registers, paper, code, descriptors or payload addresses. Recheck the linked bytes and all transfers. Meter from a blank start, including every call, branch, abandoned cell and driver. The [A1 linker](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/linkage.py) charges $64+32C+64D+16(K+V)$ bits for instructions, descriptors, index positions including holes, and distinct payload pairs. The experiments charge the entire single-target CALL/STOP image with $(A,P,t,\ell)=(20,192,20000,32768)$. Routing among tasks would cost extra.

By exhaustion of the forms, the only observations are incidences, equality and finite explicitly installed data. Repetition and lower-rank calls add no other source. In particular there is no numerical interpretation, sign test, parser, geometric constructor or arithmetic update. This is a claim about the grammar. Provenance is separately necessary since even a paid table can encode an answer key. With unrestricted resources any function on finitely many distinguishable bounded graphs admits a decision tree. Paths up to the graph size expose every reachable node and outgoing slot, and equality tests reconstruct all sharing. At the leaves allocate then link the output. This explains both expressivity and why syntactic universality alone cannot establish discovery.

## 2. Search, with the measured budgets

Round 0 fits stationary scans and structural operations. Each search below is selected by observable incidence and column conditions. All use the same ten operations. The learner has inductive biases, including short paths, few states and reusing an action across a whole column. No rule tests a task name, assigns an operation to a particular tag or supplies a combination of named callees. In rounds 1–3 freeze the preceding union before any target is searched. Admit a module to the next library only after relocated fitting replay. Keep its interface, implementation, writes and checked bindings. A call outside the fitting rows is a hypothesis. Evaluate its partial learned program during search, then independently certify every demanded binding and result before credit (§3). Never expose domain membership to the executing program.

### Stationary residual learning

For each observed prefix $u$ of an aligned stream take the finite residual of all supported continuations paired with remaining emissions and any terminal result. Hash-cons equal residuals, retaining support. Restriction to a cue and removal of its emitted symbol gives its successor residual. Thus equality defines a deterministic quotient whenever observed emissions agree. Unequal residuals require different states for recovery of the exact relation by a distinguishing continuation. For a partial answering problem, disjoint supports can still be compatible.

Use [C3a](C3-finite-slice-skill-discovery.md) cuts with a single table per state across **all** positions. Try forward and reverse traversal, each observed input letter and a fresh sentinel as end fill. Zip to the longer input. S emits on each event and one extra all-fill event. Encode the answer in traversal order with terminal fill, stripping repeated terminal fill down to one symbol on decoding. Demand exact round trips. D returns a final label after the actual events. Reject conflict or overflow. Use one or two flat words, at most four states and 16 symbols per table axis.

To share partial residuals, mark the root, take the richest unmarked successor of a marked state (most defined entries, then higher reverse-construction ID) and try each marked state in discovery order. Identify the pair, recursively forcing identification of shared-cue successors. Reject differing emissions, terminal labels or loss of a marked state. If no merge works mark the successor separately. Require every training run to reproduce its answer and every state to cover the Cartesian power of letters occurring at varying field positions, including the chosen pad in this core. The prototype tries sentinel padding but its export filter requires an observed core pad. Fixed punctuation can have sparse transitions. Induction on the prefix preserves every observed edge under compatible merging. This greedy completion has no minimum-state guarantee. The deployed scan reverses inputs when needed, advances until exhaustion and probes the same tables throughout. No position or maximum training width indexes the state.

### Learning loops from columns

Use [C3b](C3b-compositional-skill-discovery.md) actions with no prescribed meaning for a lane or action. In round 1 try each binary emitting reverse scan, both driver choices and observed letters. In the following notation a named scan inside a mutable loop is expanded into probes and equality branches unless explicitly called. Store mutable words low end first, allow high blank extension and trim on exit. Check this specialization by replay. It earns no call credit.

* **F** groups one-letter driver rows into output vectors indexed by the other word on their common support (at least three coordinates). Require distinct vectors for all driver letters. From each constant vector follow a single uniform binary action on the vector and other word in either order. Seek a path visiting every letter once. Fit the longer drivers by processing written letters in order, trying identity or insertion of any observed letter on the right of the accumulator before following that letter's action path. Normalize the pad. Check every row, including longer extensions. Lower accumulator-first paths, first fit per direction, with both in-place and actual Call implementations. The one-letter edges prove the base on the common support when the initial insertion normalizes back to the seed, as it does here. Only the extension tests justify reuse of those paths from changed accumulators.
* **C** tries whole-word drivers on rectangles. For each action with a fixed letter and each one-letter endpoint with a constant singleton answer vector, require every driver to reach that endpoint. Try each second action mapping the successor's answer vector and untouched field back to the current vector. Run the first action toward the endpoint while iterating the second from the constant seed. Path-length induction proves equality. This admits long walks even for short words.
* **R** chooses a lane $i$, replaces it by a binary action on that lane and the other and optionally swaps lanes. Try exits by equality of either lane to a letter or equality of a binary decision on the ordered lanes to an observed result. For scan steps require some initially stopped rows. Reject all-stopped fits, cycles, words over eight symbols and paths beyond 256 updates during induction. Require a path of at least two steps. Infer each output as a final lane or a function of path length. For the latter require at least three observed lengths including zero, then try iterating each emitting scan with each fixed letter from the observed singleton seed. Prefer a matching projection. Round 2 also tries rotating a callable word action with room for three saved registers, a singleton exit and a projected answer. The latter lowering reserves registers 9–11 and statically checks actual clobbers.
* **W on R** factors a nonrotating loop across the spine of each returned input lane. Start that lane at blank. Append the next letter there, append blank to any iteration accumulator, and run the same loop to its exit. Test the candidate extension on every row, requiring a singleton local iteration result. Any fitted loop of this form may use this transformation. Its correctness on new prefixes does not follow from the unsplit loop. For every R variant, simulation to the first exit verifies the final projections and induction on the step count verifies accumulator readouts.

### Filtered paths

**Orbit search** (`r2orbit.py`). On 4 or more distinct unary word inputs of length at
most three, try both polarities of two singleton outputs or infer a common two-slot list
constructor, item and tail positions and empty label by parsing all witnesses. Try all
reverse two-input emitting scans with observed pad, at most two states, closed and
total on the input letters. Use three registers per padded word, rejecting noncanonical
input padding. A step $j^q$ runs the three columns from the initial state and has an
edge only on exit state $q$. Try all scans, argument orders, exit states and fixed
observed letters. Keep maps inducing a single directed path through all input words,
terminating off support. For decisions try cutting off 0–2 final vertices with a
common answer. Require those and the new endpoint to be singleton words.

`Pb[g..e;s:h+→v]` visits $d=x,g(x),… ,e$ inclusive with pad $b$. At each vertex start
$u=s$ from either $x$ or $d$ and fix the other argument in a second independently
enumerated action $h$. Test whether a **positive** number of edges reaches $v$,
trying $x,d$ and every observed letter. Reject a demanded cycle or more than 128
inner steps during fitting. `?a/b` returns $a$ on the first hit and $b$ on exhaustion,
with the listed exceptional tail handled first. `cons(tag,item,tail,nil)` prepends
each hit to the result. Path induction and deterministic orbit iteration give the
stated filter on the checked rows. Both loops are additionally bounded by the C2
tick limit. Code pays for the scan descriptors inline and earns no invocation credit.

### Observation columns and splitting

Collect common nonempty word paths through five slots with NEXT-only leaves up to 12 letters. Read a single answer word or the word children of a common one-level constructor. Try each path, observed singleton and, in round zero, prepending or appending one letter repeated one to three times, retaining extensions agreeing on at least a quarter of a goal column (rounded down). Multi-letter constants come from outputs on minimal inputs (first tuple in fieldwise shortlex, also the first two unary rows in shortlex order) and both adjacent inputs at changes of a unary answer with at most four distinct outputs in shortlex order. Guard symbols may also come from singleton results on fitting calls. The reported guard labels occur in training inscriptions. Thus the unit conversion factors come from the input-one rows, the regrouping literal from a minimal output, and the angle boundary from neighboring changes. No unobserved numerical words are inserted.

For each round $r>0$ enumerate calls to other request IDs to expression depth $r$. Take Cartesian products, allowing repeated arguments and independent computed children. Keep all result projections. Expose the first certified flat implementation of each scan or action with one or two inputs, preferring a streaming joint output when available. Recheck a calling variant of a folded callee at direct uses. Equal argument terms and joint projections share a saved value in the generated frame. Independently test whole answers, including all output fields together.

The executable beam first compares signatures on fitting indices $0,n-1,(71j+17)\bmod n$ for $0\le j<12$. Constants enter first-level calls only. Suppress sampled identities when proposing a call as a direct answer. For deeper expansion take the first distinct nonliteral signatures of width at most six, up to 384 new terms per layer, with 48 ordinary new entries per operator at layer two. Favor projections with a matching sibling. At round three restrict layer-two propagation to scan or joint-result terms, skip pairs of two first-level scan results already tried, and use scans at the root of depth-three calls with sum of child depths at most three. Validate full columns for proposed answers. Prefer direct matching paths for copied fields. Try four new expression roots per round, one per direct dependency set. Use up to 15 saved handle slots in two linked cells. These choices can lose good programs.

For each leaf compute its full agreement mask. For demand $M$ require a leaf covering $M$ or a defined equality splitting it into two nonempty parts. Solve both recursively. Try depths one then two, with a common tested column per tree, using path or first-call comparisons to observed singleton results or arguments. Later rounds use this search on small result alphabets (at most three distinct goals in a field). Only the chosen arm executes. Induction on split depth proves coverage. Continue looking for rivals even when a direct solution exists. Structural searches run through round two, capping emitted T candidates at three per task overall.

### Structural searches

In `/tmp/r2struct.py` the four structural searches use only public rows and opaque verified entries. All use the first accepted graph. The search slice assumes trees of the displayed field slots and NEXT-only word leaves (≤12 symbols in fitting).

* B fixes common output incidence on at most 12 nodes, predicting each BFS label by a constant or a field path of length 1–5. For I.1 the slot-0/1 children of nodes 0,1,2 are (1,2),(3,4),(5,6). Brackets denote literal labels and bare numbers denote slot paths. This learns witness rendering.
* W±(port,context) scans the selected word forward/backward. Allocate the first symbol as accumulator z. For each later singleton s substitute z and s into the inferred context and make this the next z. Tree notation is label(slot=child,…). Enumerate every ordered pair of distinct matching leaf holes in the first two-event distinct-symbol witness of at most 12 nodes, testing the same context on every row. No formula or fixed value is supplied. The inferred constant subtree is visible on the minimal fitting row.
* E(p,q,m,…) traverses p with singleton parameter q. Cue u is 0 for unequal, 1 for equal, refined to 2 if equal and the current symbol is m. Try no refinement then each observed input symbol for m. Start state 0. Each qu>o/n emits o (s copies current, – skips, otherwise literal) and goes to n. Fill transitions by DFS over sorted traces, 4,000 assignments per partition, trying skip/copy/next required symbol then states 0/1. Unseen transitions fail.
* T(port,tag=action…) folds a binary tree with NEXT-word leaves, common ordered field pair and two or three internal tags. For each tag enumerate P (project first), ~ (concatenate) and each of the first 24 binary word entries, with 0 for written order or 1 for reversed. At most 8,192 plans and eight fitting compilations per round. Try structural actions alone initially and demand at least one call in later rounds. Fitting depth ≤6. C2 traverses in prefix order with up to six pending right siblings in registers. Reverse that order on paper, reusing frames for a stack of fresh values. A call preserves the current frame and sealed PC in two registers outside the transitive write set. Execution is bounded by paper and tick caps.

**Boundary of OE.** Equality on sampled columns is a pruning heuristic. Even equality on full fitting columns proves value substitution only for pure copied words on those rows. For an exact congruence on open terms compare failure, the entire reachable store including aliases, ordered live and result roots and resources in every allowed environment, including loop states. The lowering invariant then gives contextual equivalence. Keep installation atoms, sites, bindings, keys, traces, assessment and head effects separate. Only within identical downstream effects does componentwise cost dominance justify pruning. A more expensive isolated module can be shared. The measured frontier in §5 is descriptive. Bounded words, rows, masks, states, syntax, ranks and meters ensure termination. Search failure proves no lower bound on other programs.

## 3. One checker for every invocation

Register exact relocatable bodies, tables, exits, dependencies, port wiring, domain and offline result law. The general interface transports bindings under A1's canonical port permutation. The experiment uses exact module identities and fixed port order. It does not implement permutation interning or replace production practice matching. Equal answers never identify bodies. Rebuild the link from trusted modules, compare canonical bytes and use only rebuilt sites. Check actual machine execution from the public input. Compiler output alone is untrusted.

**Frames.** r0 supplies a single envelope and returns a fresh graph. Only CALL writes a new continuation into r15. Color each saved continuation and live register outside the union of all descendant writes. Alternatively copy live public words onto owned paper, spill their handles to a private linked frame, and color just its root and the resume PC. Restore the PC by COPY. C2 paper cannot store opaque PCs. There is no syntactic nesting cutoff. If no coloring fits, reject that lowering. Thus arbitrary finite ranks are supported subject to the physical bound, with no claim of an unlimited runtime stack in 16 registers.

**Static proof.** Compute may-write summaries bottom up by union over both arms, back edges and callees. At each instruction track registers definitely containing data and definitely containing this activation's sealed PC. Intersect each set at joins to a fixed point. Initially these are $\{0\},\{15\}$ in a callee and $\{0\},\varnothing$ in the harness. Check every source. Only COPY may move a PC. Overwrites kill its mark. CALL requires data in r0, r15 as destination and the registered offset-zero target. On resumption kill r15 and every transitive write, then define r0. RETURN requires r0 data and the current sealed PC in r15. Reject module cycles, escaping branches or fallthrough, and STOP inside a callee.

**Dynamic proof.** At call tick $i$ snapshot the reachable argument by BFS, push binding, entry, successor, allocation watermark and start tick. Reconstruct paper from actual edits. Forbid edits at or below the current watermark and reads of active envelope tags. Check every probe, the precise successor at RETURN tick $j$, freshness of every reachable result cell and the domain and result law at exit. Export $[i,j+1)$ with normalized head and binding only after successful termination with empty stack. Exclude the outer public invocation and union nested intervals tickwise under the A1 donor rules. Inlined scans receive zero invocation credit.

Pair an activation with an isolated run on its snapshot. Defined reads exclude ambient data. The same instruction, branch, edit and probe preserve the pairing, extending the fresh handle map on allocation. Apply rank induction at calls. Confinement, sealed return and transitive invalidation restore matching accessible state. The reconstructed exit graph cannot be changed retroactively by a later edit. Hence a credited interval executes the entire registered body on its checked binding. This proves execution. Necessity and useful consumption require separate evidence.

The depth-six test used five simultaneous saved handles and five saved PCs, rechecked the source word against the returned word at each level and cost 1,856 bits, 51 ticks and one cell. Two other positives exercised nested intervals and a paper argument. All 14 attacks ran successfully on bare C2 and failed verification. They comprised same-answer substitution, interior entry, unsupported binding, wrong result, ambient scratch, envelope inspection, borrowed mutation, borrowed result root, borrowed descendant, premature stop, cross-module jump, wrong return register and two transitive clobbers on an untaken branch, one targeting a live handle and one a saved PC.

The benchmark also exercises actual nested arithmetic. The calling multiplication fold inside FractionCompare and MixedToImproper invokes Add. Reduce and LCM invoke GCF, which invokes Remainder. The depth-six stress test is separate from those arithmetic depths.

## 4. Polynomial-size local relaxation for A3

Choose one schedule per block. Installation $I$ charges linked union bits at rate $\kappa$ plus weighted deployment. At fixed switches, records with the same head describe one operation. Its full stage contains every active record and its optional proper stages represent distinct nonempty strict subextensions. For a stage $s$ let $R_s$ be its maximum frozen reference, $P_s$ its strict predecessors and $N_s(P_s)$ its maximum residual tick load over active members, computed below. The exact price adds $\lambda+\rho R_s+\beta|P_s|+p(N_s(P_s))$ per selected stage to $I$. Prices are nonnegative and $0\le\eta\le1$. Enforce readiness at ceiling $H$, each proper below full, strict marginal help on every cover and, in faithful mode, equality of native readiness histories and order histories.

Assume A1 guarded histograms and an acyclic potential invocation graph. Keep A3 installation and exact residual
order search. The Cartesian product in `_ScheduleMaster` is unnecessary. For each head v the sufficient schedule
statistic is its active record set and the presence bits of incoming heads. A foreign proper can only help inside a
verified invocation of its head. Its active full covers that entire interval for every checked binding. Thus
granting that full absorbs even key-only practice there. Local guards and references still require the actual local
records. This projection is exact for the following relaxation only.

Let $G_v$ be the active incoming full heads. Form L by sorting any subset of active proper
representatives by active size then label and appending mandatory full.
Write $E_s$ for earlier selected local stages. Independently for each selected s choose
$B_s\subseteq G_v$. Set $p(n)=n+\gamma[n-c]_+$ and minimize
$$
 d_v=\beta(|L|-1)+\sum_{s\in L}
 [\lambda+\rho R_s+p(N_s(E_s\cup B_s))+\beta|B_s|].
$$
Require each load at most H. An inactive head contributes zero. Empty feasible set forbids
the schedule. In faithful mode, immediately before each selected proper s require
$N_{F_v}(E_s\cup G_v)>H$. This test uses every incoming full even when pricing uses fewer.
For exactly A3 §3 fix all $B_s=G_v$ and omit their pair charge. Let $d_v^*$ denote the minimum.

**Bound theorem.** The new minimum dominates A3's local minimum and never exceeds the actual charge at v. Project a
design in the common head and size order. Local covers require strict subset help. Every foreign predecessor that can
donate maps to its incoming full, counted once per distinct head per target. All local predecessors are earlier.
Hence the projected preparation covers at least the actual credit, and antitonicity gives readiness and no higher
load price. Each proper forces a distinct pair into full. Each counted foreign head witnesses another distinct pair.
In faithful mode all upstream stages and the local prefix can be held first. An affordable full there bypasses s,
violating faithfulness. Conversely granting all incoming fulls for free can only lower each price. These comparisons
prove both inequalities. The independent choices need not jointly form ideals. A3 checks those constraints exactly.

**Extended formulation.** All derived bits below are equivalences. Keep A3's exactly-one schedule switches and atom
unions. OR switches for record activity. For each potential stage form its active member vector, cardinality and
maximum frozen reference (zero off support). Mark nonempty first representatives by vector equality within each head,
full first. Select full iff active and proper only if representative. Reify strict subset on member vectors. For each
selected target, held bits are all earlier selected local stages in the size/label sort and independent incoming bits
bounded by full activity. Zero the latter on inactive targets.

Evaluate each histogram guard DAG with these activities and subsets. For a class of weight w let a and k be ORs of
enabled held coverage and practice donors respectively. Its cost is $w\eta[\neg a]+w(1-\eta)[\neg(a\lor k)]$. Sum
per record, gate by selected membership, take the exact maximum and apply the hinge. Gate assessment and reference
by selection. For faithful stopping make a full-load copy per possible proper with that earlier prefix and G. Use A3
integer scales and strict one-unit tests, checked ranges or binary arithmetic.

For fixed switches each feasible assignment projects to precisely a local list and its B choices, and each such
choice lifts by evaluating the gates. Heads share only fixed schedule information. Thus minimizing installation plus
these terms computes the exact relaxed optimum, even when the projected masks themselves are exponential. With h
labels, n records and g total guard, histogram and donor incidences, $O(h^2(n+1)+(h+1)g)$ comparison, arithmetic and
Boolean gates suffice beyond installation, with polynomial bit widths. This is a size bound on an optimization
model. It implies no polynomial evaluation time or uniform wall-clock bound.

Decode the minimizing local charges for the proved master optimum. Separability forces each to be minimal at those
switches. Check by fixed-context minimization if needed. Pass the same values into A3's residual search and subtract
them once from actual head costs. For list pruning use the free-full bound for that list. Preserve exact predecessor
masks, strict withholding, faithful tests and valid cone cuts. Close priced tuples and stop at a proved open bound
at least the incumbent or infeasibility. Nonnegative residuals and finite tuple closure prove optimality. Require
zero gaps and independent certification. Retain A3 general extension for cyclic graphs.

## 5. Generalization audit

The truth generator uses the public C1 medium. Fitting calls use learned partial interpreters. Freeze all candidate bodies and their referenced modules before grading. A separate process reconstructs each image and runs the official C2 interpreter with tracing on **every** fitting and held row of every reported program. It applies §3 and tests the complete submitted graph against the accepted set. It checks internal arithmetic bindings against independent mathematical laws on actual words, including nonnegative subtraction, positive divisors, exact divisibility, and GCF on nonnegative pairs except (0,0). Intermediate values may exceed the training grids. Stop at the first failure for a rejected image. No grading result feeds search.

**Population audit.** `/tmp/r2data.py` renders C1 breadth-first graphs. It checks each applicable
`grade4_c1` family law on eligible prompts. Extensions use the stated finite truths directly. Both
splits independently contain, for every free coordinate, two rows equal on all other coordinates
with disjoint accepted answers. Hence even an arbitrary deterministic function ignoring that
coordinate must fail. For trees these tests include the operation tags and leaves. A common
denominator is one variable printed twice, and the base in expanded notation is fixed syntax.
No prompt graph occurs in both splits, even across tasks. Numerals can recur in different
requests. This tests transfer to unseen prompts, without claiming uniform random sampling.

* Add, nonnegative Sub and Order include all eligible digit pairs, unequal lengths and
  three-digit grids. The fitting rows exercise all 200 digit-pair/state triples for each
  carry and borrow and all 300 for right-to-left comparison. Held grids reach 9,876.
  Mul trains on 0–15 squared, rectangles on 1–15 squared, with both orientations up to
  214 held. DivRem, Remainder and both divisibility tests fit 0–31 by 1–12 and test
  35–360 by 3–105 on grids. ExactDiv presents divisor then total, with quotient 0–15
  then 16–50. GCF, LCM and fraction reduction fit 1–16 squared and test up to 120,
  also including zero numerators for reduction. Prime and increasing Divisors lists go
  through 80 then 81–120, starting at 0 and 1 respectively.
* Rounding is halfway up, fitting 0–199 plus carry and boundary rows, testing other
  values up to 10,000. Hours to minutes, metres to centimetres and kilometres to metres
  use 0–79 then 80–144. MixedExpr fits both bracketings on three leaves in 0–3 with
  independent + or × tags and tests balanced four-leaf trees up to leaf 101. Expand
  and Contract use nested `(prefix × 10) + digit` trees on 10–299 then samples through
  1,029. Regroup exchanges one ten for ten units. Add3 and EstimateAdd use product
  grids, the latter rounding each argument to tens before addition.
* FractionAdd and its inverse FractionSub keep the common denominator. FractionCompare
  crosses independently chosen numerators and denominators including improper inputs.
  Mixed conversions preserve the denominator. MixedAdd normalizes the carry across two
  proper parts with a common denominator. Held grids include three-digit terms.
  DecimalCompare uses 0 followed by the point symbol and one or two digits, testing
  up to three digits including trailing-zero ties. DigitValue asks for the contribution
  of a uniquely occurring digit. Angles cover 1–179, holding out residues 1 mod 3.
  The unique right angle is fit-only. I.1 uses ordered distinct names 80–95 then
  112–122 with all four C4 passing symbolic witnesses accepted.

These are designed finite stress populations. The synthesizer never receives the held rows. Experiment designers knew the tasks, public notation and ranges. It does not establish performance on different formats, unrestricted trees, arbitrary denominators for addition or a random population.

### Exact program key

Bare strings of digits are slot paths, brackets are word literals in the task alphabet, and a guard against a bracketed decision label uses one symbol. NEXT is slot 2. Tildes concatenate, braces build labelled nodes, and suffixes project fields. Thus `[10]` in Regroup spells two digits, while `[10]` in a decision denotes the single negative label. Repeated joint calls in a constructor bind once. Guards use whole-word equality. The following equations describe fitted tables **after** discovery. They were checked cell by cell in `r2cert.py`. They are not executable primitives or search inputs.

* S and D use §2's emission and final-label conventions. The sign is traversal direction, then pad and state count. Start in state 0. On digits $a,b$, Add stores the low digit and carry of $a+b+q$. Sub stores the residue and borrow of $a-b-q$ with nonnegative promised result. The cell equations telescope with place weights, proving the stationary extension when resources suffice. For D the states equal, less, greater have IDs 0,1,2 and labels 13,12,14. Reverse Order overwrites the state on unequal digits. Forward DecimalCompare keeps the first unequal comparison, with an extra equal-state self-loop on (15,15). Every decision probe has dummy emission 0. Other punctuation cells miss.
* Round10 starts with emission 0, entering carry state 2 at input ≥5 and copy state 1 otherwise. Round100 first emits 0 and goes to state 1 unconditionally, then makes that threshold transition with copy state 3 instead. In either table add the carry bit to the next digit, emitting the low digit and entering state 2 on overflow, copy otherwise. The extra blank and trimming implement the final carry. The six machines together have 1,071 supported state/cue entries.
* `F0(Add,0,0,0,0012345678)` reads field 0, seed and empty-path label 0, inserting 0 on the right at each letter. The last string gives the predecessor for each letter 0–9, skipping the empty path. Each edge applies Add to accumulator and field 1. Star denotes in-place expansion. Unqualified Mul calls this starred implementation. Mul+ calls the same fold with actual Add calls.
* `R(h,i,r,test,out)` uses §2's lane update and swap bit r. A dash tests a lane directly, otherwise test the named action on the indicated lane then its opposite. The test means **stop**. Integer outputs copy terminal lanes. A triple (action, seed, letter) accumulates one update per iteration. Two outputs construct label 35 in slots 0,1. W0 streams lane 0 as in §2. A DivRem call uses W0 on the displayed DivRem loop. Remainder calls use the single-loop version without W0. GCF calls use the orientation updating lane 0, swapping, stopping on lane 1 equal to zero and returning lane 0. ExactDiv takes divisor first. P, B, T, W± and E have the semantics given in §2.

### Results

G means 100% on both splits with a reusable program. Show the smallest linked passing image, breaking ties by peak ticks across both splits, then generation order. Round is discovery of that image. AngleClassify also has a round-one orientation. Seconds sum fitting wall time over rounds including checking and excluding truth production and independent grading. Others counts additional distinct verified linked images. Front counts all nondominated images on bits and peak ticks, retaining ties. These counts distinguish physical implementations including argument order, not independent mathematical ideas.

| Task | Fit / held | s | Round | Program | bits / peak ticks | Others / front | Class |
|---|---:|---:|---:|---|---:|---:|---|
| Add | 640 / 206 | 0.331 | 0 | `S-0/2` | 5312 / 150 | 0 / 1 | G |
| Sub | 755 / 144 | 0.452 | 0 | `S-0/2` | 5312 / 162 | 0 / 1 | G |
| Mul | 256 / 132 | 0.898 | 1 | `F0(Add,0,0,0,0012345678)*` | 5808 / 762 | 3 / 2 | G |
| DivRem | 384 / 126 | 0.594 | 1 | `R(Sub,0,0,Order0=12,(('Add', 0, 1), 0))` | 16048 / 12719 | 1 / 2 | G |
| ExactDiv | 240 / 100 | 2.195 | 1 | `R(Sub,1,0,-1=0,(('Add', 0, 1),))` | 9888 / 4528 | 4 / 2 | G |
| Remainder | 384 / 126 | 0.892 | 1 | `W0R(Sub,0,0,Order0=12,(0,))` | 11408 / 1293 | 3 / 1 | G |
| GCF | 256 / 100 | 0.399 | 2 | `R(Remainder,1,1,-0=0,(1,))` | 12784 / 5871 | 1 / 1 | G |
| LCM | 256 / 100 | 5.556 | 3 | `DivRem(Mul(0,1),GCF(0,1)).0` | 24192 / 9106 | 0 / 1 | G |
| Reduce | 272 / 109 | 2.277 | 3 | `36{0=ExactDiv(GCF(00,01),00),1=ExactDiv(GCF(00,01),01)}` | 21136 / 18710 | 2 / 2 | G |
| IsFactor | 384 / 126 | 1.689 | 2 | `(Remainder(1,0)=[0]?[11]:[10])` | 13296 / 9394 | 2 / 2 | G |
| IsMultiple | 384 / 126 | 1.582 | 2 | `(Remainder(0,1)=[0]?[11]:[10])` | 13296 / 9394 | 2 / 2 | G |
| Divisors | 80 / 40 | 0.294 | 1 | `P0[Sub^0(d,1)..1;x:Sub^0(u,d)+→0]cons(38, 0, 1, 39)` | 6048 / 7622 | 0 / 1 | G |
| Prime | 81 / 40 | 0.519 | 1 | `P0[Sub^0(d,1)..2;x:Sub^0(u,d)+→d]?10/11 (1, 0)→10` | 5920 / 5886 | 0 / 1 | G |
| Order | 640 / 206 | 0.370 | 0 | `D-0/3` | 6704 / 117 | 0 / 1 | G |
| Round10 | 212 / 124 | 0.107 | 0 | `S-0/3` | 2224 / 127 | 0 / 1 | G |
| Round100 | 284 / 120 | 0.114 | 0 | `S-0/4` | 2560 / 135 | 0 / 1 | G |
| Hours | 80 / 65 | 0.268 | 2 | `Mul(0,[60])` | 6864 / 952 | 0 / 1 | G |
| Metres | 80 / 65 | 0.214 | 0 | `(0=[0]?0:0~[00])` | 1568 / 69 | 1 / 1 | G |
| km_to_m | 80 / 65 | 0.190 | 0 | `(0=[0]?0:0~[000])` | 1664 / 72 | 1 / 1 | G |
| MixedExpr | 512 / 128 | 1.507 | 2 | `T(0,32=Add0,33=Mul0)` | 12816 / 1395 | 2 / 2 | G |
| Expand | 290 / 130 | 0.118 | 0 | `W+(0,32(0=33(0=z,1=1(2=0)),1=s))` | 768 / 54 | 0 / 1 | G |
| Contract | 290 / 130 | 1.564 | 0 | `T(0,32=~0,33=P0)` | 5504 / 327 | 3 / 1 | G |
| Regroup | 240 / 100 | 0.306 | 1 | `34{0=Sub(00,[1]),1=Add(01,[10])}` | 12384 / 280 | 1 / 2 | G |
| Add3 | 343 / 125 | 0.188 | 2 | `Add(0,Add(1,3))` | 7552 / 374 | 0 / 1 | G |
| EstimateAdd | 484 / 121 | 0.319 | 2 | `Add(Round10(0),Round10(1))` | 9072 / 394 | 0 / 1 | G |
| FractionAdd | 384 / 100 | 0.493 | 1 | `36{0=Add(00,10),1=01}` | 7616 / 206 | 2 / 2 | G |
| FractionSub | 384 / 100 | 1.004 | 1 | `36{0=Sub(00,10),1=01}` | 7616 / 214 | 3 / 1 | G |
| FractionCompare | 625 / 144 | 1.457 | 2 | `Order(Mul(00,11),Mul(01,10))` | 15520 / 885 | 1 / 1 | G |
| MixedToImproper | 378 / 100 | 0.591 | 2 | `36{0=Add(01,Mul+(00,03)),1=03}` | 9392 / 1041 | 1 / 2 | G |
| ImproperToMixed | 378 / 100 | 2.459 | 2 | `37{0=DivRem(00,01).0,1=DivRem(00,01).1,3=01}` | 18096 / 1538 | 3 / 1 | G |
| MixedAdd | 432 / 108 | 3.339 | 3 | `37{0=Add(Add(00,10),DivRem(Add(01,11),03).0),1=DivRem(Add(01,11),03).1,3=03}` | 22448 / 803 | 1 / 1 | G |
| DecimalCompare | 600 / 110 | 0.279 | 0 | `D+0/3` | 8752 / 77 | 0 / 1 | G |
| DigitValue | 405 / 158 | 0.188 | 0 | `E(0,1,0,00>-/0,01>s/1,02>s/0,10>0/1)` | 1408 / 59 | 0 / 1 | G |
| AngleClassify | 119 / 60 | 0.197 | 2 | `(Order([90],0)=[12]?[18]:(Order([90],0)=[13]?[17]:[16]))` | 8848 / 192 | 1 / 1 | G |
| RectArea | 225 / 120 | 0.307 | 2 | `Mul(0,1)` | 7248 / 840 | 1 / 1 | G |
| RectPerimeter | 225 / 120 | 0.161 | 2 | `Add(Add(0,0),Add(1,1))` | 7264 / 463 | 0 / 1 | G |
| Euclid I.1 | 240 / 110 | 0.048 | 0 | `B([70],[72],[72],0,1,1,0)` | 992 / 29 | 0 / 1 | G |

Fitting on 12,302 prompts took 33.46 s summed over tasks. The held population contained 4,184 additional prompts. The 76 passing images account for 33,543 graded program-prompt executions and 72,205 internal checked invocations. Peak paper across them was 171 cells. **Selecting from fit costs alone** by the same bits-first rule fails on MixedExpr (paper) and LCM (ticks). The table reports catalogue coverage after validation.

* Both whole-driver Mul loops and two LCM routes with ExactDiv exceeded 20,000 ticks on transfer. Calling-fold variants of ExactDiv, LCM, Hours, three MixedExpr plans and one Contract plan exceeded 192 cells. Two further calling-fold variants for Metres and km_to_m exceeded paper already during fitting. No failed image enters the counts.
* Metres retained `Mul(0,[100])` at 6,960 bits and 996 peak ticks alongside the shift. IsFactor retained DivRem projection (18,096 / 1,959), Remainder (13,296 / 9,394) and GCF equality (14,672 / 9,580). The GCF alternative may still share installed work. Long division costs 16,144 / 1,876 versus 16,048 / 12,719 for whole-word iteration. MixedToImproper's calling fold saves storage through Add sharing while its inline rival takes 535 ticks at 9,904 bits.
* **Closed auxiliary domains only.** Independently extract complete Cartesian squares of singleton letters with one- or two-symbol outputs and charge a two-output probe plus rendering. Verify the entire declared square. Mul on all 100 one-letter pairs costs 2,704 bits and 12 peak ticks. Add, Order and EstimateAdd also pass these closed restrictions at 2,416 / 12, 2,160 / 10 and 2,160 / 12. Such entries can compete on those domains only. None counts as solving the wider target.

### Temporary reproduction

From the repository root set `PYTHONDONTWRITEBYTECODE=1` and `PYTHONPATH=$PWD/src:/tmp:/tmp/mastery-dag-cpsat-deps` in the environment. Use `/usr/bin/python3` on each script under `/tmp`. Run `r2check.py`, `r2run.py` (imports `r2data`, `r2scan`, `r2loops`, `r2oe`, `r2struct`, `r2orbit`), then `r2cert.py`, `r2grade.py`, `r2report.py` and `r2closed.py`. The measured `r2locked` snapshot including timings had SHA-256 `86ff3437a78466d3c5b2800de2c5f1b34e6caf8153b5566dd4700d91a91fd399`. Fresh timing values change this digest. These temporary experiments have no production integration. The A3 run uses the same invocation checker for the composite calls.

## 6. Variable proper stages at high fan-in

`/tmp/revbound.py` and `/tmp/revboundtest.py` use the repository linker, C2 traces, practice histograms, A3 residual search and independent raw certification. Run with `PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src /usr/bin/python3` from the repository root. This synthetic scheduling test supplies controllers explicitly. It contributes no synthesis examples.

Use 72 ordered tags $i$, six prompts $n=0..5$ each, with fields $(i+3j+5n)\bmod17$, $j=0..3$. For $i<63$, choose forward or reverse construction of the $k$th lexicographic ordered triple of distinct fields, $k=\lfloor i/7\rfloor$, under label $90+k$. Each remaining tag calls six such modules with $(k,b)=((i+j)\bmod9,j\bmod2)$ for $j=0..5$, then appends a reversed fifth field of length $(1,2,4,7,10,23)_n$ with symbols $(i+j)\bmod17$ from position zero. Independent standalone replay checks each 16-tick call. Each composite sees $2^{42}$ assignments and 64 incoming presence masks. Of 810 records, 27 heads and 76 labels, the nine composite heads each have five proper options of sizes 1 through 5. Four upstream heads have switch-dependent proper extensions.

Use unit weights, compulsory mode, $H=210$, $(\lambda,\beta,\rho,\kappa,c,\gamma,\eta)=(1500,1,0,2,100,1,0.1)$. The CP model implements §4 with active representatives, size ordering, strict inclusion, histogram guards and independent incoming sets at each selected stage. Without extra cuts, individual head solves agreed exactly with A3 list minima for all 576 composite masks, and with independent enumeration of incoming subsets on each stage of each affordable A3 list for the same 576 masks. Another 512 upstream contexts agreed on price and representatives, including 68 cases with a nonempty proper candidate equal to full. In all, 1,664 comparisons passed.

**Redundant cuts used for global timing.** Each upstream charge covers its assessment and largest active cold load, since another assessment alone exceeds that load. For a composite let $m$ count available incoming heads, $a$ be its second smallest cold time and $z$ its largest. Add both linear pieces of
$$
d_v\ \ge\ 3001+2m+p(a-16m)+0.1(z-16m).
$$
Indeed $z-96>210$ forces a proper, and no proper contains the longest trace. The first stage pays cold cost except for held calls. Full still pays at least familiarity cost outside held calls. Allow all $m$ on each for this estimate since each additional pair costs 1 and saves at least 1.6 in the estimate. If the first stage is the shortest singleton, the possible overestimate is at most $2\cdot6=12$. Another assessment covers that difference. With only this singleton, 22 loop continuations of the longest trace have unseen keys outside calls, adding $22\cdot0.9$ above familiarity. These cuts exploit measured trace properties. A run without strengthening reached the 60-second limit.

With one OR-Tools 9.8.3296 worker, the all-forward schedule plus exact order search produced a certified, relocated incumbent of **131,326.6 in 0.68 s**. Its choices seeded CP-SAT (linearization level 2, zero gaps). Both successive master minima equalled 131,326.6. Exact closure including model build and independent replay took another **5.37 s** after capture, excluding the separate mask audit. The optimum installs 28,064 bits, 27 stages including nine size-two propers, and 63 ordered pairs. All 432 active submissions and relocated site sequences agreed. This establishes closure on this instance only.
