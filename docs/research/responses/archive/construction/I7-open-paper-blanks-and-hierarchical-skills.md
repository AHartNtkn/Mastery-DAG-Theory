# I7 Rev 4 · Open paper, explicit questions and callable skills

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for decision.** Search jointly for programs, tables and a teaching order. A call shares code. Teaching shares demonstrated work. Credit recurring instructions by testing one bypass at a time on the original question.

## 1. What persists across examples?

A blank is an observation. The destination says which unknown to solve for. The printed question supplies landmarks, while the computation determines how much paper it uses. Likewise a procedure has fixed instructions even when its traces vary in length, and can be useful on just one branch. Keep the external questions intact and look for reuse inside them.

## 2. One machine

**Inputs.** Take a finite nonempty family of public requests, each with a nonempty finite multiset of finite printed prompts and a decidable final answer predicate on the prompt and designated answer contents, including blanks. One root program and one compulsory vertex per request. Different externally asked questions can conflict on identical sheets. Visible variants of one request must use one root. Only public notation, including natural alignment and answer locations, determines the tight axis-aligned prompt rectangle $D$ enclosing input and answer fields. No helper, intermediate mark, scratch geometry, regime label or instance selector enters synthesis. Legitimacy of the notation and external distinctions is a semantic hypothesis. Guarantees cover exactly the supplied cases.

Fix common finite bounds on glyph vocabulary $G$, relative window containing zero, arity $k$, rows per table, total description, area, ink and ticks, plus the tariff below. These are modeling parameters. Use a single plane $B:\mathbb Z^2\to G\cup\{\square\}$, blank except for printed ink. Start at the northwest corner of $D$. The only changing data are ink and focus. Charge area $P$ of the bounding rectangle of $D$, all visited foci and every sampled site so far, even blank ones. Charge ink by occupied sites including the prompt. Check caps from entry through every event. Neither footprint nor budget is observable. The judge sees only the final answer region besides the original question.

**Control.** Use flat sequences of unit compass steps, writes, binary guards, sweeps, lexical exits and calls. `FrameTest` in direction $d$ asks from anywhere whether the next focus lies outside the fixed prompt frame $D$. Other tests sample blankness, equality including blanks, or equality to literal ink. A checked sweep executes its body here, then tests the next site. Outside $D$ it stops, otherwise it advances and repeats. An unchecked sweep skips the test and always advances. Exit immediately leaves the innermost sweep, skipping the remaining body, test and advance. Body motion cannot use the bound axis, transitively. Reads and writes retain the full window.

A call executes a named block. Roots too may be called. Definitions form an acyclic graph, have no parameters and must close their own exits. Calls mean literal expansion at the call site. Every stored definition must be syntactically legal after expansion, including uninvoked definitions and both arms of every guard. Continue where the body ends. Focus displacement is physical state priced through ticks and footprint. Frame-checked sweeps remain relative to $D$ with no per-call frame. Unchecked sweeps using blank or delimiter exits can operate anywhere within caps. No re-entry, saved focus, local sheet, result register or observable stack. A bounded program counter in the finite expansion suffices. Even an unchecked sweep must exit or fail since each continuing visit advances its coordinate and the footprint bounds its span. Induction over expanded syntax gives deterministic termination with success or failure. Require success within caps on every case.

**Write.** Bind $a$ distinct offsets, $1\le a\le k$, to the columns of a nonempty relation $R\subseteq(G\cup\{\square\})^a$ and specify destination column $j$ statically. Sample all ports $u$, require $u_j=\square$, and require

$$
\{r\in R:\forall i\ne j,\ r_i=u_i\}=\{r^*\}.
$$

Commit $r^*_j$ at that site. A blank result leaves exactly the same board, available for later use. No resolved flag. Other blanks are literal evidence. Reversing a query changes the designated column and requires uniqueness anew. Every stored row must support a write in an original external run. Use one focus and $\max(k,2)$ cell slots, recycling the destination for a candidate, plus bounded control for instruction, scan index, match count and guard decision. Clear temporaries between instructions. Tables are read-only.

**Column identity.** Store one table per column-permutation class, e.g. the lexicographically least sorted row list over all column orders under a fixed alphabet order. Each static write site fixes one bijection from its distinct offsets to canonical columns, including its destination, across all prompts, iterations, calls and replays. A global renaming transports all bindings and rows together and changes no price. For symmetric tables consider every consistent binding in search. Changing just one site's alignment can change which exact row is practiced. Never grant all permuted rows on evidence for one.

## 3. Price the expanded work

Description length $L$ counts each root and auxiliary body once including both arms. A write costs $1+a$ including its designated role, a guard one plus one per direction, offset or literal, and a step, sweep header, exit, auxiliary definition header or call one each. Add $a|R|$ per shared table including blank entries. Sequences and root headers are free.

| Event | Ticks | Cold work |
|---|---:|---:|
| Exercise entry | 1 | 1 |
| Sample, frame test or step | 1 | $1/8$ |
| Retrieval with $m$ supports | $1+\lvert R\rvert$ | $1+m$ |
| Commit including blank, or guard decision | 1 | 1 |

A guard pays for its observations and decision. Literal constants need no sample. A structural sweep test pays only for the test. Expansion, exits and other control add zero. Stop at first failure. Split successful retrieval into base and support units.

**Exercises and provenance.** For a root, $X_v$ contains exactly its external runs. An optional vertex selects one invoked auxiliary definition once. Its $X_v$ contains every dynamic call to it in all external runs. Identify each by request, prompt occurrence and expanded call interval with its nesting address and sweep iteration indices. Nested exercises inherit the outermost prompt even through a called root. Replay each interval from its actual pre-call board, focus, $D$ and accumulated footprint, resetting ticks to zero and charging a fresh entry. Require identical body events and final physical state. Replay creates no further exercises. For evidence, a sheet is the initial printed board and frame in northwest-relative coordinates, independent of request, multiplicity and call history.

**Observations.** Let $\tau(x)$ be the expanded position sequence excluding entry. Record one position per write, step (including advance), guard, structural frame test or exit, with operation, relative operands, canonical table and binding where applicable, destination, samples, support and results. Omit absolute location, addresses, call boundaries and unobserved surroundings. Let $\mathcal P_v=\{\tau(x):x\in X_v\}$ and $F_v$ be all distinct supported (table, row) pairs. Charge $B_v=|\mathcal P_v|+|F_v|$ even for reviews and observations earning no transfer.

**Evidence from one bypass.** In each external execution count one visit per dynamic write, step statement, guard, exit, call or sweep iteration, including silent control. A guard owns its decision and observations and encloses its chosen arm. A call encloses its expansion. An iteration owns its incoming advance (none on the first) and structural test, and encloses its body and the remaining sweep recursively. This partitions positions among visits, even when an iteration exits early.

For a run of $n$ visits, replay the original prompt once per visit. At its ordinal in the identical prefix bypass that statement for free, including its entire subtree. Bypassing an iteration ends the sweep before its incoming advance. Bypassing an `Exit` falls through to the remaining body and then the usual structural test, if any. Resume ordinary execution, recomputing branches with fixed tables, caps and final judge. Ignore global row use in diagnostics. Count the bypass itself toward $n$. Record evidence only for execution failure or a rejected final answer within $n$ visits. Check the limit before entering each new visit. At $n$ an iteration may still perform its already-owned structural test, but needing visit $n+1$ stops replay without evidence. This conservative limit keeps even a newly entered long branch cheap.

Mark a visit if it and **every enclosing visit** independently have evidence. Propagate this conjunction down the original execution tree once, including through the call that starts a lesson. Within $X_v$ group marks by static site in the expanded body of $v$, retaining internal call sites and forgetting outer callers and iteration indices. A position earns credit exactly when its owner is marked and that site has marks on two or more distinct source sheets. This asks for recurrence of an instruction beyond one example. Neither the whole path nor any particular result has to recur.

**Transfer.** Export a whole string from a demonstration when all its positive-cost positions earn credit. Export a fact from each credited write. Apply this rule to roots and auxiliaries alike. An exported string covers all units in every exact contiguous occurrence in $\tau(x)$, including overlaps and matches across call boundaries. Even a single write must match spatially. An exported fact covers just its support unit across placements and directions. Entry stays cold.

For earlier vertices $M$, sum cold weights in $x$, multiplying units covered by their union once by rational $0<\rho<1$, to give $C(x\mid M)$. Put $h_v(M)=\max_{x\in X_v}C(x\mid M)$. Choose a strict partial order with ancestors $M_v$ and covers $E$. Require every optional lesson below a root, $h_v(M_v)\le H$ everywhere and $h_v(M_v\setminus\{u\})>h_v(M_v)$ for every cover $u\to v$. Withdrawal leaves a down-set since $u$ is maximal there. Coverage is monotone, so every topological order works. A recurring skill can matter on just one hard case at a child.

Minimize jointly over programs, bindings, rows, lessons and orders

$$
J=bL+t\sum_x T_x+p\max_x P_x+s|V|+e|E|
 +\alpha\sum_v B_v+\gamma\sum_v(h_v(M_v)-c)_+ .
$$

Here $x$ ranges over external runs with multiplicity. Fix positive rational prices and nonnegative rational $H,c$. Storage rewards factoring, ticks and area price execution, stages and covers charge fragmentation, breadth charges repertoire and the hinge values relief above a comfortable load. A peak alone makes a thousand equally short retrievals as cheap to teach as one. A sum alone permits an intolerable individual exercise. These assumptions price demonstrated fluency without modeling acquisition.

## 4. What this rules out

* **Bypassable work.** If skipping a call still solves its question, no descendant contributes evidence on that invocation, even in a nested lesson. The same holds for a dispensable branch or sweep suffix. A blank commit changes no physical data and skipping it only saves resources, so it never earns credit. Unused ink also fails when its absence leaves execution successful. A one-sheet arm cannot borrow recurrence from a shared prefix. Multiplicity and a second request on identical paper cannot create another sheet.
* **Limits.** Bypass tests dependence on the chosen implementation. Even at unchanged cost, a synthesized guard can make otherwise unused ink essential to routing (D). An east–west pair before an essential copy can pass on both sheets if either step alone displaces the copy. Skipping both would work. Equivalent useful guard arms, a forced lookup through artificial scratch, or unrelated rows at one site can earn credit. Tests and advances inherit their iteration's evidence. A longer reroute may forfeit genuine evidence. Factoring changes bypass boundaries and even silent calls count toward the replay limit. Finite observations settle neither generalization nor intent nor automaticity.

* **Physical cost.** A blank commit leaves no flag and costs $a+2+|R|$ ticks and $3+a/8$ cold work. Calls preserve every event. Even perfect coverage leaves $1+\rho W$ for body work $W$. All used rows enter storage and root breadth.

## 5. Exact witnesses

Dots below depict bare paper. The following counts were checked by Python enumeration with integer ticks and `Fraction` weights. The displayed tables and procedures are candidate solutions. Only the whole questions and their final answer tests are inputs.

### A · Absence in either direction

Three right-aligned rows $X,Y,Z$ of width at most two. Take $X=x0$ for either bit $x$, and every nonempty binary $Y$ of length one or two. For each column, if $X=0$ preserve $Y$, otherwise exchange absence and 0, fixing 1. This specifies $Z$. Ask also for $Y$ given $X,Z$. The last column remains inked. For example `10/.1/01` and `10/01/.1` show opposite width changes.

Sweep east once, sampling the three vertical sites from the top, aiming at the requested row. The shared rows in $XYZ$ order are `0..`, `000`, `011`, `1.0`, `10.`, `111`. Each fixed first bit induces an involution, proving uniqueness both ways even at `0..`. All six rows occur. Each of $2\cdot 6\cdot 2=24$ runs uses area 6, at most 6 ink, three slots, two writes and three navigation events. Thus $T=1+2(11)+3=26$ and cold load $1+2(27/8)+3/8=65/8$. Both roots together need $L=2(1+4)+18=28$. Only the two rows with a blank destination lack write evidence in each direction. The last column always needs ink, so both iterations are marked. This gives eight exportable strings and four exportable facts per direction.

### B · Where the scratch goes

Two public questions $U,V$ ask for different binary strings on the same input $x_1\ldots x_n$, all $1\le n\le4$, with just one answer row immediately below. For $q=0,1$ respectively the final test is

$$
z_i=\bigoplus_{j=i}^n\left(q\oplus\bigoplus_{k=1}^j x_k\right).
$$

XOR here describes the judge. Choose two ternary relations with rows $(a,b,a\oplus\bar b\oplus q)$ for bits $a$, $b\in\{\square,0,1\}$ and $\bar\square=0,\ \bar b=b$ on ink. The two tables are inequivalent even under permutation by parity of their fully inked rows.

Block $P$ sweeps east on the top row writing into row three from the input here and row three one column west, using table 0. Each root calls $P$ then sweeps west writing row two from row three here and row two one column east using table $q$. Both sweeps stop by the print frame. Induction east gives prefix parities. Induction west accumulates exactly the displayed answer. For `101` the scratch reads `110` and the answers are `010` and `111`. The caller supplied neither row three nor boundary cells.

With a three-by-three window (rows 0 through 2, columns $-1$ through 1), area is $3(n+2)$ including both outside reads, ink $3n$, slots three. One sweep has $n$ writes, $n$ tests and $n-1$ steps, hence $13n-1$ ticks and $W_n=(29n-1)/8$ cold work. Each root takes $26n-1$ ticks including entry. Caps of 18 area, 12 ink and 103 ticks suffice. Across 60 runs the tick sum is $2\sum_{n=1}^4 2^n(26n-1)=5036$.

### C · Is the intermediate skill worth teaching?

Use the same runs. Set $H=30,\rho=1/8,c=17,s=100,\gamma=128$ and all remaining prices one. Allow $L\le56$. Both tables use all six rows. Every answer column needs ink and the west table requires ink directly below it. Thus all $n$ scratch writes, all $n$ answer writes and both sweeps pass every enclosing and individual bypass test on every sheet. Each body observes the entire input, giving $B_P=36,B_U=36,B_V=42$ (30 patterns each). The shared design costs $L=36+1+5+2(1+5)=54$ versus $36+4(5)=56$ inline.

Teach $P$ before both roots. At width four $W=115/8$. The peaks are

$$
h_P=1+W=123/8,\quad h_V=1+\rho W+W=1099/64,\quad
h_U=h_V-4(1-\rho)=875/64.
$$

The second sweep of $U$ reuses four support units. Both withdrawals restore $119/4$ cold and increase cost on every sheet. The fork costs **$54+5036+18+300+2+114+22=5546$**. In $P$, even `0` and `1111` alone witness both the write and the sweep. The width-one sheet witnesses the sweep site despite taking no step.

**Controlled comparison.** Fix the expanded scripts and bindings. Give flat inlining even I5's placement-independent single-write practices $A,B$ for tables 0,1 respectively, each over every use with breadth 12, with no syntax surcharge. This favors the rival. Minima over teaching orders are

| Flat lessons | None | $A$ | $B$ | Both |
|---|---:|---:|---:|---:|
| $J$ | 7757 | 5622 | 6358 | 5615 |

To reproduce, take each subset, enumerate incomparable or either direction for every vertex pair, keep transitive strict orders with every lesson below a root and test covers by withdrawal. At width four start each root at $119/4$. For each write subtract $7/8$ times $27/8$ if its practice precedes it, otherwise $7/8$ if an ancestor knows its table. Whole roots never match one another. The same per-column discounts make width four maximal. A practice costs $35/8$ less $7/8$ if an ancestor knows its table. For example $A$ alone before both gives peaks $49/8,287/16$. With both practices, $A\to U,A\to V,B\to V$ eliminates both hinges. Factoring out $P$ without teaching it saves just two units on each flat score. Thus the gain survives separating storage from preparation. This proves a strict improvement over those flat inlinings alone.

### D · A conditional lesson

Print all four bit pairs $(f,x)$ over two empty answer cells in one request. Require $(\square,1-x)$ for $f=0$ and $(x,1-x)$ for $f=1$. Test $f=1$. If true, call $Q$ to copy $x$ into the first answer cell, then invert that cell into the second. Otherwise invert $x$ directly into the second. Use binary tables `00,11` and `01,10`. Both calls are marked since only $Q$ fills the first cell. Its site earns credit on exactly two of four sheets.

Set $H=c=6,\rho=1/8,\gamma=128$, other prices one. The guard costs $9/8$, each write $13/4$. Thus $h_Q=17/4$. The short branch stays at $43/8$, the long drops from $69/8$ to $185/32$. Teaching makes the root feasible and the cover necessary for this program. With $L=22$, ticks $2(9+15)=48$, area 4 and breadths 8 and 4, $J=22+48+4+2+1+12=89$.

A uniform variant asks for constant 1 in the first cell when flagged. Call $Q$ only when flagged to write a unary constant, then invert $x$ unconditionally. Both calls remain marked with one shared string. Now $h_Q=33/8$ and teaching lowers the peak from $17/2$ to $369/64$.

**Adversarial control.** Ask only for $1-x$ below the input on two sheets, with scratch one row farther down. Always call $Q$ with rows `0.,11` from input to scratch, then test $x=1$ and invert scratch if true, input otherwise. Discounting the call would give $(h_Q,h_{\rm cold},h_{\rm prepared})=(17/4,69/8,185/32)$ and cut the hinge charge from 336 to zero. On 0, skipping $Q$ still gives 1. On 1, skipping it leaves the inverse unsupported. Only one sheet witnesses the write. No fact or string transfers, the peak stays $69/8>6$ and the proposed edge fails withdrawal.

Using `00,11` instead leaves unused ink on 0 with identical costs and evidence. Append an east–west round trip or an empty literal guard to this copy inside $Q$. The respective triples (lesson, cold root, hypothetical discounted root) are $(9/2,71/8,93/16)$ and $(43/8,39/4,379/64)$. Bypassing either step alone misaligns the inverse on both sheets. Bypassing the empty guard changes nothing. On 0 the answer remains correct without the call, so neither variant grants relief.

**Unchanged-cost countercontrol.** Keep the plain `00,11` copy and change only the guard and arm order to `call Q; if scratch == 0: invert input into answer else: invert scratch into answer`. Both versions give answers `1,0` on inputs `0,1` respectively with $L=22$ (including eight table entries), 15 ticks per sheet, area 3 and identical cold loads.

On 0, skipping $Q$ leaves scratch blank, so the guard switches arms and inversion lacks support. On 1 the scratch arm already runs and likewise fails without $Q$. Skipping the copy alone has the same effects. The call and its write pass on both sheets, so $h_Q=17/4$ and $h_{\rm prepared}=185/32<H=6$. The hinge charge falls from $128(69/8-6)=336$ to zero. Artificial routing remains admissible. I8 should report such cases in evaluation without adding guard heuristics.

### E · Timed verification

Give both roots `0101010101` and `1010101010` above four answer rows. Require copies of the input everywhere except the last row of the second request, which requires its complement. Each checked east sweep writes four times per column, reading the previous row with D's copy or inverse table. Use vertical offsets 0 through 4. Each run has 50 visits (10 iterations and 40 writes), 59 positions, 260 ticks and area and peak ink 50. Every bypass fails since some required ink is missing.

Set all prices to one, $H=c=140,\rho=1/8$. The first root teaches the second by 30 copy supports alone. Withdrawal restores $1067/8$ from $857/8$. Breadths are 4 and 6, giving $J=34+1040+50+2+1+10=1137$. A Python `verify()` specialized to two such single-sweep roots took **1.981 ms median** (1.813–2.075 ms, 31 warmed single calls by `timeit`, CPython 3.11.0rc1, i7-1260P). Each timed call checked syntax, tables and order, ran all four cases and 200 diagnostics, derived exports and matches, tested withdrawal and computed exact `Fraction` scores. This measures no nested calls or search.

## 6. Independent replay and the I8 search boundary

**Verifier.** From code, tables, selected definitions and order pairs recompute $L$, bindings, canonical classes and call acyclicity. Check lexical exits and compute motion axes $A$ bottom-up for every definition. Steps contribute their axis, calls inherit the callee's set, sequences and guards take unions over all children, and other leaves contribute nothing. For either sweep require $\operatorname{axis}(d)\notin A(B)$ and set $A(\mathrm{Sweep}_d(B))=\{\operatorname{axis}(d)\}\cup A(B)$. By induction in dependency order these sets equal the axes in literal expansions, so the check is equivalent to §2 even for dormant code.

Execute the external cases, checking caps, supports, row use and answers. Recover and replay actual lesson intervals, run §3 diagnostics once per external visit, then derive exports and breadth. Check order, reachability, covers, peaks and withdrawals and sum $J$ exactly. No supplied trace or score is evidence.

**Cost model.** Write $m$ for prompt occurrences, $N=\sum_i n_i$ for total external visits, $v=|V|,e=|E|$. Fix the local vocabulary, offsets, arity and table bounds, so even $a!$ canonicalization is bounded. Count word operations and exact rational operations. Let $d$ count source words, $A$ bound initial frame area and $g$ bound one final judgment. Mere decidability, arbitrary unread code and arbitrarily large prompt fields preclude a bound in the four counts alone. With fixed description and prompt bounds and a fixed judge, $d,A,g$ are constants.

* Exactly $N$ diagnostics take at most $\sum_i n_i^2\le N^2$ visits and at most $N$ additional final tests. Straight-line writes can attain quadratic replay work. Let $S$ count exercise entries plus visits with lesson repetitions. Each external visit lies in at most $v$ selected intervals by acyclicity, so $S\le m+(v+2)N$ including at most $N$ new entries. A run touches only $O(n_i)$ sites beyond its input. Use a direct-address board with a margin doubled as needed up to $O(n_i+1)$, undoing writes and restoring focus, footprint and counters between runs. Summing allocations for both dimensions gives $O(A(1+n_i)+n_i^2)$ per prompt. Replay each lesson at its call and restore the same state before resuming, in $O(S)$ total replay work.
* Intern sheets by a trie over row-delimited frame contents. Start paths at the exercise definition and intern each (parent, site) pair only when the call executes. Never materialize paths through dormant code. Pairwise comparisons suffice for grouping, breadth and facts in $O(S^2)$. For every exported pattern and target exercise use linear prefix matching, marking interval endpoints and accumulating coverage by supplier. The sum of pattern plus target lengths over pairs is $O(S^2)$, including overlaps. Ignore empty strings. For each unit count distinct ancestor suppliers and remember the sole supplier if unique. Only those unique units return to full price on withdrawal.
* A Boolean order matrix gives transitivity and covers in $O(v^3)$. Scan coverage in $O(vS)$, then rescan child exercises once per incoming cover in $O(eS)$ total. Thus an execution-sensitive polynomial bound is $O(d^2+(m+N)(A+g)+N^2+S^2+v^3+(v+e)S)$ with $S\le m+(v+2)N$. For fixed $d,A,g$ put $R=m+(v+2)N$. The bound becomes $O(R^2+v^3+(v+e)R)$. Sums use eighths and a fixed set of rational tariffs, so common denominators and numerators have polynomial bit length.

An acyclic chain in which each definition calls the next twice and the last is empty can take exponentially many visits $N$ in source length $d$ without spending a body tick. Polynomial verification in input size also requires polynomial-time judges and a polynomial bound on $N$, for example through a polynomial visit cap or fixed program and footprint bounds.

**Coupled search.** Carry partial code, definition sharing, table bindings, observed projection constraints and possible teaching dependencies in the same branch. Three useful reductions follow.

1. Enumerate offset **sets** with a distinguished destination. For a fresh table fix the first binding by offset order up to simultaneous column renaming. For subsequent sites try relative bijections, including different destination roles. Delay canonical storage until rows are complete. At a new queried projection check the whole current relation. If unsupported, branch over $G\cup\{\square\}$ and insert the completed row. Reject a second support for any queried key in any direction. Blank commits impose the same constraints as ink. Every final row has a first external use, proving completeness along the branch of any feasible solution. Reprice earlier scans after row growth and compute bypass evidence only with final tables.
2. Index repeated expanded blocks as candidates for factoring, including whole sweeps. A call reuses code constraints, never a cached output independent of the local board. Branch on shared bodies before their rows are known. Static repetition sets priority only. Include even singly referenced definitions and keep inline alternatives. For a forced body prefix of cold weight $W$, $1+\rho W$ lower-bounds its eventual exercise load. Combine with unavoidable storage, ticks, footprint and stages. Do not charge provisional covers or assume that an observed blank stays blank.
3. For fixed code, tables and runs index exported strings and facts by the units they cover. Disconnected components of the undirected possible-transfer graph optimize separately for teaching. Every strict cover needs positive overlap, so no cover can cross components. Conversely the union of component orders preserves every price. This does not separate program synthesis across requests.

With fresh names normalized by first mention, all choices under the caps are finite. Exhausting all legal programs, fits, lesson subsets and orders with only valid lower-bound pruning therefore returns a minimum or proves infeasibility in this class. Search can still face $a!$ relative bindings, $(|G|+1)^K$ assignments for $K$ fresh keys and $3^{\binom v2}$ pair choices on $v$ vertices. Acyclic calls can expand exponentially in written size. These are enumeration bounds, not hardness theorems. I8 should report verified incumbents and outstanding lower bounds separately. No scaling guarantee follows from the witnesses.
