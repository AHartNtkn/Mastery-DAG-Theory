**Draft — pending orchestrator & fresh adversarial audit**

# I4b. Learn shared equations from partially observed executions

**Recommendation.** Search for small systems of typed H1 equations. Unfold a proposed equation on every training occurrence, sharing its syntax and finite relations across all uses while keeping intermediate values unknown. Let the boundaries of unfinished computations become callable interfaces, including recursive ones. Fit routing and sharing in the same search. Spend the scarce combinatorial budget on where to cut, what to connect and which equations to identify. Solve the resulting value constraints together.

The critical experiment is whether a small number of proposed interfaces makes the unknown values cheap to infer. There is a tractable regime and a concrete way to detect leaving it. I would fund that experiment before extending the learner further. This is a design and hand analysis. The brief supplies the empirical figures. No new throughput, transfer or runtime result is claimed.

## 1. Where H2 spends its freedom

I use [H1](H1-weak-constraint-relational-language.md) for execution and [H2](H2-uniform-library-learning.md) for the comparison. Four distinctions matter.

1. **Eligibility versus service.** In `learner.learn/grow` reuse can exhaust the same counter as synthesis. In `search.synthesize` early solutions and partitions precede the late solve. Nested `Solver.solve` can try simple recursion early, but cases precede general joins. Even inside `joins.joins` the initial completions and generation of a whole sibling list can consume the allowance before a queue pop. The queue keys on the history of exposed outputs, so independent irrelevant prefixes multiply. The reported 99.5% is a symptom of this ordering, not a property of relational execution. Faster probing buys more attempts. It gives no bound on time to a composition.
2. **A missing example is sometimes already handled.** `Solver.recursive` can post a concrete missing result to a mutable occupied branch and `solve_partition` can revisit it. But if the answer is $F(x,h(t))$, observing the answer need not reveal $h(t)$. The computed extension in `joins` needs a usable value now. The two-use support search in `latent_pairs` cannot generally connect an unbounded number of dynamic uses of an unfinished recursive equation. The decisive statistic is how many calls remain ambiguous *after* propagating surrounding constraints. The reported 55–65% absence alone does not measure that.
3. **A call target is part of the hypothesis.** The emitted recursive call targets definition zero with public input sorts and public answer. Lifting a discriminant creates a helper after solving its arms. It cannot make that helper the open hypothesis inside those arms. A wrapper, a different result sort or an extra changing parameter is enough to expose the restriction. H1 already permits guarded private equations. Raising the depth limit cannot change a signature.
4. **One entry is compatible with many skills.** `public_case` asks one test to separate tasks into distinct cells. Otherwise growth can solve their union, so ten is a limit on this shortcut only. Growth accepts first coverage and compresses one incumbent. `sleep.proposals` explores aligned factors, consolidations and finite extractions. `learn` records passing images even for trials that lose, then freezes one best full image. An image ledger answers an accounting question. Using it as a menu of decompositions gives every small boundary or scheduling variation a vote. Simply keeping the cheapest image also hides choices about what can be practiced independently.

Keep the H1 checker, the distinction between observed and possible modes, and H2's pricing and certified rewrite arguments where applicable. Change the unit of search. Scheduling alone leaves the unknown values and missing interfaces untouched. Quotienting by a vector of successful forward answers loses exactly the distinctions needed for a new inverse use or a different boundary.

## 2. One hypothesis, many executions

### Contract and search bias

Fix the common signature, public declaration prefix, independently admitted presentation, full training multisets, response predicates, optional solved spellings, H1 profile, H2 prices and preparation policy. Fix search limits, deterministic tie order and pool size $K\ge1$ before learning. A task ID can index a report. It supplies no wire, partition, skill name or learning rule. Identical public situations must satisfy every applicable predicate. Different example spellings need not be incompatible. Use a solved spelling as a constructive branch, retain a predicate-only alternative, and never infer a unique label from rejection.

I would first search for **ground-producing modes**. In a mode some boundary ports are given and the rest are to be produced, possibly several together. A proposed dependency order must let the boxes acquire their enabling values and discharge. Include checks with no outputs. This is a search restriction. It sacrifices some networks that need interleaved partial refinement. It buys a way to reason about missing results without simulating arbitrary stores. Actual execution always uses H1's FIFO.

Maintain two linked objects.

* A finite graph of **definitions** with ordered arms, boxes, ports, aliases and typed holes. A choice at a site fixes it at every activation. A table name denotes one shared support. A recursive edge costs one ordinary call site plus its reachable definitions. No host function is a possible leaf.
* A graph of **occurrences** with one fresh set of locals per activation, equality on actual/formal connections, and the row's own public environment. Mark each cell separately with its possible values and whether the proposed mode can supply it. Initially only public inputs are supplied. A solved output constrains values without supplying anything. Keep every occurrence for acceptance and costs, even when identical constraints share storage.

For example, a constructor with a wanted root exposes field *demands*. To produce the root the fields still need sources. A ground input root can instead supply fields. Both uses have the same term equation. This distinction prevents a solver from manufacturing a runnable program by binding its answer first.

### How to discover the graph

Start with an open entry connecting inputs to answer on the entire multiset. Work at a frontier of typed wires. Each unresolved result or check is a goal. Use the following local edits on **any** goal, including inside an unfinished definition.

* Connect compatible wires or add one H1 box incident to the goal. Leave other ports as typed holes, attach existing wires, or share an existing producer. Also extend from a known wire toward an open port. Index the two frontiers by sort, enabling mask and available value constraints. Join by matching ports, rejecting inconsistent equalities and constructor tags immediately. A required constructor suggests its field goals in one step. An available constructor suggests all its projections together. For a new table use one unknown relation symbol on enum ports. For an existing table or call try all compatible directions lazily, including repeated actuals. A split can use a completed legal lower definition with H1's exact child rule. Give no negative evidence for a stall.
* Split a goal on a supplied legal discriminant. If computed, pay for its producer and pass the value to a definition. Partition occurrences by the actual guard, carrying all constraints into their arms. Unknown finite discriminants give conditional constraints until assigned. Prefer tests that resolve conflicting demands or expose a common constructor. Keep a joint unsplit goal available. A branch can itself call another partition. All cases, including the complement, must compile.
* **Name a boundary before solving it.** At a goal take its demanded wires and a subset of the live sources. They become result and given formals. Start with sources incident to constraints on the demands, then widen by one compatible port at a time. Retain the choice using all relevant context when it fits. A cut through a partially built connected region must expose every wire used on both sides, including aliases, guards and pinned values. Missing context cannot be read inside. Replace the region by a call and give the open definition the induced occurrences. Intern identical open syntax with its constraints, keeping alternative completions separate.
* **Identify two boundaries.** Match a new goal to a named boundary, including an ancestor, by a sort-preserving actual map. Require common syntax for the combined occurrences. A match to an ancestor closes a cycle. Generate matches from the index of result sorts and available source sorts as soon as the goal exists, before solving its arguments. A changed argument may itself be a hole. If a caller and a callee need an additional channel, widen the interface by one typed formal, put a fresh actual at **every** use including the back edge, and solve those new goals by the same edits. Try both given and produced roles. No transition function, initialization, traversal order or update site is supplied.

A useful pressure to widen is two isolated occurrences with the same mode, boundary alias partition, supplied values and observable environment but disjoint required outputs. A deterministic producing mode cannot identify them. Aliases matter even with no givens. For Bool tuples $001,011$, the calls $R(x,x,y)$ and $R(x,y,y)$ select different singletons. Preserve actual wire identity through substitution. An equality box between unknowns does not identify the wires.

Try passing a distinguishing source or an unknown enum column. Also propose widening without a witnessed conflict, since a hidden value can mask the conflict. Use Bool, available sorts and fresh enums of cardinality 1 through 10, paying for declarations. Break permutations only for wholly private interchangeable atoms, consistently across all uses. Larger finite states need more ports or explicit structure. Use declared trees for structured intermediates. This first search need not invent new tree datatypes.

Rank candidate cuts by repeated compatible boundary shapes, small arity and number of demands directly constrained. Rank matches with a witnessed smaller argument first. Compare shapes after abstracting values to typed variables while preserving wire equality. Shape coincidence **proposes** shared syntax. It never proves it. This gives a specific route to recursion even if the public wrapper occurs only once per row. Project the wrapper, name the goal on its contents, open a constructor on one side, then ask whether a field goal or an unsupplied argument of a new box can reuse that name. Exactly the same rule can identify two siblings, two unrelated callers or neither. No production mentions a sequence, a preferred field, a number of recursive children or a pairing between input and output constructors.

**Avoid enumerating wirings up front.** For an open port $p$ with candidate sources $S_p$, give the site one shared selector $s_p$ and each activation $i$ its own cell $v_{ip}$. Post $s_p=j\Rightarrow v_{ip}=v_{ij}^{\mathrm{source}}$ for each compatible $j$ at every active occurrence. Intersect the viable source sets across occurrences. A single empty value intersection rules out that source for that site under the current decisions. When projections are ground, implement this by intersecting postings keyed by occurrence, sort and value. Keep undecided sources with overlapping domains. Two ports selecting the same wire create an alias, so condition the table filter on the selectors too. New producers, wider cuts and a split into separate sites remain distinct alternatives. An empty selector domain refutes only the fixed site with that source set.

### Finite unfolding and joint inference

For each recursive component select a nonempty tuple of ground tree arguments per head. Require the sum of their unfolded sizes to decrease on each internal call, for example by a proper projection with the other selected arguments unchanged. Other arguments may change or grow. Check the inequality structurally or on each feasible training activation under its path conditions. The latter certifies only that unfolding. A child with unknown state can unfold immediately when the selected tree is known. If a rank or guard is unresolved, delay or branch under constraints. Bound the total number of activation nodes separately. Even strict descent can branch exponentially. Require H1 formation independently, including the prohibition on unconditional cycles and split cycles.

On this finite unfolding impose the equations of the selected boxes on the selected paths only. Use constructor unification with occurs checks, equality classes, grounded public reads, and finite domains for unknown atoms. Restrict unknown tree construction by explicit depth and node budgets, keeping terms symbolic until needed. Treat references as local identities reachable by allowed operations. Never learn an address constant. No value is chosen separately for a call once its body imposes equations on it.

For a table with column domains $D_1,\ldots,D_r$, a precise model uses shared inclusion bits $b_u$ for tuples $u\in\prod_j D_j$, with $1\le\sum b_u\le200$. An active use with complete tuple $v$ requires $b_v=1$. For a firing intended to finish in one pass, let $M$ be its supplied positions and $E$ its repeated-port equalities. Require

$$
\{u:b_u=1,\ u_M=v_M,\ u\text{ respects }E\}=\{v\}.
$$

This is exactly the support test for that mode, including inverse use. For fixed complete uses, take their distinct union and test every use against it. Every fitting support contains the union, so a conflicting survivor cannot be repaired by adding rows. With latent cells, keep domains of possible tuples per use. Propagate singletons and incompatible keyed projections across uses, then branch on the smallest remaining domain or eliminate a variable by joining its incident constraints and projecting it out, retaining witnesses. Enforce the row cap on the shared union. Materialize only tuples demanded by active uses in this fragment. For a wholly inactive site use an alternative legal body or decline the proposal. A later inverse use can invalidate an earlier choice, so reopen the joint constraints. Multiple tables work the same way.

A practical implementation can store keyed finite function cells for a chosen producing direction and add disequalities for inverse collisions on the observed uses. For example, if $R(a,b,c)$ contains $(0,0,1)$ and $(0,1,1)$, then $(a,c)=(0,1)$ cannot produce $b$. Guessing one satisfying witness would pass a purely existential check. H1 would sleep. A named definition also needs its actual guard enabled in the proposed direction. If it sleeps, the fact that its mathematical relation is invertible is insufficient.

**Conditional soundness of inference.** Fix syntax, actual maps, paths, a finite decreasing unfolding and the single-pass modes above. Assume exact primitive constraints, completed calls checked in their proposed modes, and ordinary producing steps ordered with givens available. Each satisfying assignment supplies a row-consistent derivation. Induct on unfolding height and within an activation on dependency order. Primitives agree with their graphs, each table has its unique surviving tuple, and a child supplies the values constrained at its caller. Conversely an execution following those modes and bounds supplies such an assignment by recording its values and used tuples. This argument covers positive producing bodies with solved demands. Handle completed splits by actual bounded probes and opaque predicates by testing finished outputs. It proves neither that the syntax search finds the graph nor that paper, firing order and clock will permit execution. Use independent replay even for an apparently forced assignment.

### Give each kind of progress service

Use resumable queues for local connections and reuse, joining frontiers, naming and identifying interfaces including widening, guard refinements, and finite constraint decisions. Give each nonempty queue one quantum per round. Within each queue rotate among live goals, and interleave the oldest continuation with the best ranked one. Use estimated added encoded bytes, then fewer unresolved port domains, then structural order for the ranked turn. Queue continuations for **partial** port maps, complements, new uses and joins. Never require all siblings to be generated to admit a child.

```text
seed the common entry with every training occurrence
while work remains and the declared limits permit:
    for each queue in fixed rotation:
        resume one continuation for at most q elementary debits
        save its cursor if unfinished
        index new facts and enqueue only affected continuations
        on a complete assignment send its image to independent verification
        on failure block that exact assignment or a proved inconsistent subset
return the bounded pool of verified full images, or report failure
```

Count attempted incidences, inspected values, tuple supports, activation nodes and elimination entries, including failed work. Slice long vector operations, hash comparisons and propagation as well. Account separately for verifier calls, ticks, memory and elapsed time, with a fixed cap on submitted images. Finish every submitted replay. Bound live search memory, reporting any eviction, width cutoff or unfinished cursor as truncation. If a budget cannot fit an initial full-data pass, report that directly.

With five continuously ready queues and equal quanta, each gets at least $\lfloor B/(5q)\rfloor$ turns of at most $q$ debits each in $B$ search debits, absent another stopping limit. With $q=10$ and $B=100000$ that is 2,000 turns each. These units differ from H2 expansions. This bounds competition between queues only. Log time to the first actual joined graph, private back edge and solved support. If they never become eligible, changing shares is the wrong remedy. Prioritize the frontier that would supply the missing ports. An inconsistent partial wiring can be pruned. Resource failure on a particular ordered image justifies blocking that image, never every equivalent conjunction.

## 3. Three derivations to try to break

### A. The intermediate answer is unknowable from the row alone

Take a public wrapper $W(L)$, where $L=N\mid C(\mathrm{Bool},L)$, and a Bool answer. Write the contents as words. Train on the empty word giving 0 and on $00,01,10,11$ giving $0,1,1,0$. Neither singleton occurs.

Project $W$, name the remaining Bool goal $h(L)$ and partition on its tag. On $N$ a literal works. On $C$ project $x,t$. Neither $x$ nor a constant works. Attach a fresh ternary enum table to the result and $x$. Its unsupplied Bool argument matches $h$ on $t$. The tag guard and strict projection permit the edge. This is a join between an open input of a box and a private result. The search can form it without a single concrete intermediate answer.

Write $a=F(0,0)$ and $b=F(1,0)$ for the two singleton results. The four rows impose

$$
F(0,a)=0,\quad F(0,b)=1,\quad F(1,a)=1,\quad F(1,b)=0.
$$

Thus $a\ne b$. Either orientation works. With $(a,b)=(0,1)$ the table is exclusive-or. With $(1,0)$ it is its complement. Both terminate by descent and disagree already on $0$. A further training observation of $000\mapsto0$ distinguishes them. Without it the learner must live with the ambiguity. A purported universal transfer guarantee fails even for these tiny hypotheses.

### B. The state is forced by an overlap

Keep the wrapper and use $L$ itself as the answer. Supply exactly these solved pairs.

| Contents | Answer |
|---|---|
| 000 | 000 |
| 010 | 001 |
| 100 | 011 |
| 110 | 010 |

Name a goal on the contents. After opening one constructor on each side, matching the two remaining list ports to that goal gives a tentative recursive call. In the same empty record environment, suffix $00$ would have to give both $00$ and $11$. Reject this identification with just one input. Widen by a Bool given $q$. A constant at the wrapper, an available wire for the demanded output field and one new relation to supply the changed actual give the following candidate. Each line abbreviates ordinary H1 syntax.

```text
Entry(w,o) [true]    { W(w;s) q=0 H(s,q,o) }
H(s,q,o)   [tag s=N] { N(o) }
           [tag s=C] { C(s;x,t) F(q,x,r) H(t,r,u) C(o;q,u) }
```

The repeated use of $q$ as an output field is a wiring choice. Under it the first answer field fixes the initial literal. The next two fields reveal the next states. At position one the required tuples are $000,011$. Position two adds $101,110$. The union is functional and covers all four keys. At position three even the unobserved final transition is determined. The supplied mask on the first two table columns therefore suffices everywhere. The empty arm needs no answer example at the public interface. It is reached by unfolding. At runtime the tag enables projection, the table grounds the next state, and the output constructors can finish from the bottom.

Even allowing a learned field $G(q,x)$ in this particular two-state factorization, the two histories ending after first bits 0 and 1 give different next outputs on a common next bit 0. They must reach distinct states. Both second bits occur in both states, fixing $G$ on both states independently of the bit. The last output reveals the state after each second bit. Hence the transition table is identified up to state names within that factorization. Other H1 graphs remain possible. The test of discovery is to obtain the interface, wiring and table from the rows with no supplied alignment. Seeding the displayed body would invalidate the test.

### C. Two tasks can determine one relation

Use a public Bool discriminant, two data ports and an answer of the same three-atom enum. In one case observe the three pairs $0\mapsto2,1\mapsto0,2\mapsto1$ on the first data port with the second varying independently. In the other case require $2\mapsto0,0\mapsto1,1\mapsto2$ on that port. A binary table on the first port and answer fits the first cell. The reversed port map satisfies the second with the same three tuples. Both masks have singleton supports. The unused data port need not cross the cut. This test should also work in reverse task order. A separate inverse table is an avoidable cost. For a many-to-one relation the collision test above explains exactly when that economy fails.


## 4. Scaling the joint problem and limiting the output

### Routing is an ordinary paid decision graph

Use a single entry. Index distinct observations of each legal public or computed test by the occurrences reaching the node. Try the full observed split when legal. For a large alphabet propose the first nine encodable occupied values in ordinal order and recurse on the complement, as well as refinements driven by conflicting demands. For several operands propose successive tests on the remaining conflicts. Reuse a continuation whenever its interface and joint constraints permit it. Do not enumerate all subsets before admitting a partition. The chain proposal is just a way to compile a partition of one H1 operand within the arm cap. It makes no assertion that each value is a task.

Once a guard is fixed on supplied values, solve its disjoint occurrence groups independently **conditional on** the shared symbols and boundary choices. Keep alternatives indexed by required dependencies and supplied modes. To combine them, join on the shared choices, union dependencies, charge shared bytes once and recheck every affected mode. Reuse identical subproblems. When the only common choice is an already fixed relation, there is no need to multiply local proofs of feasibility. For price search keep bounded alternatives per interface, including possibilities that share more but cost more locally. Reopen the split or shared relation on conflict. Local price dominance is unsafe when future callers can share work or change preparation. Only score actual complete packages.

**A capacity check at 150.** Suppose a public Label input has 150 occupied encodable values and an additional absence value. Each occupied value demands a distinct permuted Label literal as answer. There is no record lookup and no other input. A chain of 16 nine-name tests with an ELSE call, followed by six names and an empty ELSE, uses 17 definitions. Each head takes two ports. By H1 §4 the total in bytes is

$$
4+17(2+1+2+1)+150(5+3)+16(5+4)+5=1455.
$$

The terms are header, directory plus definition prefixes, literal arms, two-port forwarding arms and final ELSE. No table indexes a Label. The final empty complement would stick on absence, so the claim excludes that input. The one-test proposal cannot express this partition. Its chained refinement takes at most 17 dispatches per occupied input. The 150 literal fits can be read directly from their groups. This is a check on fan-out and encoding only. A permutation with no further structure is honestly being stored. It gives no evidence of generalization or of fitting 150 unrelated procedures.

More generally for $n$ occurrences and a chosen tree of depth $d$, assigning occurrences to groups takes $O(nd)$ test visits given indexed observations. Searching over tests and computing them costs extra. If many tasks share one procedure the best dispatch may cost zero extra boxes. If two identical prompts require disjoint answers there is no solution. If distinguishing information exists only in external IDs there is no legal test for it. Even with perfect routing the default 4096 bytes and 255 definitions per namespace are real bounds. Feasibility of each task separately implies no joint size guarantee.

### A mixed family with a checkable scaling prediction

Here is a harder control where all 150 functions differ and a shared implementation fits. Keep the same labels. The four entry ports are Label, a constructor packing six ternary atoms, a list of six-valued indices and an answer list of ternary atoms. For each label choose a different permutation of the six positions. At each requested index emit the selected atom after one common cyclic renaming of the three atoms. Neither permutation nor renaming enters the learner. Supply the empty word and all 36 length-two words crossed with eight tuples (all zero, all two, and each single 1 among zeros) per label. That is 44,400 occurrences and no singleton word.

One feasible syntax has each named arm open the tuple and pass its six fields in some order, the input list and the result to the same eight-port definition. Its empty arm builds the empty answer. Its other arm opens the list, calls an eight-port definition on the index, six atoms and a fresh result, calls itself on the same atoms and the tail with a fresh answer tail, and builds the answer node. The index definition has six guards, each using the same binary three-row table on one formal and the result. All constructor and table firings have a producing direction. Every public difference in behavior costs actual wiring.

| H1 item | Bytes |
|---|---:|
| Header, two enums, tuple and two list declarations | $4+4+9+12=29$ |
| Seventeen four-port definition prefixes including directory | $17\cdot8=136$ |
| Named arms with seven- and eight-port boxes packed together | $150(5+\lceil107/8\rceil)=2850$ |
| Forwarding and final complement | $16(5+5)+5=165$ |
| Recursive definition with one unary box and a separate four-box arm | $12+8+5+\lceil174/8\rceil=47$ |
| Index definition and table including directories | $12+6(5+4)+9=75$ |
| **Total** | **3302** |

The useful scaling test is conditional on discovering the common body once. Fix the router, tuple projection and shared body above, including the common table site with unknown rows. Leave each of the six data ports at each named call free to select any of the six projected fields. In this example, projecting the answer and following the index guard yields one demanded table output per field use. The constant tuples force the images of 0 and 2. At each index exactly one single-1 tuple changes the answer, forcing the source column and the image of 1. Thus comparing candidate columns against their demands takes at most six comparisons per position per activated data row. Across labels the maps are independent given the shared body and support. There is no product of 150 permutation searches. The column test is the ordinary port-domain intersection from §2. It uses no permutation oracle or all-different assumption. In general a source can repeat.

This predicts linear additional constraint work in the number of labels for this fixed body. Discovery must still find the body and decide to share it. Measure that separately by recording how often the same open interface is solved afresh. Supplying the shared definition, its guard operand, or the field correspondence to the learner would defeat this control. The byte calculation establishes space in the image only. All occurrences still require independent execution.

### Decide what a different decomposition means

Separate the verification log from the H3 pool. Keep a predeclared bound of $K$ **whole verified packages**, with the following proposed selection policy. It is a search preference subject to downstream testing.

1. Deduplicate exact canonical structure using H1 §6, retaining ordered sites and actual boundary sorts. For each remaining package build a second, coarser description from training traces and syntax. Record a feature for each used named boundary giving its typed interface, observed masks, set of canonical training prompts reaching it, and whether it belongs to a recursive component. Record edges between these descriptions with actual port correspondences, including table uses, and a feature for each recursive component's boundary set. Keep public positions fixed. Number private sorts consistently by structural traversal. Include primitive kinds inside a named body as a set. Ignore local names, occurrence counts and box order in this description.
2. Group equal feature sets, keeping the best by H2's $(J,B,\mathrm{bytes})$ in each group. Select the overall best first. Then repeatedly maximize minimum Jaccard distance to those selected, breaking ties by the same price order. Stop at $K$ or exhaustion. Take distance zero for two empty sets. Compute distances only to each newly selected member, updating minima, for at most $K$ passes over the group representatives.
3. Supply exact images, dependencies, actual mode witnesses, occurrence traces and price components. Distinguish a mask observed inside a caller from a separately replayed standalone skill. Treat every recombination as a new package requiring validation. Freeze the pool and selection policy on training alone. Freeze the downstream choice too before testing transfer once.

For example, changing box order while retaining the same edges, primitives and masks can change cost and still occupy one place. Replacing two local tables by one relation used in opposite directions changes both the caller sets and masks. Naming a repeated subgraph can expose a new preparation opportunity. These alternatives deserve comparison. The coarse description can merge different computations and can reward gratuitous boundaries. It never licenses an executable substitution. Measure the downstream price lost relative to the entire verified log on small training runs, including under different predeclared preparations. If it loses valuable options, that is evidence against the selection policy. A cap guarantees compactness, not usefulness or global optimality.

## 5. What can actually be guaranteed

For a fixed graph with exposed tuples, bounded arity and fixed finite alphabets, collecting support and checking indexed projections costs linear time in activated tuple volume for a fixed set of masks. In example B that is linear in total input length. With hidden values let $m$ count variables and factors after unfolding and finite encoding, $D$ bound domain size, and $w$ be induced width of a chosen elimination order in the primal graph. Connect all variables sharing a factor, then when eliminating a variable connect its remaining neighbors. Include shared table entries, guard choices and auxiliaries for cardinality constraints. Count any initial factor construction separately.

An elimination step forms a table on at most $w+1$ variables and keeps a projection on at most $w$. With indexed factors, charging each incident factor when consumed, this gives $O(mD^{w+1})$ work and $O(mD^w)$ stored projected entries plus inputs and working space. This is a bound on a specified finite subproblem. A single relation of five ten-atom columns already has 100,000 possible tuples before pruning. A naive global row-count factor can destroy sparsity. Small state cardinality alone does not bound width. Repeated calls to the same unknown table can connect every row.

The main unknown is the number of plausible graphs before one reaches this regime. Indexed matching, incremental constraints, rank checks and early predicate-independent contradictions reduce wasted work. None bounds that number polynomially. A weak predicate may offer no gradient at all. A bounded search can miss a tiny program. Report failure or truncation separately from a proved conflict. Never use a width cutoff as evidence against the underlying theory.

**Representation can dominate inference.** A declared tree gives constructor boundaries, local inverse projections and a size rank. A flat chain of records requires explicit link, label and identity operations. A partial link may return absence or enter a cycle. A decreasing rank on reachable acyclic links can be checked offline on each training prompt when such a path exists. It grants no runtime distance oracle. For a genuinely cyclic traversal, a bounded unfolding with a paid stopping test needs its own justification. The initial tree-ranked search has a real blind spot there. A spatial presentation with paid local adjacency can expose relationships a serialized presentation obscures. Ambiguous neighborhoods can also multiply candidate correspondences. No global ordering, grouping, reverse edge, coordinate arithmetic or selected path comes for free. Compare renderings only after independent provenance review. Providing a parsed answer-bearing structure or a latent-state annotation would change the problem.

### Acceptance and a falsifiable first experiment

Validate formation including anchored sorts, productivity, guard coverage, strata, arities, wire and box limits, namespace and byte limits. Normalize, encode, decode, check the public prefix and byte round trip as in `model.checked_image`. Run the independent H1 engine on the decoded image with only the public prompt and unknown answer, at the fixed profile, on **every occurrence**. Require success and whole-response acceptance everywhere. Charge full emission, failed work, peak paper and fresh effort counters using `model.score_image`. Retain multiplicities throughout. Neither an assignment nor a solver trace enters execution. A claim over a larger admitted domain still needs H1 §3's separate semantic and bounded-progress arguments.

I would stage one experiment with a common learner configuration and no per-family generators.

* Start with A–C, changing symbol names, port order and wrappers under legal re-encodings. Include a conflicting inverse and an indistinguishable-prompt negative control. Check for an actual private cycle with changing state in B, and inspect the ambiguity in A. These are diagnostics of discovery. Acceptance permits any legal solution.
* Generate independent training corpora with whole trajectories and separately controlled presence of intermediate prompts, including none. Vary the number of tasks through 50, 100 and 150, first for the routing check, then for mixed shared finite and recursive relations whose joint H1 feasibility is witnessed independently. Keep generator internals and witness libraries inaccessible to learning. Use every row of each specified corpus. No filtering of difficult occurrences or tuning against transfer.
* Fix and publish the budgets, memory, prices, pool cap, tie rules and evaluation protocol before running. Compare against H2 on equal external resources. Record service by queue, attempted and completed interfaces, peak unfolding size and width, surviving support choices, routing bytes, full coverage, verification cost, distinct boundaries, pool size and downstream training cost. Compare against scheduling alone and against fixing recursive interfaces to the public one. Seal choices before revealing any independent results.

Reject the scaling claim if only dispatch scales, if the solver needs supplied hidden alignments, if joining groups routinely reconstructs the full product, or if the pool buys diversity by losing the useful shared skills. The decisive positive result would be bounded, independently replayed joint solutions on the mixed cases with little growth in the width of the unresolved constraints. Until measured, that is a prediction. The case for trying this design is that all four failure mechanisms can be confronted in ordinary H1 syntax, and the remaining sources of exponential work can be measured separately.
