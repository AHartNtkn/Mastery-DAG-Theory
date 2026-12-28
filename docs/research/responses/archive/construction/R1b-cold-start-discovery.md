**Tentative solution (unapproved working baseline; Revision 7 audited by orchestrator and verified in production by Sol) · Baseline c9993d7**

# R1b. Cold-start discovery with one proof-producing chase

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

A spelling is a way to reach a value in the same graph in which we prove the request.
Compile the meanings in $R$ twice. Reading an occurrence supplies an equation. Running the constructor patterns as joins finds ways to write a value already in the graph.
A learned move can change both sides of this search. For example, it can expose an occurrence and prove an equality involving its meaning, or introduce a name and establish several facts about it.

## 1. Contract and experiment

Start each theory with [R0](R0-non-cheating-theory-input.md) $(T,R,Q)$, empty corpus and empty library.
Use the [R1a](R1a-derived-skills-and-coupled-library-learning.md) procedure on successful primitive DAGs. [E6 §§2–4](E6-deriving-skills-from-theories-and-tasks.md) motivates learning from explanations and measuring the cost of competing guards.
Scope here is admissible triples with structural formats, no required tests and conjunctive atomic goals without extra quantified variables.
Givens, names, linear one-hole meanings and joint existential laws are allowed. Use the indicated requests alone in each presentation.
The sampler selects raw prompts by the following fixed manifest. Only the sampler sees input trees. Wake receives a request, its names, opaque field roots and givens.

| R0 presentation | Wake 1, one unit per entry | Wake 2, held out |
| --- | --- | --- |
| Reduced words | `aA`, `aAb`, `bBa` | `aAaAb` |
| Place value, addition | `29 + 1`, `39 + 1` | `199 + 1` |
| Extended geometry | I.1 twice | Dependent transfer |

I.1 has zero spelling inputs. The two independent invocations model frequency only. They provide one problem up to renaming.
For each row run Wake 1 independently per entry, Sleep once on all successes, then Wake 2 twice from fresh states with $L=\varnothing$ and with exactly Sleep's $L$.
No state, term pool, search history or proof crosses runs except through that library. Compare both arms even if Sleep returns nothing.

## 2. One state per prompt

* Intern sorted **literal** terms by symbol and ordered child IDs. Include names and the nullary or unary symbols $[p]$ indexed by occurrence. Interning a term asserts nothing.
* Keep a union-find over term IDs, an undirected explanation forest separate from path compression, and a hash index $f(\vec C)\mapsto C$ on current classes. Each key retains its literal applications.
* Store relations by predicate and class tuple, retaining every literal row and producing receipt. Index equality by the partition. Keep a chronological log of **all** published primitive vertices and a receipt multimap keyed by literal results.
* Keep a separate occurrence store with type, origin, observed label, obtained edges and their receipts. A follow is stable at (parent, index). Every formation allocates a new root and distinct copies under each edge, allocated lazily by path. Never union occurrences, tokens or receipts.
* Record one producer and output index per wire, including prompt sources. Record the fresh tuple, whole head and depth at each existential event. Keep fired trigger keys, pending demands and the current spelling chart below.

For all ties use lexicographic order of typed prefix serializations (UTF-8 tags and declared symbols, integers numerically, argument order preserved).
Use the least serialization over bound-variable numberings, set permutations and equation reversals for declarations, and over private ID renamings for Sleep graphs. Retain a map to the declared law for replay.
Allocate run IDs consecutively in creation order, children left to right before parents, sources in declaration-key order. Use least member ID for class keys and least (pointer occurrences, tree size, literal key) for a class representative.
Use that order for every scan and tie, including simultaneous outputs, with the earliest receipt first for duplicate literals. Private trials have private ID spaces and consume no public IDs.

**Publish and rebuild.** Insert terms with their subterms. On an equation joining distinct components append its literal edge labelled by its receipt, then union.
Rekey applications and relations. While applications $f(\vec u),f(\vec v)$ with equal child keys have different result classes, take the least such pair.
Explain the differing children, use one-position congruence left to right with the other arguments fixed, and fold the resulting equations by transitivity.
Process those receipts in production order, linking only distinct components. Intermediate applications already have the common key. Resume the rebuild scan after the chain.
No relational inference follows just from rekeying. To cite $P(\vec v)$, take an exact receipt if available, else the earliest row at that key and substitute along explained argument equalities in order, one position per action.

`Explain(u,v)` requires a common class. Reuse an exact receipt, otherwise use reflexivity for identical terms or walk the unique forest path from $u$ to $v$.
Reverse each opposed edge by symmetry and fold left by transitivity. Reuse exact receipts at every intermediate proof step outside calls. Explanations used to connect applications depend only on earlier edges.
Every law fires in its declared form with explicit literal terms and exact premise receipts. A reverse match can use that same equation edge backwards only through symmetry.
Proof bookkeeping operations also log their vertices. A new receipt for an already proved consequence need not change any class.

## 3. Compiling the joins

A variable ranges over classes of its sort. Compile $f(t_1,\ldots,t_k)$ by joining the child patterns to the application index on ordered arguments and returning its result column.
Repeated variables share a column. Equations identify result columns. A predicate joins against its relation table. Thus a row is a substitution of classes, even when a nested pattern matches through several merges.
At dispatch fix current representatives for variables, intern the instantiated premises and rebuild before citing them. Publish new head terms with the law receipt. Never insert a proposed conclusion as a fact during matching.

**Read demands.** Start with the field roots, givens and every goal subterm independent of outputs. Insert names and the closed theory subterms of $T,R,Q$ as syntax, including subterms of constructor bodies.
Demand the value at each field. For $[p]$ or $[p](u)$ read the label, follow each child, and instantiate exactly its defining equation with those pointers and that literal argument.
Rebuild after each definition. Demand the child applications of the instantiated body in preorder, including those inside arguments. Memoize by literal application. Reuse published reads, follows and definitions.
To check a format visit all its occurrences in breadth-first path order, obtaining missing observations by the same actions. Evaluate each declared Boolean neighborhood on those observations. A forbidden pattern ends that attempt.
A constructor constant in a pattern grants no definition receipt for any occurrence.

**Primitive triggers.**

1. For each premise-free, witness-free equation match either side against an existing class. Fill an unmatched variable from the pool below. Propose the other side in the matched class.
   Suppress generation in a direction increasing the multiplicity of any variable present on the matched side. Allow such a match if the entire other side already exists.
   Thus factoring is possible, while distributing a shared argument into two new products is disabled. This rule uses only variable occurrences.
2. For every other law join its premises, using the singleton empty row for true. Fill any remaining universals from the same pool. A head with witnesses allocates **one** fresh tuple for the whole head.
   Sources have depth zero. Each vertex takes the maximum depth of all incoming wires (empty maximum zero), adding one exactly at a fresh binder. Each output inherits that depth. Cap binder depth at two, including inside calls.
3. For unbound universals use classes of live names, closed theory subterms of $R$ and immediate arguments of matched premises whose classes contain a positive-arity application (count the two sides for equality). Bare-variable equation sides range over all present classes.
   Use one trigger per (law, direction if applicable, tuple of universal classes), rekeying fired tuples after merges. Suppress a witness-free relational head when its class tuple is present.
   Suppress $s=t$ as redundant only when **both** sides already exist by recursive application-index lookup and return the same class. A missing side still needs its node.
   Use §4 for existential attempts. Record law vertices inside a call as fired in all applicable directions, without suppressing any vertex of its checked expansion.

**Spelling joins.** At a rebuilt snapshot compute a least finite chart. Rows are $V(F,C,s)$ for a value of public type $F$ in class $C$, or $U(F,A,C,s)$ for a context at argument class $A$ with result $C$.
Here $s$ is the labelled tree prefix through the greatest constraint path length (default zero), including variable flags and missing edges. Compute separately for each requested format.
At composition check each child root as nonroot, rejecting violations there or below. Check the final root with its root flag true.
Keep the least (node count, spelling key, join key) finite recipe per row. Use child recipes as trees. A name leaf uses its own token and class.

For each constructor join its defining body exactly as above, replacing a value placeholder by a $V$ row and a context application by a $U$ row at the result of its argument pattern.
A hole ranges over existing classes and supplies $A$. Copy the body result to $C$. A body consisting of the hole gives the diagonal.
Iterate simultaneous rounds from empty until no improvement. Linearity makes each child a single use. No table equates two contexts as functions.
Join the goal atoms with valid root rows for the answer variables. Take the least result by total spelling size, ordered recipe keys and substitution.
This is a request for construction and proof. No chart row is an R0 fact.

**Finish.** Form the selected trees postorder, emitting variable leaves. Reuse the earliest already formed identical tree when its complete construction is recorded.
Read and demand the actual answer roots as for inputs, following into their own copies. Check their constraints. Instantiate the goals with these exact pointers, rebuild and cite every conjunct by §2.
Indeed, by induction on the recipe, the actual defining body at the supplied argument lands in its recorded class, modulo subsequent unions. Each child gets exactly the argument supplied by its join. Congruence and the read equation establish the parent case.
A missing proof here is an implementation error. There is no call to an admission, normalization or answer service.

## 4. Wake with a library

**One agenda.** Count binder vertices in the full expansion, including nested calls. A joint tuple counts once.
Priority 0 includes binder-free calls, witness-free conditional and relational rules and premise-free witness-free equations with zero missing proper subapplications on the proposed side.
Count distinct missing keys bottom up, stopping at variable bindings and sharing symbolic keys for repeated gaps. One gap gives priority 2. Reject directions with more gaps. Exclude the proposed root from the count.
Priority 1 selects **one event** per turn, either one primitive existential row or one entire call with one or more binders. Both arms check the chart and propagate priority 0 before another event.

**Focus events.** A support is the unordered set of literal occurrence handles and name tokens in an object. Use handle public types and name sorts, preserving kind. Let $G$ be the input field roots mentioned in the goal.
From initialization onward publish one event per newly obtained resource (singleton), first read or follow result (include handles and any read name), new literal atom and new interned term including subterms.
Include givens, transports, calls and rebuild proofs, even equations within one class. For event support $S\ne\varnothing$ enqueue $S$ and, if $S\cap G\ne\varnothing$, $S\cup G$. Never expand a class or enumerate subsets.
Skip a union if either set already exceeds the largest bucket arity. Record the unique parent $P(h)$ of each nonroot prompt handle $h$ from the published follow that obtains it.
Also propose chains when Wake obtains a prompt handle $h$, first reads it, first follows each child index from it or publishes a new defining equation at $h$.
For each distinct handle-only bucket arity $k>1$ in $L$, enqueue $\{h,P(h),\ldots,P^{k-1}(h)\}$ if all $k$ handles exist.
Enqueue the empty focus once after inputs and thereafter on a new term, atom or merge. Duplicate literals and private trials generate no events.
Index by the multiset of resource port types. Coalesce equal foci separately for each tier represented in the bucket (zero binders or positive binder count). Proposal never inspects guards.
For fixed $k$, each triggering event takes at most $k-1$ parent steps and proposes at most one chain. On $N$ obtained prompt handles there are at most $N$ distinct chains per $k$.
Different hole arguments can trigger retries. Dense evidence can still cost quadratic work.

**Retrieval.** Against the current published prefix debit $24+\sum_{s\in M}(p_s+g_s)$ **before** consulting imports, binding slots or probing. $M$ contains **every** skill with this resource type multiset, across all tiers.
Try every skill, type-preserving bijection and literal import match, respecting identity partitions, receipt multiplicities, term agreement and exact supports. Guard reads and follows are private per trial.
For unbound slots test writability by the least finite (sort, support) closure. Start with constants (empty support) and focused names (singleton supports).
Close under theory operations by unioning argument supports. A focused pointer meaning adds its own handle to the support of its required argument, or has singleton support when nullary.
Debit $a$ counting each skill with any passing trial once, including ineligible, redundant and over-depth successes. Only then filter for dispatch. Every retry pays both [R1a §3](R1a-derived-skills-and-coupled-library-learning.md#3-one-minimum-over-libraries-factorizations-and-solution-covers) charges anew.

**Dispatch.** For each passing trial with unbound term slots, e-match the expanded skill's nonvariable equation sides and premise arguments containing such slots and no local results against the current application index (§3).
Seed a row from each matched application. Extend only by matches agreeing on a shared initially unbound slot and binding another. Keep only rows covering all unbound slots. Never cross independent tables.
Preserve bound literals. For each newly bound slot use the least §2 representative of its matched class restricted to exact sort and support, rejecting rows missing one. Repeated uses take the same literal.
At priority 0 require zero binders and, for fully guard-bound trials, a new observation, definition, fact or merge by exact access records and §3 redundancy.
At priority 1 consider every witness-producing call on its own guard and effect. Premises established inside its expansion need no entry match.
Reject previously executed (skill, resource assignment, term assignment) triples. Check depths on all wires in private replay and reject any binder above depth two. Keep the earliest eligible receipt injection per binding.
Within a focus prefer priority 1 calls hitting an open goal as below. Rank ties and priority 0 calls by decreasing number of instantiated equation sides already present (recursive lookup excluding sides with local results), then decreasing expanded vertex count, then skill and binding keys.

Replay at most one chosen open DAG in Sleep's expanded order with fresh IDs. Publish cached probes once at their vertices. Discard every other trial's observations.
Use its exact wiring and actions. Buffer indexing until call completion, then publish in primitive order, rebuild and rekey fired rows.

**Common existential test.** Fix the entry bindings. For comparison only, expand local constructions by their known constructor bodies on the supplied children and replace an emitted leaf's meaning by its name. Leave opaque inputs opaque.
Use the primitive row's whole head or all exported facts and equations mentioning fresh names after this substitution, including the whole head of every binder in the expanded call.
Use one variable per fresh name throughout. Drop the candidate as covered iff the §3 join in the **entry** graph satisfies this conjunction with one consistent tuple of live name classes of the required sorts. Classes may repeat. No private conclusion enters the index.
For a goal hit leave one output open, bind all others to valid roots of the paid chart and require every goal atom independent of the open output to join.
Replace that output by a witness variable of matching public name type permitted as a leaf. Match a goal atom mentioning it to a conclusion, comparing existing ground parts by class, remaining structure literally and equations either way.

**Selection.** Give learned calls a turn on the input prefix before the first primitive batch. Between existential events propagate priority 0 to quiescence, checking the chart between batches.
If an uncovered primitive row hits a goal, take the least such row $r$. Try only $\mathrm{focus}(r)$, the union of supports of its universal representatives, if its bucket includes tier 1. A replacement must share a hit with $r$ on the same open atom, output and chart classes up to witness renaming.
If no primitive row hits, scan pending tier 1 foci even when $B_1$ is empty. Stop at the first goal hit. If none hits, use the first eligible call cached during this scan at the unchanged prefix.
Each scan calls Select in focus order. TryZero scans tier 0 to the first eligible call, replaying it and returning true, or returns false at exhaustion.
Order rows by (law, direction, class tuple). Freeze priority 0 and 2 batches, transport through unions, debit even stale proposals, recheck fired and redundant keys, fire if needed and rebuild.
For a raw priority 1 attempt debit one proposal and claim the key. Materialize all premises and citations, fire the whole head if maximum incoming depth is below two, then rebuild.

```text
Wake(prompt, L, cap):
    initialize sources, indices and input demands, rebuild
    while a next missing input action d exists (format checks then values, §3):
        TryZero()                                 # hold d fixed
        if d still missing: perform just d and rebuild
        consume satisfied demands, expanding children even for cached reads and definitions
        evaluate ready constraints, stopping on violation
    enqueue empty focus by bucket and set at_entry = true
    loop:
        if chart joins goal: return FinishAndSlice()
        if TryZero(): continue
        B0, B1, B2 = distinct eligible primitive rows, excluding covered rows in B1
        if B0 and not at_entry: run frozen B0 and continue
        at_entry = false
        if B1 has a goal hit:
            r = least row with a hit
            if compatible and Select(focus(r), 1, hits(r)) yields a call: replay it
            else: attempt r
            continue
        if pending tier 1 scan yields a hit or fallback: replay winner and continue
        if B0: run frozen B0 and continue
        if B1: attempt least row and continue
        if B2: run frozen B2 and continue
        return stalled

Select(F, i, required_hits = unrestricted):
    consume F from pending[i] if present, retrieve on current prefix and pay both charges
    return best eligible trial in tier i sharing a required hit if restricted, or none
```

**One ledger.** Use $(c,\lambda,h,\rho,b,e,d)=(1,1,1,3/2,1/16,1/16,1/16)$ everywhere. One unit is 16 ticks.
Give each Wake prompt $2^{20}$ ticks. Record the first checked success at its cumulative debit. With Sleep fixed at that training budget, prefix truncation gives paired Wake 2 coverage at every smaller integer cap.

| Event | Debit in ticks |
| --- | ---: |
| Each frozen primitive proposal (even stale) or raw priority 1 attempt (even on a depth skip) | 1 |
| Chart row inserted or strictly improved, once per winning row per round of each chart build | 1 |
| Any raw R0 action outside a call, including all access, failed search work, transports and finalization | 16 |
| Attempt a focus with compatible set $M$ | $24+\sum_{s\in M}(p_s+g_s)$ before probing |
| Complete that retrieval, even if no call dispatched | $a$, number of successful skills |

Here $p$ counts handle, name and term slots, $g$ counts import classes and external probe vertices.
Debit before committing each event. On insufficient balance stop immediately with exhaustion, publishing no pending trial. No refunds or restarts.
R1a charges a mastered call its full retrieval price. Replay every internal primitive and count it in the expansion log. Internal instructions and nested references incur no second execution debit. Extra proofs during post-call rebuild cost 16 per action. Any further retrieval pays afresh.
Structural focus generation, index scans, coverage and goal joins, binding enumeration, copying, slicing and independent verification are outside these abstract prices. Report actual work and elapsed time separately. No budget-dependent ranking is allowed.

## 5. Extraction, Sleep and guarantees

At success take the backward slice from answer roots, literal goal receipts and the first read and follow receipts for every node and edge of fields with constraints.
Keep all these results as external sinks throughout Sleep. A block proving a terminal equation must still deliver that literal equation to its sink.
Follow all producer wires including term supports, formation children, reads licensing follows, obtained edges licensing definitions, and all premise and equality citations.
Keep an entire binder and head even for one used projection. Retain original order, with the three identity partitions of R1a §1. Inline calls completely.
Replay the slice on the raw prompt with a fresh occurrence store, checking each literal action, the structural evidence and all terminal citations. Only checked slices enter the multiset. The Wake ledger retains work outside the slice.

Run production [R1a §§2–3](R1a-derived-skills-and-coupled-library-learning.md#2-where-the-open-graphs-come-from) unchanged at unit weights on the checked multiset. Keep the returned definitions, orders and port maps.
Report setup and corpus replay separately from Wake spend. Empty corpus gives the empty library. The score is a feasible upper bound. Flag interrupted searches.

**Soundness.** Initially the only facts are givens. Each new forest edge has an earlier proof or a checked law or definition instance. Rekeying changes lookup only.
Literal transport justifies every join used for inference. R0 extends every realization through each fresh tuple. The R1a Replay Lemma gives the same property for a call with its actual guard.
The chart argument and final replay therefore certify the returned spelling and goal for every legal witness choice. Failure gives no semantic verdict.

**Termination.** Every snapshot has finitely many classes, tuples, finite neighborhood profiles and foci. At fixed recipe size the spelling and join choices are finite, so strict chart improvements terminate.
Rebuild merges finitely many classes. Its proof intermediates lie at existing application keys. Read recursion descends finite spellings. Trials use finite prefix matches and finite support closure.
Each input iteration pays for a retrieval or one raw action. Each continuing search iteration pays for at least one proposal or retrieval. The ledger bounds growth even when new applications or names enable more rules.
Higher priorities can starve later batches. Local supports can miss bindings and a guard can pass without an eligible dispatch. There is no completeness or speedup guarantee.

## 6. Trace checks for Sol

In memory we applied R1a Revision 5's prompt provenance test before Sleep bucketing and §4's chain proposals in Wake. Hash seeds 42 and 17 agreed. Each held-out run and the separate nested check passed fresh R0 replay at the stated cap and exhausted one tick below.

**Words.** Read and follow $p:x\to q:X\to t$ with $X=x^{-1}$, obtaining $[p]=x[q]$ and $[q]=X[t]$. Both `aA` and `aAb` share the literal prefix labels.
On `aA` the empty read gives $[t]=e$. Then $a^{-1}e=a^{-1}$ and $aa^{-1}=e$ suffice for a formed empty answer.
On `aAb` and `bBa` take $(x,y)=(a,b),(b,a)$ respectively. Read $y$ at $t$, follow to $r$ and read empty. Then $[t]=y[r]=ye=y$ and $x(Xy)=(xX)y=ey$.
For the common left-identity proof put $Y=y^{-1},z=Y^{-1}$. Both $y,Y$ occur in $R$, so matching $e$ against $Yz=e$ needs just one new proper application $z$.
Use symmetry, congruence, associativity and transitivity to obtain $y=ye=y(Yz)=(yY)z=ez$ and $ey=e(ez)=(ee)z=ez=y$. Read back the formed answer and check adjacency.
On `aAaAb` both runs returned `b`. The definition at $h_5$ (vertex 16) requeues $\{h_2,h_3,h_4,h_5\}$. Receipts 8, 11, 14 and 16 bind $(x,y)=(a,b)$ and the cancellation replays at vertices 17–67.
Both six-action readers and all 51 cancellation actions survive in the 96-action checked slice. Wake made no primitive proposals. Raw actions, chart rows, singleton attempts, chain attempts and passing skills cost $38\cdot16+11+11\cdot29+8\cdot34+5=1{,}215$ ticks versus 7,802 primitive.

**Place value.** For $n=2,3$ read $F_n\to D_9\to\epsilon$ and $F_1\to\epsilon$, following each arrow.
The first three definitions give $[p]=[q](n)$, $[q](n)=[r](10n+9)$ and $[r](10n+9)=10n+9$. The second field gives $1$ by two definitions.
Associativity on the input sum creates $10n+(9+1)$. The term $9+1$ is literally the $10$ in $R$. The bare-side identity match supplies $10\cdot1=10$.
The join for reversed distribution now sees $10n+10\cdot1$ and supplies $10(n+1)$. Right identity exposes $10(n+1)+0$. Both $n+1$ terms already occur in $R$.
Extend the diagonal chart row for $\epsilon$ by $D_0$ at $n+1$, then $F_3$ or $F_4$. Follow both edges during readback.
For `199 + 1` the input path is $F_1\to D_9\to D_9\to\epsilon$. Put $P=10\cdot1+9$. Factoring $10P+10\cdot1$ may need the one new proper application $P+1$.
That application admits the same joins at $n=1$, giving $P+1=10\cdot2+0$. The chart can now build $\epsilon,D_0,D_0,F_2$ and certify `200`.

**Carry regression.** With field roots $p,s$ and inner 9 handle $r$, transitivity yields $[p]=[r](P)$ in the first priority 0 batch (baseline vertex 60). Even without a merge, $\{p,r\}\cup G=\{p,r,s\}$ queues the full focus. Coalesce repeats within that batch.
The 29-action skill binds $X=P$ via that import. Its bucket needs two word roots and a tail, so no single chain matches. Three handles, one slot, one import and six probes cost $24+4+7+1=36$ ticks on success. In memory 27/29 actions survived. Six attempts gave $347\cdot16+333+257+210+1=6{,}353$ ticks versus 135,161 primitive.

**Geometry.** From $D(A,B)$ derive $0<a$ for $a=d(A,B)$. The missing increment argument can bind the compound premise argument $a$, giving $a<a+a$.
Distance symmetry merges $a$ with $b=d(B,A)$. Substitute at the rightmost summand and separately at the left argument to supply $a<a+b$ and $b<a+a$.
Crossing at $(A,B,B,A)$ uses the former twice and the latter once. One depth-one firing on the resulting circles yields $O(C,c(A,B)),O(C,c(B,A))$ with the same fresh $C$.
Radius gives $d(A,C)=a,d(B,C)=b$. Reverse $a=b$ and compose. Emit $C$, read its variable token and transport through the defining equation.

**Transfer in memory.** Primitive propagation and one intersection yield an apex $C$, $D(A,C),D(C,A)$ and $d(C,A)=d(C,B)$. The ray $(A,C,A)$ supplies $\mathrm{Bet}(A,C,E)$. Radius gives $d(C,E)=d(C,A)$. Total $205\cdot16+42+28=3{,}350$ ticks.
The given $D(A,B)$ queues $\{A,B\}$ before any crossing premise or primitive existential row. The 22-action I.1 fires here. When $D(B,A)$ becomes available, the same $C$ covers both incidences and all reversed I.1 equations.
After propagation try only the ray focus $\{A,C\}$. Both I.1 orientations pass. The equality $d(C,A)=d(C,B)$ permits a hit on $d(C,E)=d(C,B)$, but neither orientation supplies $\mathrm{Bet}(A,C,E)$. Fire the primitive ray.
Both retrievals cost $24+2+1+1=28$ each. Total $183\cdot16+34+19+56=3{,}037$ ticks. Both slices have 53 actions, with 22/22 call actions retained in the learned arm.

**Separate nested check.** The [R1a worked corpus](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_r1a.py) includes two transfers, so this checks dispatch outside the §1 comparison. On $D(A,B)$ both the 12-action I.1 and 23-action $T$ pass in one retrieval costing $24+3+3+2=32$ ticks.
$T$ wins and replays I.1 then the dependent ray $(A,C,B)$ in one call. The next chart solves. One rebuild congruence, 24 raw finishing actions and six chart ticks bring the total to 438. Fresh replay retains 23/23 in 46 actions. All three Geometry runs have one binder at each depth and zero depth skips.

**Report.** Regenerate both arms per §1. Compare with the [baseline](R1b-empirical-report.md). Save ordered debits, stop reason, actions, selected keys, depths and skips, focus sources, full buckets, passing counts, bindings and checked slices.
For Sleep record sites, packs, lift trials, scores and library, time and peak memory. Trace which call outputs actually feed each held-out proof.
At any common cap count a gain only for checked learned-arm success and primitive failure there. Credit skill reuse only with a call vertex in the checked slice. Report losses and ties too. A lower replay score alone establishes no reach gain.
Keep [R1b](../briefs/R1b-cold-start-discovery.md) open pending production runs. Repeat across hash seeds and replay at the first checked cap and one tick below.
