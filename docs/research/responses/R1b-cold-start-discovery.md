**Draft Revision 4 — pending orchestrator adversarial audit · Baseline a2e3b65**

# R1b. Cold-start discovery with one proof-producing chase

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
   Claim an existential key on attempt, materialize its premises and skip the binder if too deep. Record law vertices inside a call as fired in all applicable directions, without suppressing any vertex of its checked expansion.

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

**Dirty foci.** A focus is an unordered subset of obtained handles and in-scope name tokens with a type multiset occurring in $L$. Admit the empty focus after input demands finish.
On publication, including rebuild, stamp each resource mentioned in a new observation, literal fact or term, and every resource in either class of a merge, with the event number.
Stamp the empty focus on any new term, relation row or merge in the indices. Private trials and duplicate receipts change no stamps.
A nonempty focus takes its members' maximum stamp (initially zero). Attempt only new foci or those whose stamp advanced since their last attempt. Save the current stamp **before** replay.

**Retrieval.** On every attempt pay [R1a §3](R1a-derived-skills-and-coupled-library-learning.md#3-one-minimum-over-libraries-factorizations-and-solution-covers) for the entire compatible bucket $M$ against the published prefix.
Try every skill, type-preserving bijection and literal import match, respecting identity partitions, receipt multiplicities, term agreement and exact supports. Guard reads and follows are private per trial.
For unbound slots test writability by the least finite (sort, support) closure. Start with constants (empty support) and focused names (singleton supports).
Close under theory operations by unioning argument supports. A focused pointer meaning adds its own handle to the support of its required argument, or has singleton support when nullary.
Count each skill with any passing trial once in $a$. Complete both ledger charges before dispatch, even if no call will run.

**Dispatch.** For each passing trial with unbound term slots, e-match the expanded skill's nonvariable equation sides and premise arguments containing such slots and no local results against the current application index (§3).
Seed a row from each matched application. Extend only by matches agreeing on a shared initially unbound slot and binding another. Keep only rows covering all unbound slots. Never cross independent tables.
Preserve bound literals. For each newly bound slot use the least §2 representative of its matched class restricted to exact sort and support, rejecting rows missing one. Repeated uses take the same literal.
For a trial with no unbound slots require some new observation, fact, merge or fresh witness. Compare instantiated effects with the prefix using §3 redundancy tests and exact read, follow and definition records.
Keep one earliest injection per literal binding. Exclude previously executed (skill, resource assignment, term assignment) and calls exceeding the depth cap, computed by propagating depths through the expanded wires.
Rank by decreasing number of instantiated equation sides already present in the application index (lookup recursively, ignoring sides containing local results), then decreasing expanded vertex count, then skill and binding keys.
Take at most one call per retrieval. Even an unsuccessful retrieval consumes budget. A successful guard says nothing about later usefulness.

Replay the chosen open DAG in Sleep's expanded order with fresh IDs. Publish cached probes once at their vertices. Discard every other trial's observations.
Use exactly its citations, import wiring and literal actions. Buffer graph indexing until the end of the call, then publish to the same indices in primitive order and rebuild.
A learned proof can thus merge classes, add a join row or introduce a witness usable by the next primitive trigger. No learned conclusion is asserted on trust.

**Agenda.** For a premise-free, witness-free equation count the distinct missing proper subapplications of the proposed side by bottom-up lookup, identifying repeated missing keys symbolically. Stop lookup at variable bindings.
Allow at most one. Give priority 0 to zero missing and to witness-free conditional or relational steps, 1 to existential steps and 2 to one missing.
The proposed root can be added directly at the matched class. Thus $x=x\cdot1$ can add a self-loop. Matching consults its finite key and never unfolds the infinite tree of representatives.
Freeze each batch. Transport its saved substitutions through intervening unions. Skip fired or redundant rows on recheck and defer newly enabled rows to the next batch.

```text
Wake(prompt, L, cap):
    initialize sources, indices and input demands, rebuild
    while a next missing input action d exists (format checks then values, §3):
        Offer(L)                                  # hold d fixed across replay
        if d still missing: perform just d and rebuild
        consume satisfied demands, expanding children even for cached reads and definitions
        evaluate ready constraints, stopping on violation
    loop:
        if chart joins goal: return FinishAndSlice()
        changed = Offer(L)
        if changed and chart joins goal: return FinishAndSlice()
        rows = distinct eligible primitive triggers at this snapshot
        if rows empty:
            if changed: continue
            return stalled
        batch = rows of minimum priority, sorted by (law, direction, class tuple)
        for row in batch:
            debit proposal, recheck, realize and fire if still needed, rebuild

Offer(L):
    freeze sorted list of eligible dirty foci at entry
    for focus in list:
        save stamp, retrieve on current prefix, dispatch if possible, rebuild
    return whether any call ran
```

**One ledger.** Use $(c,\lambda,h,\rho,b,e,d)=(1,1,1,3/2,1/16,1/16,1/16)$ everywhere. One unit is 16 ticks.
Give each Wake prompt $2^{20}$ ticks. Record the first checked success at its cumulative debit. With Sleep fixed at that training budget, prefix truncation gives paired Wake 2 coverage at every smaller integer cap.

| Event | Debit in ticks |
| --- | ---: |
| Primitive proposal in a batch, including a stale one | 1 |
| Chart row inserted or strictly improved, once per winning row per round of each chart build | 1 |
| Any raw R0 action outside a call, including all access, failed search work, transports and finalization | 16 |
| Attempt a focus with compatible set $M$ | $24+\sum_{s\in M}(p_s+g_s)$ before probing |
| Complete that retrieval, even if no call dispatched | $a$, number of successful skills |

Here $p$ counts handle, name and term slots, $g$ counts import classes and external probe vertices.
Debit before committing each event. On insufficient balance stop immediately with exhaustion, publishing no pending trial. No refunds or restarts.
R1a charges a mastered call its full retrieval price. Replay every internal primitive and count it in the expansion log. Internal instructions and nested references incur no second execution debit. Extra proofs during post-call rebuild cost 16 per action. Any further retrieval pays afresh.
Index scans, failed partial joins, binding enumeration, copying, slicing and independent verification are outside these abstract prices. Report actual work and elapsed time separately. No budget-dependent ranking is allowed.

## 5. Extraction, Sleep and guarantees

At success take the backward slice from answer roots, literal goal receipts and the first read and follow receipts for every node and edge of fields with constraints.
Keep all these results as external sinks throughout Sleep. A block proving a terminal equation must still deliver that literal equation to its sink.
Follow all producer wires including term supports, formation children, reads licensing follows, obtained edges licensing definitions, and all premise and equality citations.
Keep an entire binder and head even for one used projection. Retain original order, with the three identity partitions of R1a §1. Inline calls completely.
Replay the slice on the raw prompt with a fresh occurrence store, checking each literal action, the structural evidence and all terminal citations. Only checked slices enter the multiset. The Wake ledger retains work outside the slice.

Sleep runs [R1a §§2–3](R1a-derived-skills-and-coupled-library-learning.md#2-where-the-open-graphs-come-from) on the accumulated multiset at unit weights.
Freeze the catalogue over all permitted block variants, contractible cuts and replayable lifts. Jointly minimize over variants, libraries, exact covers, factorizations and quotient orders.
Price each unfolding against its own preceding primitive prefix with private probes. Reserve the maximum retrieval price per written reference across its unfoldings.
Minimize $J$ (headers, residual definition vertices, reserves and weighted run costs), then unfolded reference count, then serialization. Keep the winning definitions with orders and port maps.
Report setup and corpus replay separately from Wake spend. Empty corpus gives the empty library. Exact Sleep can be prohibitive. An interrupted optimization has no certified Sleep result.

**Soundness.** Initially the only facts are givens. Each new forest edge has an earlier proof or a checked law or definition instance. Rekeying changes lookup only.
Literal transport justifies every join used for inference. R0 extends every realization through each fresh tuple. The R1a Replay Lemma gives the same property for a call with its actual guard.
The chart argument and final replay therefore certify the returned spelling and goal for every legal witness choice. Failure gives no semantic verdict.

**Termination.** Every snapshot has finitely many classes, tuples, finite neighborhood profiles and foci. At fixed recipe size the spelling and join choices are finite, so strict chart improvements terminate.
Rebuild merges finitely many classes. Its proof intermediates lie at existing application keys. Read recursion descends finite spellings. Trials use finite prefix matches and finite support closure.
Each input iteration pays for a retrieval or one raw action. Each continuing search iteration pays for at least one proposal or retrieval. The ledger bounds growth even when new applications or names enable more rules.
Higher priorities can starve later batches. Missing bindings, deeper witnesses and expansions outside the filters can prevent success. R1a gives finite Sleep termination without an efficiency or transfer guarantee.

## 6. Trace checks for Sol

These are reachable joins and their primitive justifications, not measured runs or assertions about the winning cuts. A forest can connect the same endpoints in a different order.
The manifest supplies no outputs. The following spellings, bindings and proof paths belong only to the checks.

**Words.** Read and follow $p:x\to q:X\to t$ with $X=x^{-1}$, obtaining $[p]=x[q]$ and $[q]=X[t]$. Both `aA` and `aAb` share the literal prefix labels.
On `aA` the empty read gives $[t]=e$. Then $a^{-1}e=a^{-1}$ and $aa^{-1}=e$ suffice for a formed empty answer.
On `aAb` and `bBa` take $(x,y)=(a,b),(b,a)$ respectively. Read $y$ at $t$, follow to $r$ and read empty. Then $[t]=y[r]=ye=y$ and $x(Xy)=(xX)y=ey$.
Both traces can now use the same left-identity derivation. Put $Y=y^{-1},z=Y^{-1}$. Both $y,Y$ occur in $R$, so matching $e$ against $Yz=e$ needs just one new proper application $z$.
$$
y=ye=y(Yz)=(yY)z=ez,\qquad ey=e(ez)=(ee)z=ez=y.
$$
Transport $Yz=e$ backwards in $ye$ by symmetry and congruence, reverse associativity and compose. The chart uses $ye$ to prepend $y$ to empty. Form both, read back, follow, check adjacency and cite both definitions.
On `aAaAb` a learned `aA` prefix at $p_0$ can expose $p_2$. Offer its new focus before reading $p_2$ raw. A second call there can expose $p_4$, leaving `b` for the remaining demands.
The two calls need distinct read receipts. The inner and outer products can share the cancellation proof at $y=b$.

**Place value.** Use R0's left sums for positive numerals and constant zero. For $n=2,3$ read $F_n\to D_9\to\epsilon$ and $F_1\to\epsilon$, following each arrow.
The first three definition receipts are $[p]=[q](n)$, $[q](n)=[r](10n+9)$ and $[r](10n+9)=10n+9$. The second field gives $1$ by two definitions.
Associativity on the input sum creates $10n+(9+1)$. The term $9+1$ is literally the $10$ in $R$. The bare-side identity match supplies $10\cdot1=10$.
The join for reversed distribution now sees $10n+10\cdot1$ and supplies $10(n+1)$. Right identity exposes $10(n+1)+0$. Both $n+1$ terms already occur in $R$.
The diagonal chart row for $\epsilon$ extends by $D_0$ at $n+1$ and by the matching first constructor. Form $\epsilon,D_0,F_3$ or $\epsilon,D_0,F_4$, then follow both edges during readback. The first label passes $W$.
For `199 + 1` the input path is $F_1\to D_9\to D_9\to\epsilon$. Put $P=10\cdot1+9$. Factoring $10P+10\cdot1$ may need the one new proper application $P+1$.
That application admits the same joins at $n=1$, giving $P+1=10\cdot2+0$. The chart can now build $\epsilon,D_0,D_0,F_2$ and certify `200`.
A cut abstracting $n$ can match $(10n+9)+1$ at $n=P$ through the input definitions. At empty focus, writability of $0$ alone gives no such match. Record whether Sleep selects the cut and dispatch uses it.

**Geometry.** From $D(A,B)$ derive $0<a$ for $a=d(A,B)$. The missing increment argument can bind the compound premise argument $a$, giving $a<a+a$.
Distance symmetry merges $a$ with $b=d(B,A)$. Substitute at the rightmost summand and separately at the left argument to supply $a<a+b$ and $b<a+a$.
Crossing at $(A,B,B,A)$ uses the former twice and the latter once. One depth-one firing on the resulting circles yields $O(C,c(A,B)),O(C,c(B,A))$ with the same fresh $C$.
Radius gives $d(A,C)=a,d(B,C)=b$. Reverse $a=b$ and compose. Emit $C$, read its variable token and transport through the defining equation.
On transfer, distance symmetry also gives $d(C,B)=a$. Transport $0<a$ to both $d(A,C)$ and $d(C,B)$ and apply converse separation twice.
The ray join $(A,C,B)$ binds one depth-two $E$ with $\mathrm{Bet}(A,C,E)$ and $O(E,c(C,B))$. Radius gives $d(C,E)=d(C,B)$. The chart uses both names, with both variable definitions checked.
For instance, a sole learned I.1 proof importing $D(A,B)$ with two name ports and no external probes would cost $24+2+1+1=28$ ticks at that focus. Its fresh tuple and facts enter the ordinary transfer joins.

**Report.** Per prompt save the ordered debit log, stop reason, reads, follows, formations, emissions, law instances, transports, witness depths, focus attempts, competitor counts, chosen bindings, expanded vertices and checked slice.
For Sleep record variant, cut and plan counts, winning scores and library, time and peak memory. Trace which call outputs actually feed each held-out proof.
At any common cap count a gain only for checked learned-arm success and primitive failure there. Credit skill reuse only with a call vertex in the checked slice. Report losses and ties too. A lower replay score alone establishes no reach gain.
The empirical part of [R1b](../open/R1b-cold-start-discovery.md) stays open until these paired runs establish what the constructor discovers and at what cost.
