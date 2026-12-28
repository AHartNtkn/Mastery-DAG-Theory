**Tentative solution (unapproved working baseline; Revision 1 audited by orchestrator) · Baseline 97a954d**

# R2b. Mastery-dependent search

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

The [R2b question](../briefs/R2b-mastery-dependent-search.md)
turns on the [charter's distinction](../../../charter.md) between automatic execution and choice.
Mastery can enable a construction before its primitive premises are available. It can also raise the cost of a
previously available construction or displace it in search. Both failures occur on Euclid I.1.

## 1. Two tasks on one search state

Fix the [R1b §1](R1b-cold-start-discovery.md) class of admissible [R0](R0-non-cheating-theory-input.md) triples
with structural formats, no required tests and conjunctive atomic goals without extra quantified variables.
Fix an admitted instance of $q\in Q$ and a finite [R1a](R1a-derived-skills-and-coupled-library-learning.md) library $L$
with checked factorizations, expansion orders and stable keys. Index Wake by exactly $M\subseteq L$.
A mastered graph replays its full expansion. A nested reference grants no separate dispatch unless its graph belongs to $M$.
All examples use prerequisite-closed sets. No training or change of $M$ occurs during a search.
The triple $(T,R,Q)$ supplies no strategy. The generator and prices below are common across domains.

* **Open.** From the prompt sources solve $q$ by R1b §§2–5. Require represented answer roots and literal goal receipts,
  checked by fresh replay of the backward slice with the structural evidence.
* **Prompted.** Practice a subgoal of $q$. Project onto a nonempty proper subset of goal conjuncts and just the outputs
  they mention, keeping the same sources and formats. Offer all such projections as separate practice contexts.
  Fix one before varying mastery. This specifies a checkpoint without giving a move, proof, intermediate object or credit for it.
  A one-conjunct goal has no such proper checkpoint in this model.
  Initialize as for the full request, including its output-independent terms and goal input roots.
  Use the projection for the active chart, hits and Finish. Require the same checks as in open search for that projection.
  Record the checked roots. Resume at the chart test for $q$ with the entire state, entry flag and running bill intact.
  Require final success on $q$ with the identical roots in the projected positions. A different choice fails this practice run.
  Report the checkpoint and full completion separately. Solving a projection need not give an extendible choice.

Carry the literal primitive log, occurrence store, names, joint witness depths, receipt multimap, equality forest and indices,
demands, chart, pending foci, fired rows, executed bindings and phase as in Wake. Never merge distinct resources on semantic equality.
As in [R2a §§1–2](R2a-peer-reversible-moves.md), graph keys are fixed across budgets and paths retain the whole prefix.
Here $K\in\mathbb N$ caps cumulative effort in ticks on a branch. R2a caps outer steps of an exhaustive peer tree.

## 2. Proposals and choice

Use a single variation of R1b. Keep its demand order, chart and primitive batches, focus events and scans.
At each Select with eligible candidates, fork once per eligible dispatch, **even across unequal ranks**. With none, return a miss.
Keep the earliest eligible receipt injection per binding, the tier and any required shared hit.
The returned candidate participates in the usual scan, including stopping at a returned hit and caching the first fallback.
All other ties use R1b order. A **committed policy** is a fixed total computable rule resolving these forks online
from available observations, deterministically and independently of remaining budget. Choosing the R1b rank minimum recovers Wake.
The comparison concerns choice among retrieved bindings. There is no completeness claim for proof search.

Generate subgoals and moves by R1b §§3–4 at the current prefix.

1. Reading a field or constructing an answer creates demands for actual occurrences and their defining equations.
   The spelling chart joins constructor meanings against existing classes and checks structural neighborhoods.
   A candidate recipe still needs construction, readback and proof. For a witness proposal open one permitted output,
   join the others to chart roots and test independent atoms. Matching a relevant conclusion gives a hit, never a fact.
2. Generate primitive rows by premise and equation joins using Wake's finite class pools, gap tests and depth-two binder bound.
   Generate foci from published supports, unions with goal roots, prompt ancestor chains and empty-focus events, indexed by $M$.
   At entry a witness-producing call can propose a joint construction before even the first primitive batch.
   Subsequently propagate priority zero between witness events. A primitive hit restricts replacement to its focus and a shared hit.
3. At a visited focus $F$ let $B_M(F)$ include **all** mastered graphs of its resource type multiset, across tiers.
   At the exact entry prefix try typed bijections, injective literal receipt matches and private guard probes.
   Enforce identity partitions, shared terms and exact supports. Decide unbound writability by finite sort/support closure.
   Count each passing graph once in $a_i$, before dispatch filtering. Then bind residual slots by Wake's connected application joins,
   enforcing exact supports. Apply its repeat, novelty, depth and joint coverage tests. Only a winning call publishes its expansion.
   Thus mastery can add an entire candidate with internally proved premises, even when no primitive row offers its effect.

Use R1b §4 ticks. Each frozen primitive proposal or raw existential attempt costs one, even stale or depth-skipped.
Each inserted or strictly improved chart row costs one per winning row per round per build. Each outside raw action costs 16,
including access, transports, rebuild proofs and Finish. Retrieval $i$ costs R1a §3's $r_i$ converted to ticks,
$16r_i=24+\sum_{s\in B_M(F)}(p_s+g_s)+a_i$. Pay the base and sum before guarding and $a_i$ before filtering.
Here $p_s$ counts resource and term parameters and $g_s$ counts import classes and external probe vertices.
Pay misses and retries too. Replay every internal action without a second execution debit.
Track matching, hits, selection and failed trials. Generating foci, scanning indices, enumerating bindings, comparing ranks,
slicing and independent replay have no further charge in this ledger. A tick is an effort parameter, with no runtime bound.
Debit before each event. On insufficient credit stop without publishing pending work. Forks inherit all prior spending.

**Soundness and finite exploration.** R0 §2 and R1a §1 extend every realization through each checked action and call,
for every legal joint witness choice. Lookup never supplies a missing citation. R1b Finish proves the actual pointer goals.
The checkpoint adds only checked evidence and carries that same evidence forward. No phase gets an answer oracle.
At any finite prefix all indices, support pairs and receipt injections are finite. Remaining dispatch rows use existing applications.
Rebuild merges finitely many classes at existing keys, read recursion descends finite spellings, and chart improvements terminate
by finite row types and finitely many recipes at or below a given size. Each continuing Wake iteration requires a positive debit,
apart from the single phase switch. Thus the tree through $K$ is finite and effectively enumerable, also for a computable policy.
Larger caps preserve paid prefixes by induction since no choice consults fuel. Failure says nothing about semantic impossibility.

## 3. What mastery preserves

Fix the instance, mode and checkpoint, prices, generator and observation convention.
A **route** records the ordered proposals taken up (including focus attempts), choices, primitive actions and checks
with bindings, positions and citations, up to consistent fresh renaming. Keep the retrieval details and debits alongside it.
An extra losing competitor can change that record while leaving the route intact. Private trials never supply working facts.
An observation $o$ is a fixed decidable test on a prefix, e.g. proposal of a move, publication of a receipt,
a specified route, a checked checkpoint or checked completion. A test on the full competitor list is finer than a route test.
Let $\mathcal P_M$ contain all finite search prefixes before budget truncation. Write $w_M(p)$ for their cumulative debit.
For each mode separately, with $\min\varnothing=\infty$, define

$$
C_M(o)=\min_{p\in\mathcal P_M,\ p\models o} w_M(p),\qquad
\mathrm{Reach}_K(M)=\{o:C_M(o)\le K\}.
$$

Best effort minimizes over branches without charging for exploring siblings. At cap $K$ report the minimum if it fits,
otherwise $\infty$. For policy $\pi$ restrict the same formulas to its own prefixes $\mathcal P_M^\pi$,
giving $C_M^\pi$ and $\mathrm{Reach}_K^\pi$. Keep its actual spend and stop reason even on failure.

**Antitonicity theorem.** For $M_1\subseteq M_2$ suppose every old route prefix remains available with its
compared observations and weakly lower cumulative debit, including competition. Then
$C_{M_2}(o)\le C_{M_1}(o)$ for every such $o$ and $\mathrm{Reach}_K(M_1)\subseteq\mathrm{Reach}_K(M_2)$ for every $K$.
Indeed any finite old minimum is attained by well-ordering of ticks. Its retained prefix witnesses the bound and hence
membership at every cap that covered it. For a single goal only one old minimizer needs this protection.
For intermediate deadlines compare costs at the witnessing prefixes, even if total completion costs fall.

Inclusion at every cap is equivalent to the cost inequalities, since one can take each finite old minimum
as cap. A different route can therefore suffice. Both statements hold for a fixed policy if applied to **its own** prefixes.
For example, start from corresponding initial states. If every committed step still wins and leads to a corresponding
state with the same observations at no greater step cost, induction transports the run and sums the cost bounds.
Merely retaining the choice in the tree does not suffice.

**Recovery.** At fixed context $M$ determines the entire fresh tree and, for a policy with no other persistent state, the committed run.
Induct from fresh sources through the deterministic scans and all available forks. This gives an effective decoder at each cap.
In general recovery from $M$ alone holds exactly when all histories with that set agree on the requested observations.
Necessity follows from a common decoder, sufficiency by taking the common value. Effective recovery also needs computable access.
For continued use require agreement under every allowed continuation, including which updates are available.
For example, rank eligible calls by most recent rehearsal before Wake's tie rules. At the common two-skill state below,
rehearsing $S$ last or $T$ last changes the first call on I.1 and even success at 213 ticks (§5).
Retaining the recency order suffices for that policy. To resume mid-search one also needs the current prefix or equivalent state.

## 4. Checked Euclid witness

Fix [R0's dependent transfer](R0-non-cheating-theory-input.md#contextual-geometry).
Given $D(A,B)$, return point leaves $C,E$ with

$$
d(A,C)=a,\quad d(B,C)=a,\quad \mathrm{Bet}(A,C,E),\quad d(C,E)=d(C,B),
\qquad a=d(A,B),\quad b=d(B,A).
$$

On [R1a §4's worked corpus](R1a-derived-skills-and-coupled-library-learning.md#euclid-i1-and-dependent-transfer)
(one I.1 and two transfers), Sleep selects I.1 $S$ (12 actions) and transfer $T$ (23 including $S$).
Both have two point ports, one import, no slots or probes, hence $(p,g)=(2,1)$.
Compare $M_0=\varnothing$, $M_1=\{S\}$ and, separately, $M_2=\{S,T\}$.

**Prompted.** Practice the $C$ projection first, requiring the first two equations.
After checking its represented answer, resume at the chart with the full request, keeping all state and spend.
Require the same $C$ root at final acceptance. No apex, incidence, crossing or method is supplied.
The two requests have identical sources and output-independent starting terms.

At $M_0$ the initial chart costs two ticks. Distance symmetry fires at tick 19.
Separation and increment give $0<a$ and $a<a+a$.
Use $a=b$ to derive $a<a+b$ and $b<a+a$, citing the former twice for crossing.
The first joint intersection fires at tick 272. Radius gives $d(A,C)=a,d(B,C)=b$.
Emit $C$, read it, prove its pointer definition and transport the goals, finishing this checkpoint at 504.

At $M_1$ the given queues $\{A,B\}$. Only the assignment importing $D(A,B)$ passes.
Pay $24+2+1$ then one success tick after the same initial chart. Both projected equations are hits.
**At tick 30**, before any primitive proposal, $S$ publishes all twelve vertices.
Separation, increment and symmetry precede two substitutions, crossing and the joint binder at vertex 6.
That binder gives one $C$ with $O(C,c(A,B))$ and $O(C,c(B,A))$.
Two radius instances, symmetry, transitivity and emission complete the call.
One rebuild congruence, three chart rows and ten finishing actions bring the checkpoint to 209.
At cap 30 the empty arm has only symmetry. Even without truncation it has no such entry move.
The primitive intersection needs a crossing receipt absent at entry. The call constructs that premise internally.

After the checkpoint, symmetry and transport of $0<a$ give positive $d(A,C),d(C,A)$.
Converse separation twice supplies the premises of the primitive ray $(A,C,A)$.
At $M_1$ retrieval on $\{A,C\}$ costs another 28. Both orientations pass, counted once.
Neither supplies the required betweenness hit. The ray publishes $\mathrm{Bet}(A,C,E),O(E,c(C,A))$.
At cap **2855** $M_1$ has reached this raw move (vertex 183, premises 27 and 79).
At $M_0$ it first fires at 2992 (vertex 182, premises 34 and 78).
Radius and the chain $d(C,E)=d(C,A)=d(A,C)=a=b=d(B,C)=d(C,B)$ finish the mathematics.
Use both leaf definitions, substitute in betweenness and transport the equations.

**Open.** Start directly on all four goals. Neither arm checks the apex separately.
The empty and $S$ arms reach the same respective intersection ticks, then fire $(A,C,A)$ at 2797 and 2692.
With $C$ open and either chart name assigned to $E$, each entry call hits both apex equations.
All four atoms mention $C$, so there is no independent conjunct to block those hits.
The projected question has the two hits with no other output assigned. Neither scan needs a fallback.
With both skills, $T$ wins in both modes (§5). Inside $T$, derive $d(C,B)=a$ by symmetry and transitivity,
transport positivity to $d(A,C),d(C,B)$, use converse separation twice, then the ray $(A,C,B)$, radius and emission.

| Mode | Mastery | Raw actions | Proposals | Chart | Retrieval ticks | Total ticks | Final slice |
|---|---|---:|---:|---:|---:|---:|---:|
| Prompted | $M_0$ | 205 | 42 | 31 | 0 | 3353 | 53 |
| Prompted | $M_1$ | 194 | 34 | 22 | 56 | 3216 | 52 |
| Prompted | $M_2$ | 25 | 0 | 10 | 32 | 442 | 46 |
| Open | $M_0$ | 205 | 42 | 28 | 0 | 3350 | 53 |
| Open | $M_1$ | 194 | 34 | 19 | 56 | 3213 | 52 |
| Open | $M_2$ | 25 | 0 | 6 | 32 | 438 | 46 |

These are committed Wake costs. The final slices retain 11/12 of $S$ or 23/23 of $T$.
The checkpoint and the full answer have separate certificates on one log.

## 5. Two ways to lose the same checked answer

Take **open I.1** in $Q$ on $A,B,D(A,B)$, asking only for the equilateral apex.
Compare $M_1=\{S\}$ with $M_2=\{S,T\}$. First allow the choice at retrieval in §2.

**Exhausting the alternatives.** The initial point chart has just $A,B$ and no solution.
There is no tier-zero call, crossing receipt or composable pair of apartness facts for a ray.
Before the first primitive batch the sole pending tier-one focus is $\{A,B\}$.
Only the orientation citing $D(A,B)$ passes. Each available graph is uncovered and hits both apex equations.
Either dispatch makes the next chart solve. Thus the table exhausts the routes.
Under $M_2$ the $S$ route retains its binding, published primitive history and finish.
The extra private trial changes the retrieval ledger.

| Mastery | Called | Through dispatch | Rebuild | Next chart | Finish | First success |
|---|---|---:|---:|---:|---:|---:|
| $\{S\}$ | $S$ | $2+28$ | 16 | 3 | 160 | 209 |
| $\{S,T\}$ | $S$ | $2+32$ | 16 | 3 | 160 | 213 |
| $\{S,T\}$ | $T$ | $2+32$ | 16 | 4 | 160 | 214 |

Rebuild proves $a+a=a+b$ by congruence. The chart sees $A,B,C$ and additionally $E$ after $T$.
Finish reuses the emitted leaf $p$ for $C$. It reads, defines $[p]=C$, reverses,
and uses two congruences, then symmetry, transitivity, symmetry and two transitivity steps.
The final join uses $d(B,[p])=b$ and $b=a$.
Fresh replay checks 21 vertices in each slice, including I.1 vertices 0–9 and 11 (zero-based).
At caps 208, 212 and 213 respectively the runs exhaust at 193, 197 and 198 before the last action.

**Minton competition.** Every old route survives. The extra successful graph adds $2+1+1$ ticks
for parameters, import and success at the same retrieval. The minimum rises from 209 to 213.
At **$K=209$** even free choice of winner loses the answer.

**Commitment.** Now use Wake's actual rank. At entry $a$ is present and $b$ is absent.
The four matching equation sides in $S$ occur in $a=b,\ d(A,C)=a,\ b=a,\ d(B,C)=a$.
$T$ adds $d(C,B)=a,\ a=d(A,C),\ a=d(C,B)$, scoring seven against four.
It wins before the size tie-break. Its extra witness costs one chart row even though only $C$ is returned.
At **$K=213$** the old route fits exactly with the full competition charge.
Wake succeeds under $M_1$, but under $M_2$ it commits to $T$ and exhausts.
Choosing $S$ at that same paid decision restores success. This isolates selection at a cap where
the price increase alone cannot explain failure.

**Verification at `97a954d`.** In memory, use `sleep(geometry_corpus()[0])` from the
[verification scripts](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_r1b.py), checking the plan, name goals and nested wiring.
Run `wake` on the geometry requests with the first 0, 1 or 2 learned graphs.
For practice, after the projected certificate passes `verify`, save its roots, change the active request to transfer
and resume the loop as in §1. For §5 enumerate the two eligible hits by also taking the lower score at the sole fork.
Check ledgers and fresh call replay with `audit_wake`, and each certificate with the [independent kernel replay](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/replay.py).
Each run exhausted one tick below its first success. The prompted intersection and ray boundaries were checked separately.
Ordered traces of all nine committed runs agreed at hash seeds 42 and 17.

## 6. Scope beyond geometry

For [E5 §3](../../E5-euclid-zx-and-adversarial-domains.md#3-adversarial-audit-of-m5), both extensions are conditional on an admissible presentation.
Mixed integration can target a represented antiderivative with a derivative certificate on a stated domain. In binder-free syntax
one can match a substitution expression against current terms or replay a learned derivation with its domain premises.
A repeated integral can appear in a proved equation for subsequent algebra. It supplies no recursive call or free simplifier.
For Olympiad inequalities use explicit hypotheses, candidate expressions and checked intermediate inequalities.
A proposed strengthening still needs proof before citation. Both domains require finite internal joins or charged local construction.
For example, with binary multiplication, $x,xx,(xx)x,\ldots$ already give infinitely many syntactically distinct candidates.
Offering them all in one unit-cost substitution or lemma step breaks finite exploration even at cap one.
Neither unrestricted invention nor completeness for either domain follows.
