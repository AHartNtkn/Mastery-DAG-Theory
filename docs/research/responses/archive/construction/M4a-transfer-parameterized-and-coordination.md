# M4a-transfer. Parameterized procedures and coordination

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `613234e`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/613234e) · [E4](../../E4-procedural-transfer-loop-generalization-and-length-effects.md) · [S1 revisions §§1–5](S1-revisions-dag-structure-and-scoping.md)

**Decision.** Transfer a practiced local transition across bindings. Keep fact retrieval grounded. Charge the same positive fraction of each familiar occurrence outside coverage. Add one measure of the variety of transitions to automatic discovery. Keep reliability separate.

At the illustrative residual $1/4$, width at most two lowers the full Add maximum from $33$ to $129/4$ and Subtract from $48$ to $93/2$ given full descendants. Both width stages pass the local marginal test. Neither repays its own lesson on that background. The sharper feasibility prediction is in division, where the automatic step threshold is **95**, against **110** full-only. These are calculations on baseline observations and targets for independent verification. The S1 realism decision remains open.

## 1. The practiced unit

Use the [finite effective M5 input](results/unified-completion-theorem.md#2-unified-input-and-effort-m5) and [M4a §1](M4a-progressive-difficulty.md#1-skills-execution-and-forward-transfer). Fix the presentation, jointly observed successful entries and isolated replays before constructing scopes. E4 §§1–2 draws on Singley and Anderson's shared productions and Taatgen and Anderson's distinction between productive rules and specialized retrieval. Elio's integration contrasts and Taatgen's control operations motivate reuse of coordination. Brown and VanLehn's error patterns motivate guarding that reuse. Fuson and Briars show wider attainment under instruction. These results leave the state partition and effort coefficient open. The following is one computable partition. It prices the performed transition retrospectively, without giving a solver knowledge of future answers.

**Local observation.** Within each frame form one record for the frame body outside loops, one per loop setup (cap and traversal), and one per entered iteration, including unmeasured iterations. Put each evaluation of a While condition with the iteration it admits, or in its own exit record when false. Assign an event to its innermost record only. A nested loop contributes its own records. Child frames start afresh even in a caller's bound expression. Use these rules also for early returns. Preserve the canonical AST paths, including all enclosing arms, and the setup, test, traversal or body role. Dynamic indices only group observations.

For a record $b$ let $g(b)$ be the following ordered list, with site and declaration on every observation.

* Record Boolean T results and If, Match and While decisions, including empty arms. Record each immediate request's contract, attempted child schema and outcome. Include the **set** of (site, decision kind, Boolean outcome) observed directly in that child for the same tests and decisions, excluding grandchildren. This distinguishes the branch taken inside a helper without matching its trip count or crediting its work.
* On successful returns include, in declared product order, the tags zero, nonzero or other for each top-level field, using exact integer syntax as in [M4a-auto §2](M4a-auto-difficulty-discovery.md#2-one-automatic-dictionary). Booleans are other. A scalar or opaque format supplies no projections. For a zero in a loop body also mark whether this field at this call site has already returned a nonzero integer in this loop invocation **and** another iteration follows. This distinguishes an internal zero after significant output from leading or terminal zeros. Use false outside entered iterations. Apply the convention uniformly, including to fields with no known numerical interpretation. It can conservatively separate data zeros. No adjacency surcharge is assumed.

A direct occurrence has key
$$
 (h,\text{tool},\text{site},\text{kind},\text{declaration},g(b),\text{payload}).
$$
For measured I the declaration is its loop. For P, T and I the payload is empty. For F append the exact represented argument and result with their formats, using effective equality. This includes charged primitives in coordination expressions. Retrieval of $4+7=11$ does not establish $5+7=12$. A general algorithm for computing a sum belongs in the procedure. No new charge attaches to wiring, a decision annotation or an unmeasured trip. Requests condition the caller's keys and retain their own M1 accounting.

A private lifetime qualifies only if acquired and released within the same entered iteration, crossing no loop boundary, child call or paper transfer. Require a nonempty sequence of direct keys in that iteration's record. Key it by schema, tool, canonical storage declaration, acquisition, ordered update and release sites, and that ordered sequence of direct keys with multiplicities. Values and dynamic cell indices are bindings. A running accumulator spanning iterations stays charged. A key describes the storage role, and every live instance still counts separately.

**Practice and exclusion.** For the set $K(\pi)$ of root keys alone put
$$
 Q_z=\bigcap_{\pi\in\Pi_h(z)} K(\pi),\qquad
 R_h(C)=\bigcup_{z\in C}Q_z,\qquad
 R_h^N=\bigcup_{(h,C)\in N}R_h(C).
$$
Thus a hit is equivalent to one eligible entry witnessing that **whole key** on every successful replay. Different entries cannot assemble its conditions piecemeal. Changing an arm, outcome, recorded transition, tool or grounded fact changes the key. No such new occurrence receives practice credit. Repetition needs only one witness. The same condition applies to holdings. This is a statement about observed cases and focal practice, independent of offers or full coverage.

In [column arithmetic](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/probes/arithmetic.py), occupied carry, outgoing field 2 and the highest-column Match distinguish incoming, outgoing and final overflow, including final emission without a carry-slot write. Subtract records correction presence and deficiency. Borrow's zero test distinguishes a normal donor from a scan across zeros in the caller's borrowing iteration. AcrossZeros has its own continuation, update and exit. Later columns reuse only their own observed conditions. In [long division](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py) the quotient digit is field 1. The same construction can distinguish a sign guard in algebra, a diagram incidence test in a Euclidean proof or a boundary arm in a rewrite, within the same declared method and tool.

**Observability limit.** Two transitions identical under this projection receive identical credit. A missing cell tested explicitly gives an unpracticed outcome until witnessed. The probes' right-indexed padded digit wire supplies zero silently. They test neither positioning nor exhaustion, so they cannot support that guarantee for unequal widths. A layout experiment must expose a presence decision and represent the alignment work. Likewise a hidden strategy, arbitrary dependency on past state or a distinction inside opaque syntax needs a visible cue in the presentation. Reobserve after such changes.

## 2. One residual and two effort queries

Append `procedural_residual` $\eta\in\mathbb Q\cap(0,1]$ to EffortParams. Use $1/4$ as a reproducible strong-transfer scenario, with $1/2,3/4,1$ for sensitivity. This choice is uncalibrated. For each direct event or private lifetime $j$ of a successful frame, use
$$
 m_j(N)=
 \begin{cases}
 0 & z\in U_h(N),\\
 \eta & z\notin U_h(N),\ j\text{ has a key in }R_h^N,\\
 1 & \text{otherwise}.
 \end{cases}
$$
A miss receives zero only with the literal full label, otherwise one. No other failure earns credit. Let $c_j$ be the M1 direct price, $S_t$ the shared load and $B_t$ the live private lifetimes. With M1 overhead $O$ for paper, matches, transitions and switches use
$$
 A=O+\sum_{j\ \mathrm{direct}}c_jm_j+
 w\max_t\left(S_t+\sum_{j\in B_t}m_j\right).
$$
The load is an effort equivalent. Recompute it jointly, without rounding or discounting the whole peak. Each frame uses its own mask. Multiple witnesses never stack.

At fixed descendants this gives automatic $\le$ practiced $\le$ fresh on each replay. At $\eta=1$ only coverage helps, an upper bound on baseline M4a that agrees on fresh, covered and previously unmatched work. No single multiplier reproduces both baseline free exact edits and fully priced repeated I. Full-only dictionaries recover M1 work at every setting. For $0<\eta<1$, a newly matched direct occurrence on an uncovered replay saves $(1-\eta)c_j>0$. With all rules familiar, $k$ uncovered measured trips still contribute $k\eta i$. Extending a trace by such firings with other charges and peak nondecreasing costs strictly more. Full coverage still grants exact M1 automaticity. There is no positive universal length slope for covered frames, unmeasured empty traversals, saturated offers or changing routes. Termination comes from bounded exploration.

For $s=(h,C)\notin M$, use $N=\{(h,B)\in M:B\subsetneq C\}$ at the prompted root and $M$ elsewhere. Suppress fan. With $d_s$ the largest literally triggered M5 offer including zero, use
$$
 L_s(M)=\max_{z\in C}\min_{\pi\in\Pi_h(z)}
 \max\{A(\pi,M\cup\{s\}),\,A_s(\pi,M)-d_s(M)\}.
$$
The first term uses full root automaticity on the same replay. Offers can pay down residual effort to that floor. For open work use all of $M$ everywhere, require coverage for outer successes and literal full for outer misses, and add fan once per competing retrieved schema per attempt. Partial familiarity confers no permission to attempt an uncovered outer success.

**Reliability (C).** Leave it out of the effort test. On a fixed required route without recovery, conditional slip probabilities given success so far give $\Pr(S_k)=\prod_i(1-\varepsilon_i)$. A target $p$ requires this product to be at least $p$. Under a common hazard $(1-\varepsilon)^k\ge p$ requires $\varepsilon\le1-p^{1/k}$. This constrains final reliability without proving an earlier certificate necessary. E4 §3 gives no calibrated hazards, scoring policy or target here. A future separate test needs these inputs and a recovery model where applicable. Mastery-dependent filtering would need a fresh monotonicity proof. A+B already permits useful stages without forcing five versus seven digits.

## 3. Discovery and the Grade 4 calculation

The four M4a-auto families count trips, Boolean test outcomes, immediate returns and nonzero fields, and whole-replay peak and work. They miss joint outcomes and silent Match choices. For instance, run two measured iterations with one data-dependent Match with empty arms and no other work. Outcomes With F and T denoting false and true here, FF and FT tie in all four families but exercise one and two I regimes.

Add **one scalar per schema**, the maximum over successful isolated replays of the number of distinct root P, T and I keys on that replay. This measures variety separately from repetition. Use zero for none, append after work, and keep dyadic distinct-value ranks, coalescing, provenance, prediction quantifiers and M5 indexing. Count before replay intersection. FF and FT now separate. FF and TT still tie. Discovery proposes manageable scopes and makes no completeness claim for regime identity. In fact a fixed loop reading arbitrary Boolean vectors at $d$ Match sites can realize $2^d$ outcomes. Requiring a separate absence cut for every joint outcome can exceed the bound. With $p$ original columns and $N$ entries there are at most $1+(p+1)\lceil\log_2 N\rceil$ labels, since each scalar gives at most that many proper ranks per column. Compute signatures on explicit bounded traces, intern by structural equality and count distinct IDs. Charge inspected and materialized signature size separately. Revalidate literal offers on the resulting dictionary.

### Column arithmetic

Use all successful joint entries, full lower ranks, no offers, baseline M1 prices and $\eta=1/4$. Let $W$ be the column trip cut at two, $Z$ the zero outgoing carry or zero true deficiency cut. The [six paper inputs per operation](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py) below are in profile order, widths $(2,2,3,3,5,7)$. Each vector gives fan-free root replay work including descendants, except the rows explicitly counting hits.

| Quantity | Add | Subtract |
|---|---|---|
| Full descendants alone | $10,13,17,17,25,33$ | $12,17,24,28,36,48$ |
| Covered root | $8,11,14,14,20,26$ | $8,13,18,22,26,34$ |
| Matching uncovered columns after $W$ | covered, covered, 2, 1, 2, 1 | covered, covered, 1, 2, 1, 1 |
| After $W$ | $8,11,31/2,65/4,47/2,129/4$ | $8,13,45/2,25,69/2,93/2$ |
| After $Z$ | $8,13,17,17,97/4,33$ | $8,17,24,28,36,48$ |

To reproduce, group by measured column, ignoring the unmeasured drain. Index Add by tool, last, incoming carry, nonzero digit, nonzero outgoing carry and the two internal-zero flags. Subtract needs tool, last, corrected on entry, deficiency and whether Borrow took the zero arm. The remaining decisions follow from these. Each matching column saves $3/4$ for I in Add and $3/2$ for I plus T in Subtract. The peaks stay $(1,2,2,2,2,2)$ and $(1,1,1,1,1,1)$. For example, in $6000000-1827453$ the first borrowing case is new, the five corrected nonfinal columns are new, and the corrected final column matches $53-28$.

Across **all** entries the maxima in the table are attained on the last paper input. $W$ costs 13 for 108 of 147 Add entries and 17 for 70 of 107 Subtract entries. Its full-step savings are $3/4$ and $3/2$. Width at most four gives full prices $57/2$ and $75/2$. $Z$ costs 30 for 115 Add entries and 25 for 85 Subtract entries. Its full-step saving is **zero** in each case. With only the first two paper examples as practice, Add's wider hit counts are $1,1,2,0$. The automatic $W$ also includes nested sums such as $18+18$, witnessing the final incoming-carry, nonzero-digit, no-overflow case of $4925671+1487659$. Subtract's wider counts agree for either practice set. For Row, the same $W$ costs 13 for 128 of 141 entries and brings full from 18 to $63/4$.

These are single-stage comparisons. With $u=L_a(P), v=L_b(P), v'=L_b(P\cup\{a\})$, a local rescue requires $\max(u,v')\le t<v$. A passing insertion with other prices unchanged wins strictly on score iff $\omega_L(v-v'-u)>\omega_V+\omega_R\Delta r$. Even a strict local saving can disappear at a different predecessor ideal or buy too little. A strict decrease of $L$ requires every formerly maximizing entry to decrease, for example via a newly matched direct event on one formerly minimizing replay per such entry with no binding floor.

### A sharp S1 check

Use the frozen [S1 bounds](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py). Write $Q$ for Find a quotient digit and $B$ for Bring down digits in long division. With full descendants the following stages use minimum fresh work cuts.

| Head | Cut | Size | Stage price | Full alone | Full after stage |
|---|---:|---:|---:|---:|---:|
| $Q$ | 35 | 213/222 | 23 | 110 | 95 |
| $Q$ | 79 | 217/222 | 47 | 110 | 95 |
| $B$ | 113 | 132/136 | 46 | 97 | $379/4$ |

**Lower bound.** On paper $540/30$ the partial-quotients alternative costs at least 132 even fully automatic. Use long division costs at least 89 and calls $B$, which calls $Q$ at $(240,30)$. Without any $Q$ certification this adds at least 26 direct units to 89, regardless of peak. Thus below 95 a $Q$ label covering that context must eventually occur by (F) if the task passes. Consider the first such label in a topological order.

With full descendants this context costs 110. Its 26 direct events are the single-digit test, eight triples (true While test, I, increment) and the false exit. The two private registers span iterations. Of the eight subtractions of 30, those starting at 210 and 120 require borrowing. No other paper $Q$ entry exercises that child decision pattern. The borrowing at $21/14$ is mental. Hence at most $2+6\cdot3=20$ events can match before coverage, even with arbitrary earlier scopes. The price is at least $110-20(3/4)=95$. This argument also applies to the unrestricted dictionary.

**Attainment.** Either listed $Q$ stage supplies the ordinary paper triple (e.g. $54/30$), initial test and exit. The two borrowing triples remain fresh. For $B$, all three iterations at $540/30$ match after the 132-entry stage, giving $97-3(3/4)$. These are maxima across all entries. Use the [S1 §5 full-only witness](S1-revisions-dag-structure-and-scoping.md#5-grade-4-feasibility-certificate) repertoire of 89 full labels (all except Accumulate place-valued partial quotients) and the 213 and 132 stages. With all lower ranks available the other full heads cost at most 89. Process heads by rank, scope size and ID, taking all selected support predecessors and their ancestors. Repeatedly drop the least-ID maximal predecessor of zero marginal, retaining its ancestors. Each step preserves the head price and ideal property. The two proper levels remain below their full heads by the strict savings in the table. Thus (H),(F) hold. The full projection passes all 66 frozen bounds with $D=89714/105$. This proves the predicted automatic threshold. Full-only remains 110 by S1 §5 and full-only identity.

At 95, $B$ must also be selected because deliberate $B$ under Use long division costs $1+97$ even with automatic descendants. Its full step needs practice. With no offers, any incoming same-schema path increases scope strictly. Both $Q$ and $B$ therefore need progression here. Test necessity of specific covers separately. The two $Q$ witnesses already preclude requiring one particular cut.

**Sensitivity.** For $1/4\le\eta\le1$ the sharp threshold is $90+20\eta$. The lower argument works up to 110 since $89+26>110$. For the upper bound, each fixed replay with fixed coverage has a convex price in $\eta$ (affine terms plus a maximum of affine loads). Each entry of $Q$ and $B$ has a unique successful replay here. At $\eta=1$ their prices are at most the fresh maxima 110 and 97 respectively. Interpolate the two endpoint bounds. Stage prices stay fixed. If a stage ceases to save at full, omit it. The unchanged full heads then suffice wherever that happens. Thus the other three settings predict 100, 105 and 110. These thresholds depend on the effort model and have no human calibration.

## 4. Preservation and exact construction

**Claim.** On the revised [Unified Completion Theorem input](S1-revisions-dag-structure-and-scoping.md#3-revised-unified-completion-theorem-and-exact-constructor) with the above observation and rational residual, the constructor returns the unique least full key among admissible labeled Hasse DAGs or certifies infeasibility.

1. **Prices.** Enlarging mastery enlarges both eligible masks and key unions. Every $m_j$ weakly falls, hence so do each instantaneous load, peak and work. Strict rank descent makes the automatic floor change only the focal frame when adding $s$. It lies between root match cost and ordinary prompted work. Triggered credit weakly rises. The capped maximum, fixed replay minimum and entry maximum preserve antitonicity even with cyclic offers. Open legality, view and fibre checks and schema fan are unchanged. Fan can still increase open prices.
2. **Readiness.** The least enabling ideal $P_s$ attains the worst frontier price. Topological addition reaches each ideal and finishes every maximal history in $n$ steps. Fixed observations and literal masks recover prices and frontiers. Principal ideals recover the order and its unique minimal Hasse presentation. Require terminal bounds, step bounds and
   $$
   u\lessdot s\Rightarrow L_s(P_s\setminus\{u\})>L_s(P_s)\quad\text{(H)},\qquad
   (h,C)\in V,\ C\subsetneq X_h\Rightarrow(h,C)<(h,X_h)\in V\quad\text{(F)}.
   $$
   Both marginal backgrounds are ideals. A proper subideal preserving price would omit some maximal predecessor, contradicting (H) by antitonicity. Under (F) full labels alone preserve terminal coverage, keys, misses, fan and all task minima. Keep intermediate masks and offer backgrounds literal.
3. **KST.** Native endpoints on attainable $V$ are accessible by truncation and union-closed by appending missing steps of another history. Exact order representation requires intersection closure, equivalently one minimal native enabling clause per skill. Indeed intersections then give least enabling sets. Conversely unique clauses give mandatory predecessors, acyclic by attainability, and their ideals are exactly the native sets by topological addition. For the unique order to qualify here also check terminal bounds and (F). Each cover automatically passes (H) since omitting its tail from the least ideal would otherwise enable the head outside the order. General admissible designs can restrict histories.
4. **Optimality.** Minimize (1) with $r=\sum_s|P_s|$, $L=\sum_sL_s(P_s)$, $D=\sum_q\alpha_qD_q$, $e$ covers and $n$ vertices,
   $$
   J=\omega_V n+\omega_R r+\omega_L L+\omega_D D,\qquad
   K=(J,n,r,L,D,e,\operatorname{ids}(V),\operatorname{ids}(E)).
   $$
   With positive task weights and nonnegative nontrivial objective weights, domination in $(n,r,L,(D_q)_q,e)$ or with $e$ omitted improves the score or a numeric tie coordinate. Positive prices suffice for primary efficiency on priced coordinates. Under M5 priced-table separation with disjoint dictionaries and local culmination, foreign bits cannot witness (H). Orders factor, scores add and equal-length sorted tie lists merge in global order. Otherwise reobserve jointly.
5. **Exhaustion.** A head depends only on proper focal scopes, replay descendants and offer backgrounds. Signatures are fixed observations. No new mastery bits enter. Empty-offer help increases (rank, size). Keep projected repertoire propagation, culmination implications, antitone learning lower bounds, compatible task minima and affordable-permutation DP bounds, including cyclic deadlocks. A linear extension can only lower learning prices. It need not meet (H),(F). Enumerate cover subsets of the support on each surviving repertoire. Check acyclicity, equality to Hasse covers, both structural tests and all budgets. Every qualifying cover lies in support by its strict toggle. Finite exhaustion and the sorted ID ties prove the claim, including replayable failure certificates. Full-only hardness and the revised finite search bound persist. No downset pruning or monotone terminal test follows.

**CP-SAT.** In [the trace compiler](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/_mip_traces.py) use $c$ for the eligible covering OR and $b$ for the eligible OR of coverage **or** practice for this key. For absent keys or misses put $b=c$. Then
$$
 m=1-(1-\eta)b-\eta c.
$$
The only pairs $(c,b)$ are $(0,0),(0,1),(1,1)$, exactly the three prices. Compile direct terms and each live holding this way. Take the maximum of **priced** instantaneous loads including $wS_t$, preserving multiplicities and constant offsets. Cache only equivalent affine expressions. Use exact rational scaling across all base prices, offer amounts and products $\eta a,(1-\eta)a$ for $a\in\{f,p,r,i,w\}$. The residual alone in a denominator scan is insufficient. Check integrality before conversion, gcd reduction, domains, sums, illegal-route sentinels and objective range. Reject overflow.

In [solver_mip.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/solver_mip.py) retain directed ancestor bits, proper-root filtering, full descendant masks, same-replay automatic floor, literal offer ANDs and exact extrema even at zero weights. Use full selection bits for terminal pricing under (F). S1 equation (2) or separated path cuts still recover closure by last-edge decomposition. A failed (H) excludes that cover at precisely the realized projected mask, since the same mask reproduces both prices. Finite separation, successive proof and fixing of numeric coordinates and ordered inclusion ties give the same key as exhaustion. Validate every incumbent independently. A bounded run need not prove any coordinate.

## 5. Verification contract for `gpt-6.2-sol`

Use Python 3.10, OR-Tools 9.8.3296, exact fractions and hash seeds 0, 1 and 42 for the regression scripts. Check fresh traces and independent order enumeration against both table and trace pricing on small inputs. Compare full keys, infeasibility certificates, tampering rejection and all masks, including zero weights, peak ties, overlapping scopes, misses, conjunctions, cycles and saturated offers.

* In [effort.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/effort.py) validate the new field separately (reject floats, Booleans, zero and out-of-range values). In [trace.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/trace.py) retain decision, iteration, header and holding-update metadata without changing events, instants, legality or prices. Do not use inherited coordination flags as local sites. In [progressive.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/progressive.py) share observation logic between keys and discovery, include only successful isolated replays, and propagate rational peaks through unified pricing. Update column dispatch, provenance and out-of-profile replay. Implement §4 in both solver paths. Test $\eta=1/4$, $p=1/2$, $w=3/2$ for exact eighths.
* Run `scripts/verify_{m1,m2,m3,m4a,m4a_auto,m4b,m4c,m5,s1_revisions,solver_mip}.py` individually. Preserve whole-only identities and M1–M3, M4b and M4c controls. Recompute every scoped oracle and scaling expression from occurrences. At $\eta=1/4$ expect the following, with metrics $(n,e,r,L,D,J)$.

| Probe | Exact checks |
|---|---|
| Affine manual and auto | Long work $4+27\eta=43/4$, peak $5/4$, even from seed 0 alone. Two edits, one I and one holding key. At $t=10,11,12,31$ expect $0,1,1,2$ of 6. Balanced chain $(2,1,1,83/4,4,111/4)$. Compression 210 when forced, 100 at 31. |
| Mental Add with AddDigit | Base $(9,12,15)$, width $(7,10,51/4)$, zero carries $(7,12,12)$. Width-to-full now saves $9/4$. Open $(7,10,12)$. |
| Word Encode | Of 24 long occurrences, 15 match. Three letter changes each expose a new occupied-start transition costing three units. Work $13+15\eta=67/4$, peak 1. Unit offer gives $63/4$. |
| Word Decode | With two-run practice, three-run work is $55/4$ without Emit and $39/4$ with it. All seven I match. Check a positive Decode marginal and use §3's $Z$ for a zero-marginal rejection. |
| Word designs at $t=15,17,28$ | Full-only $0,0,2$ of 32, manual $0,1,4$ of 318, auto $0,2,10$ of 5552. Balanced at 17 selects short → full Encode and Emit → full Decode, $(4,2,2,175/4,9,235/4)$. At 28 all choose full Encode and Emit → full Decode, $(3,1,1,45,9,58)$. |
| M5 integrated | Prepared four-trip work $4+15\eta=31/4$. At 9 rescue still $2/318$, whole-only and empty offers infeasible. C chain $L=95/4,J=330$, A with visual $L=107/4,J=655/4$. Reciprocal at 8 retains deadlock, at 10 retains $7/318$, A direct $J=643/4$, augmentation $651/4$. |
| Auto and solver scale | Empty versus three-trip variable replay gives 0 versus 2 keys and empty intersection. Eight pure measured trips with dyadic cuts at $t=9$ choose one trip → full, $(2,1,1,5,1,9)$. For 16 curriculum units recheck the one-unit optimum and union $(112,64,80,1648,1486/3,3822)$. |

**Targeted probes.** Assert §3 per-entry hits, peaks and maxima from independently decoded columns. Contrast a new grounding of a fact with the same edit on different data. Test opposite arms at identical bindings, true versus false exit, no carry versus carry, final overflow, an explicit exhausted-cell branch, ordinary borrowing versus $403-57$, and internal versus leading quotient zero. Inspect the unmatched occurrence itself before offers. Include replay alternatives where only one visits a key, duplicated and permuted replays, a child in a loop header, and a lifetime spanning a call or iteration. For a pure measured loop of lengths 1, 2 and 7 with unit match and I, practice 1. Uncovered lengths 2 and 7 cost $3/2$ and $11/4$, covered both cost 1. Check FF/FT/TT discovery, provenance and the size bound.

**S1 rerun.** In [verify_s1.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py) freeze the 90 schemas, 66 requests, 236 inputs, seven units and TARGET_BOUNDS SHA-256 `2fa3a852a41ee7fd8086a6fcbbdd1268098217520d644519c0720389b003e484`. Recompute dictionary size, IDs, supports and price lattice. Identify witnesses by schema and extension. Check both §3 witnesses at $\eta=1/4$, their full projection, every cover and the lower bound independently. Recompute rank sweeps at $379/4,95,219/2,110$ as relaxations. At 95 seed with the 213 and 132 stages. At higher budgets use the same witness when it passes, using the full-only witness at 110 and above. Validate each seed.

* Run all nine baseline regimes at $\eta=1/4$. Balanced $(1,1,1,1)$ uses both dictionaries at 82, 105 and 120 plus full-only 110. Automatic 120 also uses fluency $(1,1,1,10)$ and compression $(100,10,1,1)$. Add balanced automatic $379/4$, both dictionaries at 95 and automatic 110. Expect feasibility exactly from 95 automatic and 110 full-only among these tests. Reprice §3 at the three sensitivity settings and repeat automatic balanced 95, 105 and 120 there, deriving feasibility afresh.
* Use sorted construction, one worker, solver seed 0, cumulative **0.8** deterministic units including re-solves. Repeat every feasible primary-scenario automatic regime independently at **8.0** units with identical inputs and starting seed. Report exact validated incumbent and source, lower bound, $(J-\mathrm{LB})/\max(1,|J|)$, primary and full-key proof flags, size, cuts, deterministic time and wall-time components side by side. Report actual gap changes. Unknown remains unresolved.
* At 95, 105, 110 and 120 list every selected progression for Add, Subtract, Row, quotient digit, bring-down and both division alternatives. Report scopes, prices, paths, actual (H) marginals and budget necessity separately from the fixed-background comparisons. For absent stages report whether a feasible insertion exists at that design and its net score change, rechecking all covers. Retain S1's graph, cross-unit and seven-unit realism audit. Fail on incorrect prices, unsupported covers, missing culmination or contradictory certificates. No stage quota or topic count decides the gate.
