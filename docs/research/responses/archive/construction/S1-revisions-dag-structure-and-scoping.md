# S1 revisions to DAG structure and progressive certification

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `5c04b00`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/5c04b00) · [M5 §§2–3](results/unified-completion-theorem.md) · [M4a §1](results/progressive-and-cross-representation-extensions.md) · [M4a-auto](M4a-auto-difficulty-discovery.md)

**Decision.** Charge each compulsory ordered pair once. Require every cover to lower the actual head's prompted price. Require each selected proper scope to precede its literal full certification. Keep the M5 prices and automatic dictionary fixed.

**Consequence for S1.** The requested rescue at $t=82$ is impossible under full culmination. With the same observations and target bounds the sharp step thresholds are **105 automatic and 110 full-only**. At 105 a 217-entry stage prepares the 222-entry quotient-digit skill. Section 5 gives reproducible witnesses and lower bounds. These are feasibility results. The optimized S1 comparison remains to be run.

## 1. Which restrictions on learning are worth buying?

Use the finite effective M5 input, including the common call rank, fixed legal replays, rational prices, valid scoped offers, positive task weights and hard budgets. Write $P_s$ for strict predecessors, $E$ for covers, $n=|V|$, $e=|E|$, $r=\sum_s|P_s|$, $L=\sum_s L_s(P_s)$ and $D=\sum_q\alpha_q D_q(V)$. The task test $T(V)$ and step tests $L_s(P_s)\le t$ define **budget feasibility**. Keep that predicate available for the M2 analysis of arbitrary orders.

### The obstruction

A weak Hasse component on $k$ vertices needs at least $k-1$ covers. Any linear extension made compulsory attains that count. Each predecessor set grows weakly, so antitonicity preserves feasibility and weakly improves learning, including with reciprocal offers. Terminal costs depend only on $V$. Thus under a positive cover price **every** component with more than $k-1$ covers loses strictly. Some branching trees tie chains. The lemma guarantees a chain representative per component, without forcing a unique chain or a single connected component. The chain reconstruction in [solver_mip.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/solver_mip.py) makes this pathology particularly visible.

For $D_0\to A,B$ and $A,B\to C$, the diamond has $(e,r)=(4,5)$ and six ideals. The extension $D_0,A,B,C$ has $(3,6)$ and five ideals. It excludes the preparation $\{D_0,B\}$. If the middle pair give no mutual help, the four prices agree between designs and the extension wins by exactly $\omega_E$ at any positive edge weight. A later tie cannot repair a strict loss. Hasse minimality concerns presentations **of one order**.

### Revised criterion

For a cover $u\lessdot s$ require
$$
\Delta_{us}=L_s(P_s\setminus\{u\})-L_s(P_s)>0. \tag{H}
$$
This holds the other preparation fixed. A cover tail is maximal in $P_s$, so both backgrounds are ideals. This tests the worst prompted price after replay minimization, including peaks and offer floors. A possible call, a shared cue, or a saving at some other background does not suffice. Help means a strict saving under the supplied model. Budget necessity is the stronger test $L_s(P_s\setminus\{u\})>t$.

Among budget-feasible orders satisfying (H) and §2's culmination rule, minimize
$$
J=\omega_V n+\omega_R r+\omega_L L+\omega_D D,\qquad
K=(J,n,r,L,D,e,\operatorname{ids}(V),\operatorname{ids}(E)). \tag{1}
$$
Use nonnegative rational weights, at least one positive, in the displayed order. Use M5 indices and increasing lists of indices and directed pairs. Cover count resolves a tie after the priced coordinates. It remains useful for display and description length.

**Faithfulness lemma.** For fixed $V$ without imposed progression, every minimum of (1) over budget-feasible orders satisfies (H) automatically. Indeed, erase just the comparison $(u,s)$ from the strict **relation**. Transitivity survives because there was no intermediate vertex. Only $P_s$ changes. At zero saving the same prices pass with $r$ smaller by one, even if more covers are exposed. Repeating yields a supported order. Equivalently, for each head no proper subideal of its predecessors preserves its price, since any such subideal omits some maximal predecessor and prices are antitone. This is minimality at the attained price, without a claim of unique or minimum-cardinality preparation.

Progression can forbid this variation. For example an obligatory narrow-before-full pair can have zero saving. Hence impose (H) on **all** constructed designs, including bounded incumbents. Every comparison is now either witnessed locally or forced by a path of such witnesses. Any two skills with no directed help path either way remain incomparable, even inside one weak component. If the four diamond dependencies are necessary and no other help is available, the diamond is forced. Optional savings may be declined. A genuine indirect path can order skills lacking direct mutual help.

**Why this price.** A pair counts once regardless of how many paths enforce it. This measures compulsory comparisons, not the number of lost ideals. Adding $u<s$ to incomparable vertices creates exactly the previously absent pairs in
$$
(P_u\cup\{u\})\times(\{s\}\cup\{v:s<v\}).
$$
For two passing designs at fixed $V$ the addition wins strictly on score iff weighted total learning savings exceed $\omega_R$ times this increment. For a sink with disjoint preparation, 20 predecessors of $u$ cost 21 pairs, while 20 already shared cost one. At unit weights a saving of two buys only the latter. Hard readiness still takes priority. This accounts for inherited restrictions at curriculum scale without tuning to the number of vertices. Merely requiring possible help can admit redundant restrictions. Charging covers as well can favor a weak ordering between branches to save instructions. Even erasing one comparison can expose many covers. Putting $r$ first among structural costs avoids a size-dependent dominance constant. Requiring only threshold-minimal preparations would preclude useful optional learning savings.

## 2. What a progressive scope certifies

Let $f_h=(h,X_h)$ denote full certification on **all successful observed entries** of the joint schema, including nested and alternative routes. Require
$$
a=(h,C)\in V,\quad C\subsetneq X_h
\quad\Longrightarrow\quad f_h\in V\ \text{and}\ a<f_h. \tag{F}
$$
Membership alone is weaker. A selected stage must have a path of (H) covers to its own full level. Intermediate levels may branch. With empty offers any such path stays in the schema and strictly increases scope size, by rank descent on calls and strict inclusion for focal credit. With offers allow an indirect path through another schema when each link really helps. Report these paths separately. No order is imposed between arbitrary nested or overlapping labels. A stage may also help other skills.

M4a charges successful outer and nested execution by covered union, fan by retrieved schema, and guard misses by literal full membership. Successful traces alone can therefore reward complementary fragments. A nested helper can even leave expensive entries deliberate if a cheaper route wins or there is budget slack. Neither terminal success nor an existential necessity test on a fragment says that its schema was mastered.

At a terminal $V$ satisfying (F), replacing $V$ in the **open query** by its full labels leaves every coverage mask, key union, miss bit and competing schema unchanged. Thus all terminal minima agree, even with fan. Product fragments of sizes 6 and 8 and the 1/9 angle partition cannot serve as terminal substitutes. A 135-entry Row stage requires the 141-entry Row certificate even if used only inside other methods. A guard defining a distinct M1 shortcut still has its own $X_h$ and can be certified independently. A predicate discovered on traces supplies practice within a schema, without changing its guard.

Apply (F) to the design, never to intermediate mastery masks. A stage can be held before full, and only literal held labels trigger offers. If $L_{f_h}$ exceeds $t$ even with all possible preparation, the entire schema is unavailable for certification. This also applies when a hard context arose only on an unused route. The solver may execute a nested call deliberately or choose another method. It cannot silently redefine observed applicability from its solution. This is a genuine restriction of the specification. A narrower autonomous method needs an independently warranted guard. Changing the observed task domain requires reobservation.

**Split test.** Inserting a stage $a$ just below full $b$ with the same earlier set $P$ and all of $b$'s successors adds $|P|+1+|\{v:b<v\}|$ pairs. For $u=L_a(P)$, $v=L_b(P)$ and $v'=L_b(P\cup\{a\})$, the local budget rescue remains $\max(u,v')\le t<v$. Check every resulting cover. If both designs pass and other prices agree, splitting wins iff $\omega_L(v-v'-u)>\omega_V+\omega_R\Delta r$, with equality favoring the smaller repertoire. In a redesign use all surviving savings and the actual net pair change. Global rescue compares the minimum possible maximum step over terminally passing (H),(F) orders in each dictionary, with empty feasible family valued at infinity.

**Automatic discovery.** Keep the M4a-auto columns, cuts, provenance and replay quantifiers. With empty offers dictionary inclusion still brackets the optimal scalar by unrestricted and full-only, since a retained design has identical prices and tests. In M4a-auto §1 Theorem 2, any nonempty tight set forces full $h$, hence every child $g_i$ before it at $t=3$. Each unprepared child would cost 4 on its token even with automatic root. The star attains $n=N+1,r=N,J=2N+1$. That construction supplies no exponential necessity result here. Theorem 1's collision argument also gives no pair bound or guarantee of strict surviving covers. Do not use downset pruning without a new proof. Equal price tables transport design results only if the labeling also respects the progression obligations.

## 3. Revised Unified Completion Theorem and exact constructor

On the stated input the constructor returns the unique least key (1) with a labeled Hasse DAG satisfying $T$, the step budgets, (H) and (F), or certifies that no such design exists.

**Preservation.** Neither rule changes a price row. More mastery enlarges the eligible focal, descendant and offer masks, and the same-replay automatic floor weakly falls. Taking the capped maximum, replay minimum and entry maximum preserves antitonicity. Thus $P_s$ still attains the worst price over enabling ideals. Topological addition reaches every ideal and every maximal history finishes in $n$ steps. Labeled recovery, Hasse minimality for fixed order, terminal guarantees and view soundness follow as in M5 §3A.

**KST qualification.** Native affordable histories on attainable $V$ remain accessible and union-closed. The M2 intersection-closure test, equivalently unique minimal preparation clauses, still characterizes exact representation by *some* order. For exact agreement by a revised design also require $T(V)$ and (F) in that unique order. Its covers automatically satisfy (H), since the ideal $P_s\setminus\{u\}$ cannot enable $s$ under exact agreement. At loose Affine budgets both skills are fresh-affordable, so the native antichain on both fails (F). The progressive order safely restricts histories. A selected optimum need not reproduce every affordable history.

**Optimality.** Among revised designs the full key is Pareto efficient in $(n,r,L,(D_q)_q,e)$ and also with $e$ omitted. Domination improves the score or a numeric tie coordinate because all $\alpha_q>0$. Positive objective weights suffice for primary efficiency in the priced coordinates. No efficiency claim follows for projections trading away $r$ while retaining $e$. Recompute redesign and redundancy claims on feasible competitors. A restriction saving vertices with no higher remaining prices or means wins if it passes the structural tests. In particular check obligations to full levels and any newly exposed covers.

Disjoint dictionaries with matching local schema families, local culmination and M5 priced-table separation factor exactly. No foreign bit can witness (H), so all admissible designs are disjoint unions. Scores add and numeric ties and sorted equal-length lists merge in restricted global order. For interacting theories, recompute joint observations, scopes, offers and prices. Use $\omega_R\Delta r$ in the interaction comparisons.

### Exact search and proof

For each head $s$ let $A_s$ contain the possible incoming help bits. Use M5's safe support of proper focal subscopes, nonroot replay labels and offer backgrounds, or the strict single-toggle support on small tables. Write $A=\{(u,s):u\in A_s\}$. Prices depend only on $P_s\cap A_s$. In particular the existential help graph is an upper bound on possible covers.

1. Search repertoires with M5 terminal row projection, also propagating stage inclusion to full and full exclusion to all its stages. Keep the M5 lower bound with zero structural contribution, pruning only on strict excess. Terminal rows may use full bits alone by §2. Never assume monotone terminal costs.
2. For fixed $V$, the affordable permutation DP $F(V)$ of M5 is a learning lower bound by linear extension. Infinity excludes $V$. For acyclic support the sum of all individually fully helped prices is attainable by a topological history if they pass. With cycles the first affordable step matters. Neither a permutation nor these lower bounds solve the order objective. Even a reachable repertoire can lack a positive-saving progression.
3. Enumerate subsets of $A[V]$ as candidate covers. Reject cycles, sets differing from their closure's Hasse edges, failures of (F), over-budget steps and failures of (H). Reprice and minimize (1). Equivalently in acyclic support order, enumerate incoming antichains of already processed possible helpers. For chosen tails $B_s$, set $P_s=\bigcup_{u\in B_s}(P_u\cup\{u\})$ and test the head immediately. Incoming antichains are exactly the maximal elements of these predecessor ideals.
4. Every passing design appears because every cover belongs to $A$. Every retained design passes by construction. The finite key distinguishes labeled outputs. Recompute all prices, closure, covers and obligations independently. For infeasibility replay repertoire exhaustion with projection conflicts, failed tasks, impossible steps, closed reachable-mask witnesses or exhaustive failed order branches, as appropriate. A restricted history search cannot certify native deadlock.

This replaces the component optimization by selection of directed help edges and pricing of their **union of ancestor pairs**. Independent weak support components factor at fixed $V$ after checking progression paths are possible. The direct search has at most $2^{p+|A|}$ repertoire/edge choices for $p$ labels, apart from price compilation and polynomial work per choice. M5's full-only Set Cover reduction still uses antichains. No polynomial solve-time claim is needed.

### CP-SAT or binary MILP

Use the following formulation in [solver_mip.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/solver_mip.py) and [the trace compiler](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/_mip_traces.py). It needs no component labels. Let $Q$ be the off-diagonal reachable pairs of $A$ computed once with bitsets. Use Boolean $x_s$ for selection, $c_{us}$ for covers on $A$, $y_{is}$ for strict ancestry on $Q$, and zero for absent indices. Enforce
$$
 c_{is}\le y_{is}\le\min(x_i,x_s),\qquad
 x_a\le x_{f_h},\quad y_{a f_h}=x_a \quad(a\text{ proper for }h).
$$
Empty offers give the fixed lexicographic order (call rank, scope size, ID) on potential arcs. In general use the support's strongly connected components. Within each cyclic component of size $k$ use positions $0,\ldots,k-1$ with $d_u+1\le d_s+k(1-c_{us})$ for internal arcs. The condensation already orders intercomponent arcs. Equal positions need no comparison. **Only chosen arcs impose precedence.**

For each possible $(i,s)$ set
$$
 z_{ius}=y_{iu}\land c_{us},\qquad
 b_{is}=\bigvee_{u\in A_s:\,(i,u)\in Q}z_{ius},\qquad
 y_{is}=c_{is}+b_{is}. \tag{2}
$$
Use empty OR zero. Implement AND by two upper bounds and the sum minus one lower bound, OR by each input as lower bound and their sum as upper bound. The integer equality forbids a cover parallel to a longer path, while many longer paths count once. Induction in the selected topological order proves exact reachability by the last edge. Every Hasse graph realizes these equations. No total ordering of incomparable skills enters the price.

Use $n=\sum x$, $r=\sum y$, $e=\sum c$. For small supports, channel $(x_s,(y_{us})_{u\in A_s},\ell_s)$ to the zero row or a selected mask $M$ with $\ell_s=L_s(M)\le t$. In that row allow $c_{us}=1$ only for $u\in M$ with $L_s(M\setminus\{u\})>\ell_s$. One-hot row indicators suffice in MILP. Use exact passing task rows on $x$.

**Wide supports.** Do not enumerate toggles or mask tables on Grade 4. Compile prompted replays from directed ancestor bits, restricting the root to proper subscopes and using the entire relevant mask on descendants. Use the existing event and lifetime discount ORs, recomputed maximum live load, minimum over legal replays per entry and maximum over entries. For offers, AND the literal background bits per record, maximize triggered credit including zero, and take the maximum with the recomputed automatic-root floor **inside each replay**. Use exact max/min equalities or bounded selector linearizations. Set absent $\ell_s=0$. Open routes use $x$, all outer legality checks, distinct-schema fan and task bounds. Minimize weighted means and sum selected step prices. Recompute exact minima even at zero weight.

To avoid copying trace circuits per marginal, separate (H) at integer solutions. For each failing cover and realized projected mask $M$, add
$$
 c_{us}\le \sum_{j\in M}(1-y_{js})+\sum_{j\in A_s\setminus M}y_{js}.
$$
The same mask always gives the same failure. Batch violations in ID order and solve again. Tighten early with $L_s(\varnothing)>t\Rightarrow\sum_u c_{us}\ge x_s$ and individually necessary bits from the maximally helped test without each bit. Avoid a wide call to the exhaustive `helpers` property.

**Size and dense case.** Equation (2) uses $O(p+|Q|+|A|+\sum_{(u,s)\in A}|\operatorname{Anc}_A(u)|)$ terms, at most quadratic for bounded mean support size. On the baseline 309 labels the raw support has 6,643 arcs, maximum incoming size 84, 9,183 reachable pairs and 105,410 conjunctions. This is sparse relative to a full triple array. Dense support can still make (2) cubic. For dense blocks use the following exact separation in place of materializing (2), with only the pair and arc variables initially.

* For a selected path $P:i\leadsto s$ missing $y_{is}$ add $y_{is}\ge1-\sum_{a\in P}(1-c_a)$. For a selected arc with an alternate longer path $P$, add $c_{is}\le\sum_{a\in P}(1-c_a)$.
* For $y_{is}=1$ without a path, let $U$ be $i$ and all vertices it currently reaches. Add $y_{is}\le\sum_{a\in A\cap(U\times U^c)}c_a$. Every realizing path must leave $U$.

Check closure before marginals. Use sorted traversal and a shortest violating path with ID ties. Each cut is valid and excludes the offending assignment. Finite re-solves give the same optimum, with quadratic initial order size and no worst-case bound on accumulated cuts better than enumeration asserted here. Trace size depends separately on explicit replay data.

**Proof status.** Scale rational terms by common denominators and gcd, check integer domains and objective range, and fail explicitly on overflow. Solve successive numeric coordinates to proven optimality, fixing each value. With counts fixed, maximize each inclusion bit in increasing ID order, vertices then directed covers, to obtain lexicographically least lists. Separate violations throughout. A primary proof alone certifies $J$ only. For bounded runs keep only independently validated incumbents, including any supplied seed. A relaxation supplies a lower bound, never a design by itself. Use the strongest valid primary bound across iterations, conservatively rounding in scaled units. Report exact $J$, bound, $(J-\mathrm{LB})/\max(1,|J|)$, primary and full-key proof flags separately. A timeout without a valid incumbent is unknown. Infeasibility requires proof.

## 4. Width is visible, but practice has limited transfer

[Grade 4](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py) uses the [column and subtraction productions](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/probes/arithmetic.py). The six **paper** inputs per operation have widths $(2,2,3,3,5,7)$. I repriced their successful traces at baseline parameters with full descendants, leaving the root unmastered. These are work and peak, before open fan.

| Operation | Fresh peak | Prepared peak | Prepared work | Automatic work |
| --- | --- | --- | --- | --- |
| Add | 1,2,2,2,2,2 | 1,2,2,2,2,2 | 10,13,17,17,25,33 | 8,11,14,14,20,26 |
| Subtract | 1,1,2,1,2,2 | 1,1,1,1,1,1 | 12,17,24,28,36,48 | 8,13,18,22,26,34 |

Paper limits the peak. It does not make work constant. Iterations, calls, paper actions and carry or borrow work still matter. Add delegates arithmetic to AddDigit. Across 147 observed Add contexts the root has no transferable keys. A practiced width therefore gives coverage on known entries and **zero** root transfer to an uncovered wider entry. With AddDigit, full costs 33 even with every automatic proper scope available. The width-at-most-two step alone costs 13. No automatic stage can lower that maximum on this background.

Subtract has 87 guaranteed keys in union over 107 entries, including the deficiency test. With full descendants, width at most two costs 17 and brings full from 48 to 47. Width at most four costs 28 and brings it to 46. Even the 106-entry scope with at most one true deficiency test costs 48 to bring full to 34. None pays for itself in isolation. These are local comparisons, not a theorem about all coupled optima.

**Verdict.** Classify the width gap as a granularity and transfer-model boundary. Constant peak alone is an inadequate explanation. M4a prices a single worst certification attempt and subsequent execution. It contains no estimate of how repeated practice generalizes control of a loop to new trip counts. A measured iteration may represent necessary ongoing work. Neither automaticity of that control nor a universal discount follows from the trace. Keep the effort model for S1, report the missing generalization explicitly, and require independent evidence before changing it. The 101 reference topics supply no calibration equation.

## 5. Grade 4 feasibility certificate

Use the 90 schemas, 309 automatic labels, 66 requests, 236 inputs and seven units of [verify_s1.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py). Freeze the **same** 66 rational bounds before changing seed construction. Reproduce them at the baseline as the per-request maximum worst over its full/120, auto/82 and auto/120 seeds plus 5. The SHA-256 of the UTF-8 result of `json.dumps(target_bounds, sort_keys=True, separators=(',', ':'))` with baseline string values is `2fa3a852a41ee7fd8086a6fcbbdd1268098217520d644519c0720389b003e484`. Verify the hash and use the frozen input in the rerun. Do not derive budgets from a new solver outcome.

**Lower bound.** The fourth and fifth paper quotient inputs each have exactly two accepted outer alternatives, automatic IDs 182 and 190. Their full prices even with all other labels are 89 and 132. This alone rules out 82 by (F). To obtain sharp bounds, sweep all labels in increasing $(\rho,\mathrm{ID})$ with $\rho=(\mathrm{rank},|C|)$, admitting a label if its price given the accumulated mask passes. Ignore (H),(F) during this relaxation. By induction every attainable label is included, since all possible helpers come earlier. Only the full labels in this mask can supply terminal outer methods. Test route existence here, without relying on monotone fan.

All prompted prices are half-integral for these inputs. At auto 104.5 and full-only 109.5 the four missing full labels have the following prices against their respective final sweep masks. Match schemas across dictionaries.

| Auto ID | Full schema | Auto | Full-only |
| --- | --- | ---: | ---: |
| 168 | Find a quotient digit | 105 | 110 |
| 178 | Bring down digits in long division | 133 | 145 |
| 182 | Use long division | 134 | 146 |
| 190 | Accumulate place-valued partial quotients | 182 | 192 |

Both outer alternatives are unavailable throughout the corresponding lower ranges. This is an infeasibility certificate independent of the solver and objective.

**Upper bound.** I checked the following witnesses with the baseline validator, exact task costs, and separate cover and culmination tests. Use all full schemas except 190 at 110. At auto 105 add stage 167, the 217 entries of schema 168 with minimum fresh work at most 79. It costs 47 given full descendants. Full then costs 105 versus 110 without it.

To reproduce, process the selected labels in the sweep order. For each head take all selected raw support bits and their already computed ancestors. Repeatedly scan the maximal predecessors in increasing ID order. On the first zero marginal, discard just that pair, retain all ancestors and restart. Stop at all positive marginals and take the maxima as covers. Each predecessor set stays an ideal with unchanged head price. Verify (F) separately, since the procedure alone does not ensure it. The full-only calculation can use the corresponding full labels of the automatic dictionary with the same relative order.

| Dictionary and $t$ | $n$ | $e$ | $r$ | $L$ | $D$ | Depth in edges | Weak components | Max out/in |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Full-only 110 | 89 | 111 | 376 | 4249/2 | 89714/105 | 7 | 13 | 18/4 |
| Automatic 105 | 90 | 112 | 404 | 4333/2 | 89714/105 | 8 | 13 | 18/4 |

The second graph has $167\lessdot168$ with marginal 5. Together the bounds prove a real rescue on $[105,110)$.

**The stage is compulsory at 105.** Let $U$ be the auto sweep mask at 105. It omits IDs 160, 161, 186, 188, 189 and 190. Hence the fourth input forces 182. The two further tests
$$
L_{182}(U\setminus\{182,168\})=125,\qquad
L_{168}(U\setminus\{168,167\})=106
$$
force 168 before 182 and 167 before 168 by antitonicity. No possible intermediate exists between 167 and 168. Any help path there must increase scope size within the same schema, and 217 is the largest proper size. Thus **every** feasible design at 105 has this budget-necessary cover, even with all alternative stages available.

The IDs identify test observations only. For deterministic hints sweep at the requested budget and start with all reachable full labels. Process failing heads in rank and ID order. Try reachable proper helpers of selected schemas in increasing ID order, first singly, then in subsets of increasing size with lexicographic ties, stopping at the first affordable augmentation. Recheck any new stages recursively. For S1 only 168 needs augmentation at 105 and 167 alone works. Apply the witness construction and validate the entire result. A failed seed says nothing about feasibility.

## 6. Verification contract for `gpt-6.2-sol`

### Implementation and independent checks

1. In `optimize.py` use `w_R` as the second weight and (1) throughout fixed and free repertoire search, bounds, keys and reporting. Keep diagnostic tuples below in $(n,e,r,L,D,J)$ order. In `progressive.py` and `unified.py` enforce literal full selection and ancestry, preserve partial execution masks and certify structural exhaustion. Apply the same criterion to prepared, combined and solver paths, including `cross_rep.py`, `combine.py`, Pareto checks and gluing. Keep M2 budget diagnostics distinct from design validity. Require the revised design validators, including `validate_unified_dag`, to check budgets, (H) and (F). Require output edges equal to the independently computed Hasse covers.
2. Implement §3 in `solver_mip.py` and `_mip_traces.py`. Use directed masks even for wide traces. Include conjunctive and cyclic offers, the automatic floor, guard misses, peak ties, zero weights, rational scaling, overflow, early cutoff and unproved-incumbent tests. Compare exact keys and infeasibility to the reference for small inputs. Exercise both sparse equations and separated paths, including a spurious ancestor and a redundant arc. Compare direct pricing with projected tables on the same small instance.
3. Run `scripts/verify_{m1,m2,m3,m4a,m4a_auto,m4b,m4c,m5,solver_mip}.py` individually under hash seeds 0, 1 and 42. Use the exhaustive strict-order oracles with independent closure, prices, (F), single-cover toggles and (1). Keep raw enumeration and M2 budget counts as separate controls. Compare deterministic full keys, validate certificates and reject tampering. Test graph properties directly, without assertions about internal search routines.

### Regression values

The following expectations come from the price rows, small order enumeration and arithmetic support search. They are targets for the implementation, not results of a revised CP-SAT run. Retain the numerical C/L/A/R, balanced and compression coefficients, interpreting coordinate two as the pair price.

**M3 arithmetic.** Use the base repertoire of `verify_m3.py`, adding Half and Benchmark only in A. The four passing repertoires and task minima persist.

| Regime | $(n,e,r,L,D,J)$ | Description bits |
| --- | --- | ---: |
| C | $(20,7,8,402,421/2,2080)$ | 185 |
| L | $(20,13,21,309,421/2,2372)$ | 245 |
| A | $(22,14,22,321,209,6877)$ | 265 |
| R | $(20,16,29,295,421/2,295)$ | 275 |

* C has AddDigit → Standard and Standard, Row, MulDigit, Add, Div, Gcd → Fraction Sum.
* L has AddDigit → Add and To fraction, MulDigit → Row and Common Denominator, Add and Row → Standard, Standard and Gcd → Fraction Sum, Div → Gcd, Gcd → Reduce, AcrossZeros → Borrow and Subtract, and SubDigit → Subtract. A adds Half → Benchmark.
* R uses the L pattern with **Standard** supplying To fraction and **Borrow** supplying the AcrossZeros branch into Subtract via AcrossZeros → Borrow → Subtract. Include Div → Divisibility and To mixed, and CompareInt → Common Denominator. Verify the four fixed A scores in base, Half, Benchmark, both order as $(6887,6900,6925,6877)$. The pair still costs 35 to acquire for 45 fluency saving.
* Hub requires the complete $3\times3$ bipartite graph and isolated z, $(7,9,9,36,28,790)$. Every caller needs every fact. Via-z and chained fact orders fail (H). Compare-only C/L/A/R scores are $300,321,341,16$ with design counts $4,8,8$ at sizes $3,4,5$. Word scores are $400,451,761,45$ with $4,4$ designs at sizes $4,5$. The description-code tradeoff remains 32 versus 29 bits.

**Scoped and integrated probes.** Counts in this table apply both structural tests after the budget tests. Each denominator counts all subset/order pairs per setting.

| Probe | Step budgets | Passing designs | Required outcome |
| --- | --- | --- | --- |
| Affine manual and auto | 11,12,31 | 0,1,2 of 6 | Short → full $(2,1,1,22,4,29)$ at 12 and 31. Compression 210 at 12 and full alone 100 at 31. |
| Word full-only | 15,28 | 0,2 of 32 | Emit → Decode and full Encode at 28, score 58. |
| Word manual | 15,28 | 1,4 of 318 | Short → full Encode and Emit → full Decode, $(4,2,2,42,9,57)$. |
| Word auto | 15,28 | 1,4 of 5552 | Same. The extra Decode stage cannot strictly prepare full Decode. Winner has nine ideals and 9,16 native states. |
| Integrated rescue | 9 | 2 of 318 | C selects $m\to a\to b'$ at $(3,2,3,24,4,330)$. Its A score is 183. A adds $m\to v$ at $(4,3,4,27,17/6,164)$. Whole-only and empty offers remain infeasible. |
| Integrated reciprocal | 8,10 | 0,7 of 318 | At 8 replay the deadlock. At 10 A selects only $a\to b'$ at $(2,1,1,18,4,161)$. The graph with $a\to b',a\to m,m\to v$ costs 163 since $a<v$ also counts. |

* Retain Affine's transfer and mismatch tests. For mental Add given AddDigit, verify entry costs $(9,12,15)$, with width $(7,10,15)$ and zero carries $(7,12,12)$. The width step alone fails (H) into full here. Keep mask-level tests on arbitrary practice. Automatic variability, identity and loop-scale generation are unchanged.
* In M4a-auto §4 test 4 both budgets $(2,3),(2,2)$ give both children → full $h$, $(3,2,2,8,4,5)$ for unrestricted, downset and automatic dictionaries in ambient IDs. Retain the 253,423 and 318 scans, vector tests and $J\ge n$ cutoff. Explicitly reject the partial $h,d$ design.
* M4b reciprocal at $8,10,12$ has $0,1,3$ designs with minimum balanced score 32 when feasible. Keep the three-reader conjunction fork and one-edge vertex-only winner. Fraction at 13 has score 23, at 22 the supported balanced scores are $23,25,40$ and vertex-only $1,2,2$. M4c joint Word plus fixed point has eight designs and scores $500,557,897,51$. Parity counts left/right/joint are $16,1,12$, cue loose $3,1,3$, tight $2,1,0$, copy $1,1,2$. Visual has five designs in each variant, HVR scores 227 versus H 230 in A, threshold $300/11$. Unprepared independent readers have one joint antichain when both are required and affordable. Carry these checks through the M5 specializations.
* Solver shared-helper scores remain $80,3\cdot2^{54}+77,87$ with a two-child fork in the tight case. In the 16-unit scale fixture each independent ten-label unit selects local IDs $0,2,5,6,7,8,9$ with $0\to2,5,7$ and $7\to8$. Verify $(n,e,r,L,D,J)=(112,64,80,1648,1486/3,3822)$ by solving one unit exhaustively and checking the disjoint union. Keep the bounded scale and runtime checks.

### Adversarial tests and S1 gate

* Force four full labels with only the diamond dependencies of §1. Give each head price 1 plus the number of missing required parents at $t=1$. Check four covers, five pairs, depth two, six ideals and zero unsupported covers. Add an independent fifth label, include zero pair weight, and reject a comparator with a zero marginal even if it can help on another mask. Test a redundant pair of substitute helpers, an optional saving of two with 20 inherited versus shared ancestors, and a reciprocal deadlock. Check every returned edge by independent repricing.
* Require rejection of the product union, complementary angle scopes and Row truncation even when the execution query passes. In the baseline export the angle split is in **moderate balanced**. Also reject a stage parallel to full, a zero-saving compulsory stage and an unreachable full helper with an easy used entry. Accept an independently guarded shortcut and genuine Affine, Word, integrated and §5 progressions. Check terminal equality with full projection and intermediate differences before culmination.
* Run [verify_s1.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py) on the five original regimes and full-only/82 control. Expect both 82 runs infeasible, all four 120 runs feasible. Add balanced full-only/105, auto/105 and full-only/110, respectively infeasible, feasible and feasible. Validate §5 witnesses independently of search and retain the baseline bounds. Require the budget-necessary 217-to-222 quotient-digit cover in every auto/105 result. No quota applies at 120.
* Pin versions, one worker, solver seed 0, sorted construction and a cumulative 0.8 deterministic search units per regime across re-solves for the baseline comparison. Report any extended proof run separately. Seed only with validated designs. Export machine-readable per-regime status, objective components, bound, gap, proof flags, build/search/validation and total wall times, deterministic time, solver size and cut counts. Report missing incumbents explicitly. Confirm all hard tests with exact rationals and fresh traces.
* Compute weak components by undirected traversal including isolates, depth by longest cover path in edges, and branching by in/out histograms, maxima, counts of forks and joins and mean outdegree among nonsinks (zero if none). Report $r$, largest component, unit counts, every cross-unit cover with its marginal, proper-to-full paths, and separate counts of positive-saving and budget-necessary stages. A proper label cannot be terminally necessary under (F). Keep structural invalidity separate from the M2 role counterfactuals.
* **Fail** on any unsupported cover, missing culmination, invalid price or graph, contradictory feasibility result or irreproducible certificate. Treat unknowns as unresolved. For the realism gate inspect the widest forks, longest paths, unit crossings and all seven unit discrepancies against [E3](../../E3-grade4-math-academy-syllabus.md). Report each as justified compression, unresolved structural failure or external convention. A supported chain is possible. Neither a fixed depth cutoff nor matching 101 topics establishes realism. Keep S1 open until this audit and the solver evidence support the conclusion.
