# M4a-load. Acquisition novelty and convex overload

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `19c7639`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/19c7639) · [S1 revisions §§1–3](S1-revisions-dag-structure-and-scoping.md) · [M4a-transfer §§1–4](M4a-transfer-parameterized-and-coordination.md) · [Unified Completion Theorem](results/unified-completion-theorem.md)

**Decision.** Keep the entire prompted attempt for readiness. Price how far the certification's required capacity stands above its fully automatic requirement. Charge a higher marginal price for the part of that excess above a comfort level. The reference is fixed per certification, even when the learner lacks a helper. This gives exactly the same strict help tests, with one optional integer maximum per head.

**Consequence.** At $t=120$ a supported Grade 4 redesign with width-four Add and Subtract practice and a quotient-digit stage saves **271** balanced score units under the stress setting below. It costs **100 more** at baseline. Both designs pass with slack. This comparison of explicit witnesses establishes a score incentive. Choosing among all designs still requires optimization.

## 1. What is being acquired?

Use the finite effective M5 input with S1's order rules and M4a-transfer's three prices per occurrence. Fix the observed entries, scopes, offers, replays and task profiles throughout. For $s=(h,C)\notin M$ abbreviate the attempt load $L_s^{\rm cap}$ by $\ell_s$. With fan suppressed, write

$$
 F_\pi(M)=A(\pi,M\cup\{s\}),\qquad
 U_\pi(M)=\max\{F_\pi(M),A_s(\pi,M)-d_s(M)\},\qquad
 \ell_s(M)=\max_{z\in C}\min_{\pi\in\Pi_h(z)}U_\pi(M).
$$

Here $A_s$ uses only literal proper subscopes of $C$ at the root and $M$ on descendants. $d_s$ is the largest literally triggered credit including zero. $F_\pi$ makes the root automatic on **this replay**, retaining deliberate descendants. Keep this floor inside the replay calculation.

### Why the root difference fails

Use one entry, one parent call to a child, $k=1,w=3$, two matches, no transitions, offers or paper. Acquire and release each group of holdings together, with no overlap between frames' groups.

* **Joint peak.** The child holds two private items, then the parent holds three after return. Prompted and automatic-root costs are $(11,8)$ before child mastery and $(11,2)$ afterwards. The difference grows from 3 to 9. Even the capped difference $U_\pi-F_\pi$ fails. The prompted maximum never moves.
* **Replay switch.** Let two child productions return distinct flags. One holds two shared items and elicits no parent work. Its pair stays $(8,8)$. The other holds three private items and triggers three unit parent edits by a Match on the flag. Its pair goes from $(14,11)$ to $(5,2)$ upon mastering that child. Both individual gaps are constant. The difference of minima grows from 0 to 3, as does the gap on the minimizing prompted replay. Both examples use successful isolated replays, as in [the M5 floor probe](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m5.py).

Thus no exact summand complementary to the moving root floor can always be antitone. Adding even a small positive weight on that difference to a function of $\ell_s$ fails on the first example.

### Fixed automatic requirement

Let $H^*$ contain the full certification of **every** observed schema, independent of selection, attainability or budget. Use ordinary fan-free work without focal screening or offers. Define

$$
 R_s=\max_{z\in C}\min_{\pi\in\Pi_h(z)} A(\pi,H^*),\qquad
 N_s(M)=\ell_s(M)-R_s. \tag{1}
$$

$R_s$ is the least capacity sufficient for every entry under complete automaticity. Compute each automatic entry minimum once and take scope maxima. In the successful replays with all frames masked this is overhead plus $w\max_\tau S_\tau$ per replay, including shared load, matches, paper and transitions. Use the actual work rules including miss handling. $H^*$ is a measuring reference, never a learner state assumed reachable.

**Lemma.** $k\le R_s\le\ell_s(M)$ and both terms of $\ell_s=R_s+N_s$ are antitone. Indeed, on each replay full coverage gives $A(\pi,H^*)\le F_\pi(M)\le A_s(\pi,M)$ by rank descent and the masks. As $M$ grows, eligibility and practiced-key unions grow, so each multiplier in $\{1,\eta,0\}$ weakly falls. Every live sum with shared holdings and every direct charge weakly falls. The joint peak does too. Hence both work prices are antitone and $d_s$ is isotone, even for cyclic offers. The floor maximum, fixed replay minima and entry maxima preserve these inequalities. Subtracting the **constant** $R_s$ preserves every difference. In the two examples $R_s=2$ and $N_s$ goes $9\to9$ and $6\to3$ respectively.

This measures the **extra capacity required to certify**, including unmastered descendants and residual coordination. It can include the cost of taking a longer route while a helper is unavailable. It need not count every unfamiliar action. For example, two single-replay entries with automatic costs $(10,2)$ and prompted costs $(10,9)$ have zero excess at the scope level. The easy entry's work fits inside the routine requirement. This is the consequence of pricing the worst required capacity, without assigning the two maxima to a common witness. $D$ still prices actual terminal usage with route choice, masses and fan. It need not include a particular lesson replay at all.

[E1 §§3–4](../../E1-mastery-systems-and-cognitive-grounding.md#3-cognitive-science-evidence) motivates separating automated components from concurrent coordination and external access. [E4 §§1–4](../../E4-procedural-transfer-loop-generalization-and-length-effects.md) motivates retaining case-sensitive practice and residual work on repetitions. Neither determines a convex law or a human threshold. The same construction applies to a proof or rewrite with declared guards, storage and calls. No digit, loop or particular representation is required.

## 2. Price the excess where it occurs

Use rational routine share $0\le\rho\le1$, comfort level $c>0$ in attempt units and extra slope $\gamma\ge0$. Write $[x]_+=\max(0,x)$. For fixed $R$ define

$$
 \phi_R(l)=\rho R+(l-R)+\gamma[l-\max(c,R)]_+,\qquad
 \Phi_s(M)=\phi_{R_s}(\ell_s(M)),\qquad \Phi=\sum_{s\in V}\Phi_s(P_s). \tag{2}
$$

The overload term charges the length of $(R,l]$ above $c$, equivalently $[l-c]_+-[R-c]_+$. Routine work occupies capacity even when $\rho=0$. If $R\ge c$, every extra unit is expensive. A purely automatic attempt pays only $\rho R$ and must still fit $t$. A lesson below comfort has marginal rate 1. Above comfort the rate is $1+\gamma$. Thus the price is nonnegative, convex and **strictly increasing** in $l\ge R$. The soft price ranks feasible attempts while the hard bound still excludes over-budget steps. Choose $c<t$ to exercise both regions. Changing $t$ alone never changes a score.

| Setting | $(\rho,c,\gamma)$ | Use |
|---|---|---|
| L | $(1,20,0)$ | Exact baseline $\Phi_s=\ell_s$, any $c$ |
| N | $(0,20,0)$ | Linear excess alone |
| O | $(0,20,16)$ | Strong overload sensitivity, marginal rate 17 |

Use L for existing default calls and O as an explicit experiment. With $\gamma=0$ the schedule is linear in the two components. Exact S1 recovery also requires full routine weight. Keeping these controls independent lets N isolate the source of a reversal. The stress values are uncalibrated. The main rival, squaring the entire attempt, charges the automatic part at increasing rates even with zero novelty. For Add the split costs $13^2+(129/4)^2=19345/16>1089$. A single kink specifies where marginal strain matters and avoids products of decision variables.

### Exact split test

Let $a$ precede full $b$ in a proposed split, with respective attempts $u,v'$ versus $v$ for full alone, $\delta=v-v'$, and $h_s(x)=[x-\max(c,R_s)]_+$. Assume both designs pass, other head prices agree and the full projection agrees. Then the learning saving is

$$
 G=\delta-(u-R_a)-\rho R_a+
 \gamma\big(h_b(v)-h_b(v')-h_a(u)\big).
$$

Split strictly on score iff $\omega_L G>\omega_V+\omega_R\Delta r$. Equality favors the merge by vertex count. Inserting directly with the same predecessors $P$ and all the successors of $b$ gives $\Delta r=|P|+1+|\{v:b<v\}|$. Recheck **every** cover. For a redesign sum actual savings across all heads and use actual changes of $n,r,D$. A local rescue instead needs $\max(u,v')\le t<v$.

With positive $\omega_L$, a positive coefficient of $\gamma$ buys the split once $\gamma$ times that coefficient exceeds $(\omega_V+\omega_R\Delta r)/\omega_L-G|_{\gamma=0}$. A nonpositive coefficient cannot turn a losing split into a winner by raising $\gamma$. Below comfort there is no premium. A small genuine saving can still lose to the stage's own excess or pair cost. No general claim that every easy split loses is valid, particularly with free structure. A zero marginal cannot justify a direct cover at any weight.

## 3. Revised completion theorem

On the input of §1 with §2's parameters, use the strict order's Hasse edges $E$, $n=|V|$, $r=\sum_s |P_s|$, $e=|E|$ and $D=\sum_q\alpha_qD_q(V)$. Retain positive rational task weights and budgets and nonnegative rational objective weights, at least one positive. Require all terminal worst bounds, $\ell_s(P_s)\le t$, and

$$
 u\lessdot s\ \Rightarrow\ \ell_s(P_s\setminus\{u\})>\ell_s(P_s) \quad (H),
 \qquad (h,C)\in V,\ C\subsetneq X_h\ \Rightarrow (h,C)<(h,X_h)\in V \quad (F).
$$

The exact constructor returns the unique least labeled design under

$$
 J=\omega_V n+\omega_R r+\omega_L\Phi+\omega_D D,\qquad
 K=(J,n,r,\Phi,D,e,\operatorname{ids}(V),\operatorname{ids}(E)), \tag{3}
$$

or certifies infeasibility. Use increasing M5 indices and directed pairs.

**Readiness and faithfulness.** By (1)–(2) both maxima over enabling ideals occur at the least one $P_s$. Strict drops in $\ell_s,N_s,\Phi_s$ coincide even with zero objective weight. Test (H) on $\ell_s$ alone. Both backgrounds are ideals because the tail is maximal. Any proper subideal omits a maximal predecessor and so has strictly higher price. Conversely, without imposed progression, relaxing just one zero-saving cover comparison in the transitive relation preserves transitivity (there is no intermediate), all budgets and all head charges. The smaller $r$ wins on score or ties even if $e$ rises. This proves the S1 Faithfulness Lemma. With (F) that variation may be forbidden, so enforce (H) explicitly. Under (F) full labels alone preserve terminal coverage, practice, miss eligibility and schema fan. Intermediate masks and offers remain literal.

**Preservation and KST.** Topological addition reaches every ideal and finishes every maximal history in $n$ steps. The labeled order recovers frontiers and all prices given the input. Principal ideals recover the order as join-irreducibles, hence the unique minimal Hasse presentation. Open legality, view soundness, task minima and worst guarantees are unchanged. On attainable $V$ the native affordable endpoints are accessible by truncation and union-closed by appending missing steps of another history using antitonicity. They equal the ideals of an order iff intersection-closed, equivalently each head has one minimal native enabling clause. Indeed intersections give least enabling sets (intersect also after adjoining the head). Unique clauses force predecessors in every history, acyclic by attainability, and topological addition realizes all their ideals. This unique order automatically satisfies (H), since a relaxed cover would allow a native step outside the order. It qualifies exactly when terminal bounds and (F) also hold. An optimum can restrict native histories.

**Efficiency and composition.** Domination in $(n,r,\Phi,(D_q)_q,e)$, or with $e$ omitted, improves the score or a numeric tie coordinate. Positive weights give primary efficiency on priced coordinates. This is efficiency for the stated learning criterion. Preserving raw-sum Pareto efficiency simultaneously is impossible for the requested kind of reversal. In §5's Mental Add reversal the direct design has fewer vertices, pairs and covers, lower raw sum ($18<111/4$) and identical terminal means. The split wins strictly on the revised price.

For disjoint exhaustive dictionaries with local culmination and common parameters, test equality of the joint and restricted local rows for **each of** $\ell_s,\Phi_s,d_{qx}$ at every relevant mask. Equivalently test local rows and single foreign toggles by telescoping. Given M5 price equality, only one extra constant comparison per head is needed since

$$
 \phi_R(l)=l+\gamma[l-c]_+-\big((1-\rho)R+\gamma[R-c]_+\big).
$$

Compare the parenthesis, automatically equal for stable local automatic replays and identically zero at L. For example a unit match with either three unit edits or one shared item at $w=3$ gives fresh price 4 in each case but references 1 and 4. M5's threshold test alone concerns $\ell,d$ and does not in general identify an automatic reference from a prompted maximum. Under priced separation foreign bits cannot witness (H), hence every order factors and every union of admissible orders passes. Scores and numeric ties add, so primary minima add and project, and equal-length sorted lists merge monotonically in restricted global index order. For interaction, reobserve jointly and recompute references as well as prices.

**Exhaustion.** Keep the safe support of proper focal scopes, nonroot replay labels and offer backgrounds, or the exact strict toggles on small tables. The reference adds no mastery bit. Retain terminal row propagation on full bits, culmination implications and impossible-step tests. With required $I$ and allowed $U$, sum $\Phi_s(U\setminus\{s\})$ for $s\in I$ as a lower bound, with $|I|$, zero pairs and compatible task minima. Prune only on strict score excess. For fixed blocks use

$$
 B(\varnothing)=0,\qquad
 B(C)=\min_{s\in C,\ \ell_s(C-s)\le t}\{ B(C-s)+\Phi_s(C-s)\},
 \qquad C-s=C\setminus\{s\}.
$$

The last-step decomposition is exact for histories, with empty minimum infinite. A topological history of acyclic support attains all individual minima if affordable. Cyclic support needs reachability. Any linear extension only improves charges, so $B(V)$ bounds orders below. A history alone need not satisfy (H),(F).

Enumerate support cover subsets on surviving repertoires, checking acyclicity, exact Hasse equality, (H),(F) and all budgets. Every qualifying design occurs by (H). Weak support components factor at fixed $V$ once culmination paths are possible. Minimize (3), then revalidate. Replay failed projections, step tests, closed reachable-mask families or exhaustive failed order branches to certify emptiness. Feasibility and its certificates are identical across settings. For $p$ labels and $m$ support arcs the $2^{p+m}$ selection/edge bound, separate table and exploration costs and full-only vertex hardness persist. Zero excess is possible, so a parsimony argument may use a strict vertex tie improvement on an otherwise weakly improving admissible competitor, with no positive lower bound assumed on its learning saving.

## 4. Exact solver change

Keep [S1 §3](S1-revisions-dag-structure-and-scoping.md#3-revised-unified-completion-theorem-and-exact-constructor)'s selection $x$, covers, directed ancestry, cyclic positions, last-edge equations or separated path cuts. Keep raw attainment, tightening, offer ANDs, focal filtering, three-state occurrence pricing, instantaneous maxima, same-replay floor, replay minima, entry maxima and terminal routes. Compute $R_s$ from the complete observations **before** solver exclusions.

**Tables.** In `_projected_prices` filter masks by $\ell\le t$ and set supported bits by raw strict toggles. Write $\phi_{R_s}(\ell)$ into the price column, zero on the absent row. Keep one-hot row selection in MILP. No additional rows or variables.

**Trace circuit.** In `TracePrices._learning` let $a$ denote the existing effort scale (integer units per effort), $p_s$ the compiled raw prepared expression and $U_s$ its integer upper bound capped by $\lfloor at\rfloor$ for selected heads. $r_s=aR_s$ is integral on this lattice. If $U_s<r_s$ force absence and skip that slot. Otherwise use the current selected cost slot for an integer $z_s$ in $[0,U_s-r_s]$, with $z_s+r_s=p_s$ when selected and $z_s=0$ otherwise. Thus $z_s/a$ is selected excess. For $ac=m/d$ in lowest terms put

$$
 b_s=\max(0,m-dr_s),\qquad
 y_s=\max(0,dz_s-b_s).
$$

Return the nonnegative rational sum of terms

$$
 (1/a)z_s+\rho R_s x_s+(\gamma/(ad))y_s. \tag{4}
$$

This is exactly (2) on selection and zero on absence. Use `AddMaxEquality` with domain $[0,\max(0,d(U_s-r_s)-b_s)]$. Fold constants, omit the hinge at zero slope, and use $dz_s$ directly when $b_s=0$. At L the original selected raw slot suffices.

**MILP.** For $v=dz_s-b_s\in[L,U]$ straddling zero require $y\ge0,y\ge v,y\le Uq,y\le v-L(1-q)$ with binary $q$. The two branches force exactly the maximum. Use valid bounds on **unselected** raw expressions for conditional equalities. Apply bounded selector extrema throughout, even at zero weight. Exactness here concerns the formulation. A floating solver tolerance alone supplies no proof.

Keep the trace lattice including credits and products with $\eta,1-\eta$. Scale (4), primary and tie coordinates by rational LCM and gcd, aggregating repeated variables and preserving offsets. Check integrality before conversion, signed affine bounds, products, domains, route sentinels, sums and solver range. Reject overflow. No rounding of comfort, replay prices or weights. Fix proven numeric optima successively, then prefer inclusion bit by bit in increasing vertex and cover order. Separate closure before raw (H) cuts at each solve. Each violation excludes the offending assignment by the same support projection as S1. Finite separation and independent key reconstruction give (3).

The reference pass is linear in explicit replay accounting plus scope memberships with entry caching. Trace pricing adds at most **one integer and one maximum per allowed head** in CP-SAT, at most 315 each on S1, and no new per-replay or per-marginal circuit. More sharply, cap $U_s$ also by $a\ell_s(\varnothing)$ by antitonicity. At O, only heads with $R_s<20<\min(t,\ell_s(\varnothing))$ need a maximum. On baseline automatic S1 that is **118** heads after `_attainable` at each of 95, 105, 110 and 120 (305, 305, 307 and 307 allowed respectively). Search time can change with the objective and requires measurement.

## 5. Exact predictions at $\eta=1/4$

These are rational calculations on baseline observations. I used the existing probe counts, enumerated small orders for the score comparisons and repriced the Grade 4 witnesses with the baseline library. The solver implementation and bounded optimization runs are follow-up work. Use balanced weights $(1,1,1,1)$ and unit task weights except where indicated.

### Small orders

* **Affine**, manual or automatic, target 4. Both references are 4. Fresh short and full cost 10 and 31, practiced full $43/4$. At $t=10,11,12,31$ the passing counts are $0,1,1,2$ of 6. The chain wins when feasible with $(\Phi,J)=(83/4,111/4)$ at L and $(51/4,79/4)$ at N and O. Full alone at 31 scores $36,32,208$ respectively. Pure compression $(100,10,0,0)$ pays 210 when forced and 100 at 31.
* **Mental Add**, [the three-input probe](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py), target 12. For digit $g$, width $W$, zero carries $Z$, full $f$, references are $(1,10,12,12)$. With $g$, entry attempts are $(9,12,15)$, after $W$ $(7,10,51/4)$, after $Z$ $(7,12,12)$. Open costs are $(7,10,12)$ and $D=29/3$. At $t=15$ three orders pass. The direct $g\to f$ scores $92/3$ at L and $53/3$ at N or O. The chains through $W,Z$ respectively score $521/12,137/3$ at L and $245/12,62/3$ at N or O. Merge.
* **Strict overload reversal.** Set $t=30$ on the same four labels. Eight of 318 orders pass, all fresh attempts at most 21. N and O still choose direct. Hold $\rho=0$, set $c=12$, and vary only $\gamma$. The width chain adds one vertex and two pairs, saving $1/4+9\gamma/4$ in learning. The two scores cross at $\gamma=11/9$ with the vertex tie going direct. At $\gamma=2$ the width chain wins globally with $263/12$ versus direct $71/3$ and the $Z$ chain $80/3$. This gives a strict objective test far below the ceiling.
* **Word**, targets $(1,8)$. Short and full Encode references are 1. Of 24 long occurrences 15 match. Attempts $10,28,67/4$ (short, full, prepared full) give excesses $9,27,63/4$. A unit offer on prepared full gives $63/4$ attempt. Emit and full Decode have references 1 and 8, attempts 2 and 15 with Emit available for Decode. At $t=15,17,28$ the passing counts are $0,0,2$ of 32 full-only, $0,1,4$ of 318 manual, $0,2,10$ of 5552 automatic. With stages available the winning split uses short → full Encode and Emit → full Decode, $(n,r,e,D)=(4,2,2,9)$, scoring $235/4,191/4,191/4$ at L,N,O. It wins at 17 in all settings. At 28 the merged Encode design with Emit → Decode scores $58,48,176$, winning only at L when stages are available. The automatic Decode stage does not win.
* **M5 integrated**, [probe labels and offers](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m5.py), target 5. References for $(a,b',v,m)$ are $(4,4,2,1)$. At 9 the rescue has two passing orders of 318, whole-only and empty offers none. Compression C $(100,10,0,0)$ selects $m\to a\to b'$ with attempts $(9,7,31/4)$, $\Phi=95/4$ at L and $59/4$ at N,O, $J=330$ throughout. Regime A $(10,3,1,30)$ adds $m\to v$ with attempt 3 and $D=17/6$, giving $J=655/4$ at L and $611/4$ at N,O. Reciprocal offers still deadlock at 8. At 10 seven orders pass. Under A at L, $a\to b'$ ties the disjoint pair of chains $a\to b',m\to v$ at $643/4$ and wins by size. At N,O the pair wins at $599/4$ versus $611/4$ direct and $607/4$ with the additional $a\to m$ cover. The latter has four compulsory pairs.
* **S1 diamond**, $t=b_q=1$. Four unit attempts, each $R=1$, force the four covers, five pairs, depth two and six ideals. $D=4$ gives balanced $J=17$ at L and 13 at N,O. An isolated fifth unit doubles the ideals and adds 3 or 2 respectively. The linear extension still fails (H). In [the pair tradeoff](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1_revisions.py), all references are 1 and no premium activates. The saving of 2 buys one shared-ancestry pair and loses against 21 disjoint pairs at every setting.

### Grade 4 with full lower ranks

Use all joint entries, no offers and the [transfer probe's column decoder](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a_transfer.py). $W_j$ denotes the measured column trip cut at $j$. $Q$ is Find a quotient digit and $B$ is Bring down digits in long division, with cuts on minimum fresh work. $G$ is learning saved **before** structure. Each row compares one stage with full alone.

| Head, cut | Entries | $R_a,R_b$ | $u,v,v'$ | O charges for $u,v,v'$ | $G$ at L | $G$ at N | $G$ at O |
|---|---:|---|---|---|---:|---:|---:|
| Add $W_2$ | 108/147 | 11,26 | 13,33,129/4 | 2,119,425/4 | −49/4 | −5/4 | 43/4 |
| Add $W_4$ | 140/147 | 17,26 | 21,33,57/2 | 20,119,85/2 | −33/2 | 1/2 | 113/2 |
| Subtract $W_2$ | 70/107 | 13,34 | 17,48,93/2 | 4,238,425/2 | −31/2 | −5/2 | 43/2 |
| Subtract $W_4$ | 105/107 | 22,34 | 28,48,75/2 | 102,238,119/2 | −35/2 | 9/2 | 153/2 |
| Row $W_2$ | 128/141 | 11,15 | 13,18,63/4 | 2,3,3/4 | −43/4 | 1/4 | 1/4 |
| $Q$ 35 | 213/222 | 12,78 | 23,110,95 | 59,544,289 | −8 | 4 | 196 |
| $Q$ 79 | 217/222 | 27,78 | 47,110,95 | 340,544,289 | −32 | −5 | −85 |
| $B$ 113 | 132/136 | 37,88 | 46,97,379/4 | 153,153,459/4 | −175/4 | −27/4 | −459/4 |

**Why only one Add hit?** On paper $4925671+1487659$, reading right to left, the signatures (last, incoming carry, nonzero digit, outgoing carry, internal digit zero, internal carry zero) are `000100` once, `011100` five times and `111000` once. The first outputs zero with carry, the next five propagate carry on nonfinal columns and the last clears it. Neither internal-zero flag fires here. Only the last signature occurs in paper $W_2$, through nested entries such as $18+18$. The two standalone paper examples alone give zero hits. Six occurrences are fresh, including five repeats of one case. The rule credits earlier mastery only. Thus $7\to6+1/4$ comes entirely from the observed transition keys and residual. The routine 26 accounts for **none** of the small saving. Of the linear split deficit $49/4$, exactly 11 is the extra routine baseline and $5/4$ remains even on excess alone. The zero-carry Add and zero-deficiency Subtract stages save zero at full and cannot justify those direct covers.

### Actual supported designs

Use [verify_s1.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py)'s `witness` on the automatic dictionary. Start with its 89 full labels and rebuild for each listed set of extra stages. In rank, scope-size and ID order take all selected support ancestors, then repeatedly relax the least-ID maximal predecessor of zero marginal at the current head. Validate Hasse, (H), (F) and all budgets afresh. All rows have $D=89714/105$, 35 joins, zero unsupported covers and complete culmination. Depth counts edges. Write $A_4,S_2,S_4$ for Add and Subtract widths, $Q=Q_{35}$ and $B=B_{113}$.

| Extra stages | $n,e,r$ | Depth, forks | Max attempt | $\Phi$ L | $\Phi$ N | $\Phi$ O |
|---|---|---|---:|---:|---:|---:|
| None | 89,111,376 | 7,11 | 110 | 4249/2 | 275 | 3115 |
| $Q,B$ | 91,113,412 | 8,11 | 95 | 8705/4 | 1111/4 | 12135/4 |
| $A_4,S_4,Q$ | 92,114,431 | 8,12 | 97 | 4333/2 | 266 | 2786 |
| $A_4,S_2,S_4,Q$ | 93,115,464 | 9,13 | 97 | 4361/2 | 267 | 2739 |
| $A_4,S_2,S_4,Q,B$ | 94,116,473 | 9,13 | 95 | 8897/4 | 1095/4 | 11415/4 |

At 120 the third row buys 3 vertices and 55 pairs for 329 O units saved. Adding $S_2$ then buys 1 vertex and 33 pairs for 47 more units saved. The actual Subtract path has attempts $17,25,75/2$ and cover savings $3,9$ respectively. Neither cover is budget-necessary. On the fourth row the Add and $Q$ stage covers save $9/2,15$. The fifth row buys the $9/4$ bring-down saving needed at 95.

For the eight single stages in table order, rebuilding each separately against row one changes $r$ by $(32,23,31,4,4,28,28,7)$ and balanced O score by $(89/4,-65/2,21/2,-143/2,19/4,-167,114,491/4)$. Thus even positive local gains can lose. A literal insertion inheriting all full-head successors can invalidate other marginals. For example the Add $W_2$ insertion that way leaves nine unsupported covers. Rebuilding here permits changed orders among incumbents. Keep this distinct from the script's induced-order insertion test.

## 6. Deterministic verification contract for `gpt-6.2-sol`

1. **Core.** In `effort.py` append `routine_share`, `comfort_load`, `overload_slope` to EffortParams with defaults L. Accept only exact int or Fraction, normalize to Fraction, enforce §2 and reject Booleans, floats and invalid signs/ranges. Keep ObjectiveWeights' four coefficients. Share (1)–(2) across whole, scoped, prepared and unified pricing. Cache references per observation and parameter set. Exercise full-only, empty-offer and one-summand identities in all settings. Keep raw learn, step_costs, total_learn_effort, fringe, role, failure and cover diagnostics in capacity units. Add per-head reference, excess and charge and their totals to validation in `dag.py` for acyclic designs. Expose the objective learning total as Phi on results and key coordinate 3. Report raw totals separately.
2. **Search.** In `optimize.py`, `progressive.py`, `cross_rep.py`, `combine.py`, `unified.py` route all cost protocols, both branches of order enumeration, component keys, repertoire bounds, both DP paths, result reconstruction, gluing and Pareto checks through (2) once per head. Keep raw gating and certificate replay. Test priced separation including a changed reference with equal raw head load. In `solver_mip.py` and `_mip_traces.py` implement §4 for both pricing modes, seed cutoffs, independent validation, integer bounds and every tie solve. Verify exact seed, solver and report keys even with zero learning weight.
3. **Adversarial checks.** On every small fixture independently price occurrences and peaks, enumerate all masks omitting each head and every one-bit enlargement. Check (1), unchanged $R$, nonnegative excess, both weak inequalities and equivalence of strict drops. Include §1's two counterexamples, M5's crossing $(8,8,8),(11,2,6)$ with credit 5, ties, changing worst entry, overlapping scopes, misses, literal joint, saturated and reciprocal offers. Check the raw charge at the kink and on either side, $R>c$, absent heads, zero excess, and fractional prices including $\eta=1/4,p=1/2,w=3/2,c=13/3,\rho=1/3,\gamma=5/7$. Test overflow rejection. Pin price inputs independently of admissibility to test otherwise unreachable masks.
4. **Oracles.** Enumerate relations independently of support, compute (3) from raw replays and compare admissible counts, full keys, DP versus affordable permutations, Pareto membership and certificate replay including tampering. Cross table/trace with sparse/lazy closure. Require §5, including the strict reversal and compression controls. At L require baseline rows, canonical optima and infeasibility across the suite. Use Python 3.10, OR-Tools 9.8.3296 and hash seeds 0, 1, 42 for `scripts/verify_{m1,m2,m3,m4a,m4a_auto,m4a_transfer,m4b,m4c,m5,s1_revisions,solver_mip}.py` and the load tests.
5. **S1.** Rerun `scripts/verify_s1.py` with hash seed 0, sorted construction, one worker, solver seed 0. Freeze 90 schemas, 66 requests, 236 inputs, seven units, 315 automatic labels, 7,073 support bits and TARGET_BOUNDS SHA-256 `2fa3a852a41ee7fd8086a6fcbbdd1268098217520d644519c0720389b003e484`. Preserve all 13 regimes and sensitivity controls at L. Repeat the 13 at N,O with identical S1 starting designs, 0.8 cumulative deterministic units and independent 8.0 repeats for each feasible automatic regime. Check automatic threshold 95 and full-only 110 from the same witnesses and lower bounds. Separately seed balanced automatic O with the fifth row at 95 and fourth at 105, 110, 120. Require a validated score at least as good as the supplied seed. Distinguish seed retention from a solver improvement.
6. **Audit.** Reprice every incumbent, seed and insertion with (2)–(3). Require exact closure, all hard bounds, full projection, zero unsupported covers, zero missing or non-preceding culminations. Report $n,e,r,\sum\ell,\sum R,\sum N,\Phi,D,J$, source, bound, gap $(J-\mathrm{LB})/\max(1,|J|)$, primary and full-key proofs, cuts, model size, deterministic time and build/search/validation wall times. Report depth, forks, joins, components, cross-unit edges and seven-unit review. For Units 3–5 show actual scopes, paths, both marginals and budget necessity for all progressions, including the five heads and division alternatives. For absent candidates report best valid one-stage insertion or obstruction. Compare paired runs without imposing stage quotas. A timeout without an incumbent is unknown. No bounded incumbent by itself proves optimality or the realism gate.
