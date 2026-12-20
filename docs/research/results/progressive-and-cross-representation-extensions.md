# Settled Results for Progressive Difficulty and Cross-Representation Preparation

This note consolidates two orthogonal extensions of M1–M3 at baseline `c9e91b0`. M4a assigns graded certifications to one schema. M4b adds diagrammatic views, declared readers, directional conversions and preparation that can be reciprocal or cyclic. Both give exact constructions on the finite effective M1 class with the additional inputs stated below.

*Sources:* [Settled M1–M3](representational-move-slice.md), [E2-progressive-difficulty-and-diagrammatic-context.md](../responses/E2-progressive-difficulty-and-diagrammatic-context.md) (§§2–5).

Both constructions use a strict order on the selected $V$, its full predecessor sets $P_s$ and its Hasse edges $E$. Admissibility requires $L_s(P_s)\le t$ at every vertex and $T(V)\iff\forall q,\ W_q(V)\le b_q$. Minimize $J_\omega=\omega_V n+\omega_E e+\omega_L L+\omega_D D$ with
$$
(n,e,r,L,D)=(|V|,|E|,\sum_s |P_s|,\sum_s L_s(P_s),\sum_q\alpha_q D_q(V)).
$$
Break ties by $(n,e,r,L,D,\operatorname{ids}(V),\operatorname{ids}(E))$ with sorted indices and ordered cover pairs from the fixed enumeration.

## 1. Progressive difficulty within one schema (M4a)

- **Scoped certifications.** For each canonical schema $h$ with successful entries $X_h$, supply a finite family $\mathcal D_h$ of distinct nonempty decidable context classes including $X_h$. Classes may overlap. A trace-derived class must resolve replay variability. The vertices and execution projections are
  $$
  \mathcal H_{\mathrm{prog}}=\{(h,C):h\in H,\ C\in\mathcal D_h\},\qquad U_h(M)=\bigcup_{(h,C)\in M} C,\qquad \sigma(M)=\{h:U_h(M)\ne\varnothing\}.
  $$
  At entries in $U_h(M)$, $h$ has full M1 frame automaticity, including on nested calls. Coverage is downward under inclusion and leaves the certification set unchanged. Successful autonomous outer attempts require coverage. Only the full scope permits autonomous guard misses. Each retrieved competitor counts once in $(\operatorname{cueclass}(h)\cap\sigma(M))\setminus\{h\}$, so there is no self-fan. Switches compare schemas.
- **Trace-site transfer.** Outside coverage, mask only practiced direct fact, edit and test events and eligible private holdings. Event keys match schema, tool, tree site including branch arm, primitive, operands and result. A private lifetime must fit within one iteration without crossing another loop boundary, child call or paper transfer. Its key also matches the storage declaration, acquisition and release sites, stored values and nonempty ordered action keys. With $K(\pi)$ the eligible keys of the root frame alone, put
  $$
  R_h(C)=\bigcup_{z\in C}\ \bigcap_{\pi\in\Pi_h(z)}K(\pi).
  $$
  A key must occur on every successful replay of some practiced entry. Take the union over eligible certifications and count each occurrence once. Uncovered frames still pay for loop coordination, unmatched branch work and inter-iteration holdings. Shared load, paper actions, matching, transitions and switches remain charged. The peak falls iff every former peak loses a counted holding.
- **Directional focal certification credit.** For $s=(h,C)\notin M$, price descendants with all of $M$ and the root with $N_s(M)=\{(h,B)\in M:B\subsetneq C\}$. Suppress fan and set $L_s(M)=\max_{z\in C}\min_{\pi\in\Pi_h(z)}A_s(\pi,M)$ using those masks. Open solving instead uses all of $M$ in every frame, with M1's accepted-route minima, worst cost and mean. The full-scope-only dictionary recovers M1.

- **Theorem 1 (frontier and KST agreement).** Enlarging $M$ can only enlarge eligible masks. Antitonicity survives the trace peak and the fixed replay and entry extrema. The least enabling ideal $P_s$ therefore suffices for the frontier test $L_s(P_s)\le t$, with M2's exact preservation. On attainable $V$, the native family is accessible and union-closed. It equals the ideals of a unique compulsory order iff it is intersection-closed, equivalently iff every skill has a unique minimal attainable preparation clause.
- **Theorem 2 (strict help and components).** If adding $x$ strictly lowers $L_s$, then $\rho(x)<\rho(s)$ for the lexicographic order $\rho(h,C)=(\operatorname{rank}(h),|C|)$. Nested calls descend in rank and focal credit comes only from proper subscopes. A chain sorted by $(\rho,\mathrm{id})$ attains every $l_s(B)=L_s(B\setminus\{s\})$ and $|B|-1$ covers simultaneously in a block $B$. Unrestricted focal credit from broader scopes can make help reciprocal. In the affine probe the broad level would lower the narrow cost from 10 to 4 while the narrow lowers the broad from 31 to 12. Either first step misses its individual minimum.

**Exact constructor.** Index certifications by schema, scope size and sorted context indices. Cache prompted costs on proper same-schema subscopes and all scopes of nonroot replay labels. Cache task rows on all scopes of schemas sharing a cue with any frame in accepted traces. Use M3's passing-row propagation, required/allowed branching and strict incumbent bounds. A repertoire $V$ passes iff $T(V)$ and every $l_s(V)\le t$. Minimize over partitions into blocks with every $l_s(B)\le t$ using block charge $\omega_E(|B|-1)+\omega_L\sum_{s\in B}l_s(B)$. M3's helper-component splitting, forced contractions and oriented-tree reconstruction apply with the new supports and $\rho$. Replayable exhaustion certifies infeasibility. Deletion dominance still requires equal surviving predecessor prices after removal, terminal feasibility and weakly better means.

- **Theorem 3 (split versus merge).** Let $a=(h,C_1)$ and $b'=(h,C_2)$ with $C_1\subsetneq C_2$. On an attainable background $P$ omitting both, let $u=L_a(P)$, $v=L_{b'}(P)$, $v'=L_{b'}(P\cup\{a\})$ and $\delta=v-v'$. Local feasibility rescue is exactly $\max(u,v')\le t<v$. Insert $a$ immediately below $b'$ with predecessor set $P$, inheriting the successors of $b'$. If both orders pass and other surviving step costs agree, terminal prices agree and the split adds one vertex and one cover. It strictly wins iff
  $$
  \omega_L\delta>\omega_V+\omega_E+\omega_L u.
  $$
  Merging wins under the reverse inequality and on equality by the vertex-count tie-break. Thus at $\omega_L=0$ a feasible merge is automatic in this comparison. For a redesign adding only $a$, replace $\delta$ by total savings on surviving steps, price $a$ at its new predecessors and charge the net cover change. Globally, for dictionary $Y$, minimize $\max_{s\in V}l_s(V)$ over $V\subseteq Y$ satisfying $T(V)$, with empty maximum zero and empty minimum infinity. Rescue holds exactly when the enlarged dictionary's minimum is at most $t$ and the whole-scope minimum exceeds $t$. Compare full optimal keys with and without $a$ for global selection. Compulsory progression requires ruling out feasible histories reaching $b'$ without $a$.
- **Proposition (helper equivalence).** Under a label bijection matching the restricted level to a callable helper and the broader level to its caller, equality of all readiness and per-input feasibility tests at positive rational thresholds is equivalent to equality of the $L_s(M)$ and $d_x(M)$ tables. Equal tables transport native states, admissibility and objectives, and the selected graph under transported indices. A sufficient trace test preserves masked work, peaks and overheads, plus open legality and price including fan. Count the helper's own assessment, coverage and new overheads. An existing helper with no call in any focal replay cannot reproduce a strict prompted saving under M1.

*Sources:* [M4a-progressive-difficulty.md](../responses/M4a-progressive-difficulty.md) (§§1–3), [E2 progressive difficulty and graded context classes](../responses/E2-progressive-difficulty-and-diagrammatic-context.md#4-progressive-difficulty-and-graded-context-classes).

## 2. Diagrammatic reasoning and cross-representation preparation (M4b)

- **Views and readers.** A tagged format $r$ supplies a decoder, a computable visible projection $p_r$ including the query address, and finite bounded reader operations. A view-only policy, including guards, cues from the prompt and history observations, uses visible data and its own prior actions. Check answers against the original subject even for lossy displays. Price locate, trace, align, compare, construct and update actions using M1 events and explicit storage lifetimes. A partial-diagram inference must hold in every compatible realization, a case split must cover them, and updates must preserve the possibilities warranted by the premises.
- **Proposition 1 (fibre soundness and computational separation).** Let $Y_x$ be the canonical represented answers satisfying the decoded target relation on source $x$. A deterministic view-only answer exists on the finite profile $X_q$ iff
  $$
  \forall a\in p_r(X_q),\qquad \bigcap_{x\in X_q:\ p_r(x)=a}Y_x\ne\varnothing.
  $$
  For singleton answer sets this is pairwise agreement. For relational tasks the sets $\{1,2\},\{2,3\},\{1,3\}$ intersect pairwise and fail the universal test. The intersection gives informational sufficiency. To enforce a uniform executable policy, compile one prompt per visible value, sum its masses and conjoin the fibre's answer checks. A witness must satisfy the grammar and budgets. Informationally equivalent views can expose different task-relevant relations or augment an existing representation, with different reader costs and optimal DAGs. A conversion preserves its declared invariant on its guarded domain and meets the destination normal form. The reverse direction has its own production, guard, cue and reader plan. It can cost differently or fail on a finer invariant such as history.
- **Prompted preparation.** Supply records $(B,g,\delta)$ for $v$, with nonempty background $B\subseteq H\setminus\{v\}$, paired observations $g$ checked to agree under maps to a common invariant, and rational $\delta\ge0$. For $v\notin M$, take
  $$
  \begin{aligned}
  d_v(M)&=\max(\{0\}\cup\{\delta:(B,g,\delta)\in\mathcal P_v,\ B\subseteq M\}),\\
  A_v^p(\pi,M)&=\max\{A(\pi,M\cup\{v\}),A(\pi,M)-d_v(M)\},\\
  L_v(M)&=\max_{z\in X_v}\min_{\pi\in\Pi_v(z)} A_v^p(\pi,M).
  \end{aligned}
  $$
  Combined offers require a record for the combined background. The same-trace counterfactual floor caps the saving at full root automaticity, including the actual private peak reduction. Nested work and M1 overheads remain priced. Open solving uses M1 legality and $A+G$ independently of the records. Executed conversions are priced frames, and bare symbolic execution stays diagram-free.

- **Theorem 1 (frontiers, preservation and KST).** Offers are nondecreasing in mastery and both arguments of the floor maximum are antitone. Fixed replay legality then gives antitone $L_v$, so M2's predecessor tests, preservation and exact KST agreement criterion all hold, even with cyclic help.
- **Theorem 2 (acyclic lift).** An edge $u\to_{\mathrm{help}}v$ means adding $u$ strictly lowers $L_v$ at some background omitting both. Incoming neighbors determine the entire learning table. On a block $C$ with acyclic induced help, let $\eta(s)$ be the longest directed path length ending at $s$. Chaining by $(\eta,\mathrm{id})$ attains all $l_s(C)=L_s(C\setminus\{s\})$ and $|C|-1$ covers. With globally acyclic help, M3 applies using help supports and help height.
- **Theorem 3 (reciprocal boundary and generalized component lemma).** Reciprocal help can make $\sum_s l_s(C)$ unattainable. Even when all $l_s(C)\le t$, a mutual-bootstrap deadlock can leave no affordable first step. In any feasible component, a linear extension puts a superset of each predecessor set before its vertex, so the resulting chain costs weakly less and uses $|C|-1$ covers. Let $L^*(C)$ be the minimum learning sum of a permutation with every step affordable. The exact component charge is
  $$
  c^*(C)=\omega_E(|C|-1)+\omega_L L^*(C)
  $$
  for feasible $C$, and $+\infty$ for infeasible $C$ even at zero learning weight. Acyclic blocks recover the individual-minimum sum when all steps pass.

**Exact constructor.** Cache $L_s$ on nonroot replay labels and record backgrounds, and compare masks differing by one bit to obtain strict help supports. Task supports remain M3's cue supports. Use passing-row propagation and the M3 lower bound from required labels' $l_s(U)$ and compatible target row means. Check $T(V)$ and $F(V)<\infty$ at each complete repertoire, where the Held–Karp subset DP uses
$$
F(\varnothing)=0,\qquad F(S)=\min_{\substack{s\in S\\L_s(S\setminus\{s\})\le t}}\bigl[F(S\setminus\{s\})+L_s(S\setminus\{s\})\bigr].
$$
The empty minimum is infinite. Splitting at the last step gives $F(C)=L^*(C)$ in $O(m2^m)$ learning evaluations and $O(2^m)$ entries for $m=|C|$. Store minimizing last steps for a witnessing chain and use the acyclic formula when available.

At fixed $V$, minimize $\sum_C c^*(C)$ over feasible partitions, splitting along undirected help components and contracting pairs forced together by $l_s(V\setminus\{x\})>t$ for $x\ne s$. Keep minimum-charge partitions with fewest covers. Enumerate oriented trees on each retained block with every $L_s(P_s)\le t$ and, when $\omega_L>0$, $\sum_s L_s(P_s)=F(C)$. Minimize $(r,L,\mathrm{ids}(E))$ locally and merge the keys across blocks and repertoires using M3's tie rule. This reconstructs the exact optimum even on cyclic help blocks. The DP bound covers the inner learning problem. Partition and tree enumeration still require exponential search in general.

Reprice the winning DAG and validate its covers, predecessor tests and terminal minima. An infeasible run returns a replayable exhausted repertoire tree with failed mask, task or step tests. For an unreachable leaf, supply the subset table or reachable masks containing $\varnothing$, closed under affordable additions within $V$ and excluding $V$.

*Sources:* [M4b-diagrammatic-and-cross-representation-preparation.md](../responses/M4b-diagrammatic-and-cross-representation-preparation.md) (§§1–4), [E2 diagrammatic reasoning and cross-representation preparation](../responses/E2-progressive-difficulty-and-diagrammatic-context.md#3-diagrammatic-reasoning-and-cross-representation-preparation), [Preservation and prerequisites](preservation-and-prerequisites.md) (§1).

Both extensions retain fixed finite profiles, bounded legal replays and the M3 nonnegative objective weights. Context classes, reader access, event prices and preparation offers are supplied inputs. Checked invariants establish alignment. The guarantees concern priced readiness and execution on the supplied profiles. Human acquisition, numerical transfer calibration and unseen-input performance remain open. [Modeling boundaries](modeling-boundaries.md) (§§1–2), [E2 scope](../responses/E2-progressive-difficulty-and-diagrammatic-context.md#1-scope).

## 3. Executable prototype and verification

The exact rational prototypes are [progressive.py](../../../src/mastery_dag/progressive.py) and [cross_rep.py](../../../src/mastery_dag/cross_rep.py). Balanced weights are $(1,1,1,1)$. Metrics below use M3's $(n,e,r,L,D)$.

| Probe | Verified results |
| --- | --- |
| Affine update | Fresh costs 10 and 31 become 4 and 12 on narrow and long entries after narrow practice. Open cost with the full level is 4. Cue mismatch leaves the long cost at 27. At $t=12$, whole-only is infeasible and the split scores 29. At $t=31$, balanced split and merge score 29 and 36. Compression $(100,10,0,0)$ merges at 100 versus 210 for the chain. |
| Add width and carries | `12 + 26`, `47 + 86`, `312 + 126` have shared peaks $(1,2,2)$. Given AddDigit, prompted costs are $(9,12,15)$. Width-at-most-two certification gives $(7,10,15)$ and zero-carry certification gives $(7,12,12)$. Full Add and AddDigit give $(W_q,D_q)=(12,29/3)$. |
| Word Encode | Long expansion costs 15 from 28. At $t=15,28$, exhaustive search gives 20 and 238 admissible pairs out of 318 graded subset–order pairs. Both optima use the Encode progression and Emit $\to$ Decode, with $(4,2,2,42,9)$ and $J=57$. Whole-only is infeasible at 15 and scores 58 at 28. At 15 the nine ideals equal the native states. At 28 all 16 subsets are native. |
| Permutation Wiring and Cycle | Balanced singleton scores (Wiring, Cycle) are $(15,20)$ for inversion and $(18,11)$ for fixed point. Conversion learning costs are 16 for Wiring $\to$ Cycle and 13 in reverse, both open cost 7. A count-only fibre fails endpoint and inversion recovery. |
| Reciprocal readers | Fully helped prices $(7,8)$ pass at $t=8$ and neither fresh price $(10,12)$ passes. At $t=12$ the DP entries are $(0,10,12,18)$ for empty, Wiring, Cycle and both. The two chains and antichain score $(32,33,35)$, selecting Wiring $\to$ Cycle with $(2,1,1,18,11)$. |
| Fraction bridge | Model costs 13 and lowers Symbolic from 22 to 4. At $t=13$ this rescues feasibility. At $t=13,22$ balanced Model $\to$ Symbolic has $(2,1,1,17,3)$ and $J=23$. At $t=22$ compression $(1,0,0,0)$ selects Symbolic alone with $(1,0,0,22,2)$ and $J=1$. Accepted bare routes remain symbolic, with open cost 1 alone and $3/2$ with Model due to fan. |

- [verify_m4a.py](../../../scripts/verify_m4a.py) matched exhaustive optima and checked scoped fan, frontier agreement and infeasibility certificates.
- [verify_m4b.py](../../../scripts/verify_m4b.py) passed 1,825 checks, including fibre conflicts, reciprocal DP, cyclic three-skill tree reconstruction and replayed certificates.
- Full scopes and empty preparation reproduced the checked Word M1–M3 results. The M1, M2 and M3 suites passed with zero regressions. [verify_m1.py](../../../scripts/verify_m1.py), [verify_m2.py](../../../scripts/verify_m2.py), [verify_m3.py](../../../scripts/verify_m3.py).

*Sources:* [M4a verification contract](../responses/M4a-progressive-difficulty.md) (§4), [M4b verification contract](../responses/M4b-diagrammatic-and-cross-representation-preparation.md) (§5).

## 4. Remaining generalization questions

- **Interacting theories.** Determine the joint construction when shared helpers, cue competition or bridge routes couple the theories, including visual augmentation by a convert-to-view move followed by a declared read.
- **Composed completion theorem.** State one input class and prove the M1–M4 construction, preservation, optimality and scope guarantees together, including the interaction between scoped mastery and cross-representation preparation.

*Sources:* [M4 extensions brief](../open/M4-extensions-and-generalization.md), [Completion standard](../completion.md).
