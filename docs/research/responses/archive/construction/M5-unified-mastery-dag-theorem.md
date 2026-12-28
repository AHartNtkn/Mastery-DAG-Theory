# M5. A unified mastery DAG theorem

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · baseline [`9ed16f0`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/9ed16f0) · [Charter](../../../charter.md) · [Completion standard](../../../completion.md)

The output is a labeled Hasse DAG or a checkable proof that no repertoire and compulsory order meet the budgets. The central distinction is
between **execution coverage**, **evidence of certification** and **credit for learning**. A broad skill can execute a narrow task without
supplying the narrow certificate required by a preparation record.

## 1. One input and two effort queries

Use [M1–M3](results/representational-move-slice.md), [M4a–b](results/progressive-and-cross-representation-extensions.md) and [M4c §1](M4c-combining-interacting-theories.md#1-amalgamating-specifications). Fix
$$
\mathcal U=(\mathcal S,\mathcal D,\mathcal P,\theta,t,b,\omega,\alpha),\qquad
\mathcal S=(\mathcal T,\mathcal R,\mathcal Q)=\bigoplus_{j=1}^m \mathcal S_j\quad\text{along }\Phi,\quad 1\le m<\infty .
$$

**Amalgamation.** Take tagged copies, add bridge declarations, laws and optional moves, close typed identifications and union productions at
each interface retaining their bounds. Keep task occurrences distinct. Require agreement after transport on carriers, equality, domains,
interpretations, syntax, decoding, normal forms, access, effects, event kinds and contracts, with a joint model of all laws. Identified cues
merge competitor classes. Collect local and bridge offers in the single final $\mathcal P=(\mathcal P_s)_{s\in\mathcal H_{\rm uni}}$ below. Fix
their intended scopes on joint observations. Union and congruence closure with fixed global data give the same declarations up to renaming in
any grouping.

Use a finite bounded typed grammar, terminating checked primitives, effective equality and finite choices, computable loop caps, bounded outer
and nested attempts, type-correct outer transitions and a common natural interface rank strictly decreasing on nested calls. Require decidable
reached checks and M1 storage and replay rules. A miss consumes an attempt and leaves the problem unchanged. Choices can vary with state, tool
and history. Each task specifies a represented goal, formats, canonical answer test, decoded relation, tool, cap and finite nonempty profile
$X_q$ with positive rational masses $\mu_q$ summing to one. Carriers may be infinite. Use common M1 rational prices
$\theta=(f,p,r,i,w,d_W,d_R,k,c,s,\lambda)$ positive except that switch and fan may be zero, positive rational $t,b_q,\alpha_q$ and nonzero
$\omega\in\mathbb Q_{\ge0}^4$.

**Views.** Declare visible projections including query addresses and bounded readers. View-only decisions, including guards and history
observations, factor through visible information and prior reader actions. A directional conversion must preserve its specified invariant on its
guard and produce destination normal form. Require separate warrants for reverse moves. Charge construction, storage and reading. Check answers
against the original subject. Inferences on partial views must hold in every compatible realization, splits cover them and updates preserve
warranted possibilities.

**Fibre lemma.** For canonical acceptable answer sets $Y_x$ a deterministic visible answer table on a finite domain exists iff
$\bigcap_{x:p(x)=u}Y_x\ne\varnothing$ for every attained $u$, using $p=p_r\circ c_r$ on a guarded conversion domain. Necessity follows by
constancy on fibres. Choosing one common answer per fibre suffices. For uniform view-only execution compile one prompt per fibre, sum masses and
conjoin checks. Expose only this compiled prompt to the policy. This enforces a common answer even when per-source minimization could choose
incompatible witnesses. The grammar must still realize the policy within budget. Information alone gives no cost bound.

**Derivation.** Enumerate M1 trees after transport. Identity is ordered typed structural equality modulo binder positions, retaining interfaces,
contracts, guards, cues, literals, traversal, storage and primitive declarations. Display names, runtime arguments, run lengths, choices and
prices play no part. Equal functions can have different trees. Explore all tasks with all choices enabled. Keep $H=\mathcal H(\mathcal S)$, the
schemas succeeding somewhere, including helpers on incomplete routes. Restrict to $H$ and collect successful entries $X_h$, successful isolated
replays $\Pi_h(z)$ and task traces afresh. A new caller can change even a shared helper's hardest entry. Rank induction bounds nested
exploration, caps bound each frame and outer list, and profiles and branching are finite. Replay choices are fixed independently of mastery.
Global semantic consistency on infinite carriers is an input hypothesis, potentially requiring proof. Invalid specifications are errors.

**Scoped skills.** Supply finite decidable context dictionaries $\mathcal D=(\mathcal D_h)_{h\in H}$ with distinct nonempty extensions in $X_h$,
including $X_h$. Resolve any replay variability in the predicates. Order skills by canonical schema enumeration, then scope size and sorted
exploration indices. Put
$$
\mathcal H_{\rm uni}=\{(h,C):h\in H,\ C\in\mathcal D_h\},\quad
U_h(M)=\bigcup_{(h,C)\in M} C,\quad \sigma(M)=\{h:U_h(M)\ne\varnothing\}.
$$
$M\subseteq\mathcal H_{\rm uni}$ records exactly the certifications earned. For a frame of $h$ given mask $M$, downward coverage $z\in U_h(M)$
masks its own direct work and private load. For an uncovered success mask only occurrences matching keys in the union over held levels of
$$
R_h(C)=\bigcup_{z\in C}\ \bigcap_{\pi\in\Pi_h(z)} K(\pi).
$$
Use [M4a §1](M4a-progressive-difficulty.md) root-only keys. Noncoordination fact, edit and test keys match schema, tool, tree site including
arm, primitive, represented operands and result. A transferable private lifetime must fit inside one iteration without crossing a loop boundary,
child call or paper transfer. Match schema, tool, storage declaration, acquisition and release sites, value sequence and nonempty ordered
iteration action keys. Repeated matches each save once. Loop coordination stays charged outside coverage. Only full certification masks a miss,
which otherwise pays in full. Nested requests may be deliberate. Exhaustion cannot solve a task.

With $p_j$ the direct event price ($f,p,r,i$ for facts, edits, tests and iterations) and $B_\xi,H_\xi$ the shared and residual private internal
counts, set
$$
A(\pi,M)=\sum_{j\ {\rm unmasked}}p_j+w\max_\xi(B_\xi+H_\xi)
+d_W W+d_R R+kN+cJ+sS .
$$
Count suspended work and holdings at transfers. Mental work forbids paper. $W,R,N,J,S$ count paper writes, reads, attempts, adjacent pairs
within attempt lists and schema switches in those pairs respectively.

**Open solving.** On traces accepted for $x\in X_q$ require coverage at every successful outer attempt and the actual full certificate for outer
misses. Price every frame by $M$. With $\min\varnothing=\infty$, take
$$
\begin{aligned}
d_{qx}(M)&=\min_{\pi\ {\rm legal}}\left[A(\pi,M)+
\lambda\sum_{v\in\pi}|(\operatorname{cueclass}(h_v)\cap\sigma(M))\setminus\{h_v\}|\right],\\
E_\theta^{\rm solve}(q\mid M)&=(W_q(M),D_q(M))=\left(\max_x d_{qx}(M),\sum_x\mu_q(x)d_{qx}(M)\right).
\end{aligned}
$$
Fan counts distinct competing schemas before guard screening, including at nested attempts. There is zero self-fan. Coverage expands with
mastery but fan can raise either coordinate.

**Prompted learning.** For $s=(h,C)\notin M$ each record $(B,g,\delta)\in\mathcal P_s$ in the finite family has
$\varnothing\ne B\subseteq\mathcal H_{\rm uni}\setminus\{s\}$, nonempty paired observations $g$ checked for equality under maps to a common
invariant, and supplied $\delta\in\mathbb Q_{\ge0}$. Test literal background membership. Joint credit needs its own record. For
$z\in C,\ \pi\in\Pi_h(z)$ let $A_s(\pi,M)$ use $M$ on descendants and only $N_s(M)=\{(h,B)\in M:B\subsetneq C\}$ on the root. Suppress fan.
$$
\begin{aligned}
d_s(M)&=\max(\{0\}\cup\{\delta:(B,g,\delta)\in\mathcal P_s,\ B\subseteq M\}),\\
A_s^{\rm uni}(\pi,M)&=\max\{A(\pi,M\cup\{s\}),\ A_s(\pi,M)-d_s(M)\},\\
L_s(M)&=\max_{z\in C}\min_{\pi\in\Pi_h(z)}A_s^{\rm uni}(\pi,M).
\end{aligned}
$$

**Interaction lemma.** The first argument of the trace maximum prices full root automaticity on the **same replay**. Indeed
$z\in C\subseteq U_h(M\cup\{s\})$ and strict descent excludes $h$ below the root. Even if broader certifications were screened out at the focal
frame, the counterfactual can mask only its remaining direct work and private load. Descendants retain $M$, and shared load, paper, matches,
transitions and switches remain. Thus the floor is at most $A_s$ and at least $k$. The peak must be recomputed since it falls exactly when every
former peak loses a counted holding. Apply the cap before minimizing replays.

For $M\subseteq M'$ omitting $s$, eligible masks only grow, also under $N_s$. Event and instantaneous load prices weakly fall, as do both trace
work terms. Offers weakly grow. Both arguments of the maximum are antitone, hence so are the maximum and fixed replay and entry extrema. No step
invokes another learning price recursively. Reciprocal or cross-scope offers cause no exception. Open legality and prices nowhere read
$\mathcal P$, proving exact invariance at fixed $M$. Empty offers recover M4a by the floor inequality. With full levels alone $N_s=\varnothing$,
so the unprepared root is fresh and all other frames use M1. This gives M4b on M4c's amalgam, and M1–M3 when offers too are empty.

## 2. Unified End-to-End Completion Theorem

For a strict partial order on $V\subseteq\mathcal H_{\rm uni}$ write $P_s=\{u:u\prec s\}$ and $E=\operatorname{cov}(\prec)$. A prerequisite is
compulsory earlier mastery, a cover a direct requirement. Neither calls nor help dictate covers.
$$
T(V)\iff\forall q,\ W_q(V)\le b_q,\qquad
\mathcal F_{\rm uni}(\mathcal U)=\{(V,E):\ \prec\text{ as above},\ T(V),\ \forall s\in V,\ L_s(P_s)\le t\}.
$$
For $G=(V,E)$ set $(n,e,r,L,D)=(|V|,|E|,\sum_s|P_s|,\sum_sL_s(P_s),\sum_q\alpha_qD_q(V))$. Minimize
$$
J_\omega(G)=\omega_V n+\omega_E e+\omega_L L+\omega_D D
$$
then $(n,e,r,L,D,\operatorname{ids}(V),\operatorname{ids}(E))$ lexicographically, using sorted indices and sorted directed index pairs.

**Theorem.** On every §1 input the unified exact constructor below terminates. It certifies emptiness of $\mathcal F_{\rm uni}$ or returns its
unique minimum full key and labeled DAG. This representation guarantees affordable progress on every permitted history and correct terminal
solutions within every worst bound. It preserves exactly the compulsory structure described in A, is Pareto efficient as in B and composes
additively under D's independence test. The guarantee is relative to the stated inputs and limits in E.

### A. Representation and attainable preparation

**Proof.** At an ideal (down-set) $M$ permit $s\in V\setminus M$ iff $P_s\subseteq M$. The least enabling ideal is $P_s$, so the interaction
lemma makes its price the exact worst on that frontier. Frontier additions preserve ideals, and a linear extension of any ideal reaches it. A
least remaining element in a linear extension can always advance until $V$, giving exactly $n$ steps from empty. The distributive ideal lattice
has precisely the principal ideals as join-irreducibles since every ideal is their union and each principal ideal needs its generator. Thus
finite Birkhoff duality recovers the order by inclusion. On labeled states $x\prec y$ iff $x\ne y$ and every ideal containing $y$ contains $x$.
Each cover must be an edge in any presentation of its closure and covers suffice by finite descent. This proves Hasse uniqueness.

Relative to $\mathcal U$, labels and closure recover all states, frontiers and prices there, terminal input minima, worsts, means and
admissibility. They identify presentations with equal closure and learning histories ending at the same set. They need encode neither individual
applications nor tied route choices. Terminal bounds impose no intermediate target test. A permitted frontier can omit affordable skills.

On attainable $V$ let $\mathcal K|_V$ consist of subsets reached from empty by affordable single additions. It is accessible by last steps and
union-closed by appending another history skipping repeats, using antitonicity. Every admissible ideal is native. A preparation clause for $s$
is a minimal attainable set omitting $s$ enabling it. An attainable background omitting $s$ enables it iff it contains a clause, by finiteness
and antitonicity. Each native set containing $s$ contains a clause by its history. Two distinct clauses with $s$ adjoined have unattainable
intersection since it contains $s$ but no clause for it. Conversely unique clauses force all their members before each skill in every complete
history, hence generate an acyclic order. All native sets are ideals of it and every ideal can be built in order by the clause test. Thus in
knowledge space theory (KST) terms, this learning space is intersection-closed iff each skill has a unique clause iff the space equals
the ideals of a unique compulsory order, even with cyclic help ([M2 §§2–4](M2-skills-prerequisites-and-dag.md)).

### B. Why this criterion

Hard bounds preserve correctness and readiness. $n$ counts certifications, $e$ counts direct instructions, and $r$ counts compulsory pairs on
size ties. Adding a new compulsory pair $x\prec y$ increases $r$ and loses the former principal ideal of $y$. A chain on four skills uses three covers
against four in the complete two-by-two order. $L$ sums frontier guarantees possibly attained on different histories. $D$ values repeated use, allowing
several views or shortcuts despite extra learning. A feasible change strictly wins on score iff
$-\omega_D\Delta D>\omega_V\Delta n+\omega_E\Delta e+\omega_L\Delta L$. For optional routes subtract the new per-input minimum of visual and
direct prices from the old minimum, including fan on both new alternatives. Test worst bounds separately. A maximal skill whose omission still
passes targets is non-blocking since no surviving predecessor set changes. At $\omega_D=0$ it loses at latest on $n$.

With $p=|\mathcal H_{\rm uni}|$, $(p^2+1,1,0,0)$ implements lexicographic size since $e\le p^2$. Pure learning $(0,0,1,0)$ minimizes the
guaranteed learning sum, attaining $F(V)$ at fixed feasible $V$ by C. [M3 §1](M3-optimality-and-construction.md)'s prefix length relative to the
dictionary is $\ell(p+1)+\ell(p^2+1)+n\ell(p)+2e\ell(n)$ with $\ell(x)=\lceil\log_2\max(1,x)\rceil$. Headers determine the index list lengths.
It agrees on covers at fixed size but can trade vertices for bits (M3's six isolated skills save three bits over five with one cover) and
ignores both effort queries. Exchange rates make those tradeoffs explicit. Domination in $(n,e,r,L,(D_q)_q)$ strictly improves the score or the
numeric tie since $\alpha_q>0$. Thus selection is Pareto efficient in these coordinates, also in $(n,e,L,D)$ for strictly positive weights.

### C. Unified exact constructor and proof of global optimality

**Compile.** Cache $L_s$ over $A_s^0$, the proper same-schema subscopes, all scopes of nonroot schemas in the focal replays and all record
background members for $s$. These exhaust the possible effects by §1. In $G_{\rm help}$ draw $u\to_{\rm help}s$ for $u\ne s$ iff some mask $M$
omitting both has $L_s(M\cup\{u\})<L_s(M)$. Compare every single-bit toggle in that cache. Outside the incoming set $A_s^+$ every toggle is
equality by antitonicity, hence $L_s(M)=L_s(M\cap A_s^+)$ by successive toggles. Cache task rows on $B_q$, all scopes of schemas sharing a cue
with any frame on an accepted trace, including misses and nested frames. Each frame shares its own cue, so this projection preserves legality,
masks, fan and every minimum.

**Reachability.** Write $l_s(C)=L_s(C\setminus\{s\})$ for $s\in C$. Use Held–Karp subset DP
$$
F(\varnothing)=0,\qquad
F(C)=\min_{s\in C:\ l_s(C)\le t}\big[F(C\setminus\{s\})+l_s(C)\big].
$$
Splitting off the last step proves this is minimum affordable permutation cost, infinite exactly for unreachable sets. Store minimizing last
steps. For acyclic induced help, topological order with identity ties includes every in-block incoming help neighbor and attains all $l_s(C)$ by
localization. Use their sum if all pass, infinity otherwise. With cycles use the DP even when every individual minimum passes.

**Outer search.** Start with required $I=\varnothing$ and allowed $U=\mathcal H_{\rm uni}$. For each task in increasing support size retain rows
$R_q$ between $I\cap B_q$ and $U\cap B_q$ passing its worst bound. Force their intersection and exclude support bits outside their union,
repeating to stability. Close conflicts, empty row families and branches having $s\in I$ with $l_s(U)>t$. Branch absent then present on the
first undecided index. No feasible completion can violate these tests. Prune on score only when the following bound strictly exceeds the incumbent.
$$
\omega_V|I|+\omega_L\sum_{s\in I}l_s(U)+\omega_D\sum_q\alpha_q\min_{R\in R_q}D_q(R).
$$
Each term bounds its contribution by inclusion, antitonicity or projection, and edge cost is nonnegative. At $I=U=V$ require exactly $T(V)$ and
$F(V)<\infty$. A feasible order supplies a linear extension by A, and a witnessing permutation supplies a feasible chain. For infeasibility
replay the entire branching tree from the root, recomputing projections and closure reasons. No incumbent cuts occur. At deadlocks check the DP
or a family containing empty, closed under all affordable additions within $V$ and excluding $V$. Induction on histories proves exclusion.
Reachable masks always supply such a witness.

**Inner search.** At fixed passing $V$, any weak Hasse component $C$ needs at least $|C|-1$ covers. Chaining a linear extension keeps all
predecessors and weakly lowers every learning price. Conversely an optimal affordable permutation as a chain realizes both bounds. Hence the
exact block charge is $c^*(C)=\omega_E(|C|-1)+\omega_L F(C)$, infinite for unreachable blocks even at zero learning weight. Components
have no cross predecessors and disjoint block chains realize the sum. Thus the inner minimum is
$\min_{\mathcal C\text{ partitions }V}\sum_{C\in\mathcal C}c^*(C)$, allowing the empty partition. Break ties first by total covers.
Every selected component must then be a tree since any extra edge loses to a block chain on score or on covers.
This proves the generalized component lemma for unified costs.

Split disconnected induced undirected help blocks by chaining the corresponding subsequences of a linear extension separately. Localization
keeps all relevant predecessors, so learning cannot rise and covers strictly fall. Search each undirected component independently. Contract
pairs $x\ne s$ with $l_s(V\setminus\{x\})>t$ into partition atoms since every feasible order needs $x\prec s$ by antitonicity. Keep vertices
distinct within atoms. Assign successive atoms to an existing or new block. Keep all connected feasible partitions tied on charge and covers.
With $j$ vertices placed in $d$ blocks, $j-d$ bounds final covers below, and the component sum of $l_s(V)$ bounds learning below. Cut only
strictly worse bounds.

For each retained block enumerate undirected labeled trees and all orientations. These are Hasse graphs since there is no alternative path along
an edge. Compute closure, check forced pairs and all step budgets, and require learning sum $F(C)$ when $\omega_L>0$. In acyclic blocks this
means individual minima. In cyclic blocks test the sum itself. A witnessing chain always passes. Minimize $(r,L,\operatorname{ids}(E))$ locally.
Numbers add and merging a common disjoint sorted list preserves the first difference at fixed lengths. Thus merging local winners and comparing
full keys over partitions and repertoires is exact. Recompute closure, covers, step prices, terminal minima and key on the winner. Enumeration
breaks symmetry only among primary ties.

**Redundancy.** If $U=V\setminus\{v\}$ passes targets with no mean higher and $L_s(P_s\cap U)=L_s(P_s)$ for all survivors, chain each old
component's surviving linear extension. Covers cannot increase, each surviving price weakly falls and $L$ saves at least the root match $k$ of
$v$. The smaller design wins by score or $n$. This excludes such redundancy even with cycles. A repertoire prune needs this argument for every
contender it would exclude.

### D. Composition

For disjoint scoped dictionaries $H_j'$ exhausting the joint one, common parameters and tagged tasks, independence of priced observations means
for every mask $M$, local $s\notin M$ and local $q,x$, with $M_j=M\cap H_j'$,
$$
L_s(M)=L_s^j(M_j),\qquad d_{qx}(M)=d_{qx}^j(M_j).
$$
Equivalently check local rows and invariance under each foreign toggle, by successive restriction. Stable local data with local prompted and
task supports suffice. Then feasibility factors by restriction and disjoint union. Splitting mixed components as in C along theories strictly
saves covers, so the selected optimum is unmixed. On unions all numbers add. Thus minima add and unions of primary optima are primary optimal.
Every primary optimum projects to local optima, since at positive edge price it is unmixed and at zero edge price its score adds even on
restriction. The selected union uses local winners under restricted global indices by the same sorted-list argument ([M4c Theorem 1](M4c-combining-interacting-theories.md)).

For interactions reobserve and optimize jointly. Shared helpers count once per identical scope, cue competitors once per schema, and guarded
convert-and-read plans compete on the original task. Proper subscopes can save learning without changing terminal coverage beside a full level.
Offers can cross theories without calls. These effects enter exactly through the joint dictionary and §1 tables, so C needs no independence or
acyclic-help premise.

### E. Complexity and limits

All searches are finite. After exploration and effective predicate evaluation, on explicit indexed observations the caches have at most
$\sum_s2^{|A_s^0|}+\sum_q2^{|B_q|}$ rows. A cyclic block of size $j$ takes $O(j2^j)$ DP evaluations and $O(2^j)$ entries. At most $2^p$
repertoires, $p^p$ partitions per nonempty repertoire and at most $(2j)^{j-1}$ oriented trees per block (fix a root and assign parents and
directions) give $2^{O(p\log(p+1))}$ time up to polynomial factors in explicit data size. Exploration alone can grow without bound at fixed $p$
by increasing trip counts.

By [M3 Theorem 3](M3-optimality-and-construction.md), encode Set Cover by one uniform token-copy task, one attempt and one rank-zero
membership-guarded lookup per distinct nonempty set. With full scopes, no offers, default prices except zero fan, $t=3,b=1$, fresh cost is
$1+2=3$ and automatic cost 1. Exactly covers pass, even as antichains. This polynomial reduction proves NP-hardness for vertex minimization. No
exponential lower bound follows. Following the ETH refutation, [Koana, Kumabe and Nederlof, December 2026](https://arxiv.org/abs/2612.05927v2)
refute the Set Cover Conjecture with subexponential minimum cover size computation in universe size $N$ for set sizes $o(\sqrt{\log N})$.
Off-the-shelf exact combinatorial solvers can assist search.

The theory constrains sound moves. Bridge data and $(\mathcal R,\mathcal Q,\mathcal D,\mathcal P,\theta,t,b,\omega,\alpha)$ are supplied
([modeling boundaries](../../../results/modeling-boundaries.md)). Alignment proves agreement, leaving credit calibration empirical. The guarantees
concern best priced routes and prompted readiness. They give no guarantee on human search behavior, acquisition time, learning dynamics or
unseen inputs. Infinite profiles or unbounded derivations lose finite enumeration. Recursive calls could change descendant prices at the floor.
Mastery-dependent replay loss or prompted competition could raise learning cost. History-dependent review or encompassing credit distinguishing
equal masks would invalidate state recovery. $\square$

## 3. Integrated verification contract for `scripts/verify_m5.py`

Use `construct_optimal_unified_dag` in `src/mastery_dag/unified.py` on general observations, scoped dictionaries and scoped records. Values
below were checked in memory against baseline traces and oracles. They specify the required unified tests. Use exact fractions,
`DEFAULT_PARAMS`, unit task weights, [M3 regimes](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m3.py) C $(100,10,0,0)$ and A $(10,3,1,30)$, and balanced $(1,1,1,1)$
where specified.

**One joint task.** Use `combine_specifications` with the following two components and bridge, then build scopes and offers on its observations.
Use mental work, cap one, uniform masses, bound 5 and no implicit storage.

1. Take [`affine_profile`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py)'s symbolic production unchanged at a rank-one goal
   for $f^n(x)$, $f(x)=2x+1\bmod 5$. Use $(x,1)$ for $x=0,\ldots,4$ then $(0,4)$. Each iteration doubles
   the shared state into private scratch and consumes scratch to increment into state. Certify $a$ on $n=1$
   and $b'$ on all six. Other schemas have full levels only.
2. A taskless library supplies rank-zero $m$ on a visible marked arrow diagram $(T,x)$, $T=(1,3,0,2,4)$
   indexed from zero. Validate this canonical board and address. Acquire the marked tail by one P, then its
   head $T[\mathrm{tail}]$ by one P with both private slots live. Release tail and return head by take.
3. Bridge $v$ at the symbolic goal shares its cue. Structural `Match` on $n=1$ returns
   `Call(read, Apply(draw, seed))`, otherwise `Miss`. Drawing marks $x$ on $T$ by one P. Only the board
   and mark reach the reader. Verify $T[x]=f(x)$ and all answer fibres. Pair each reader replay's
   (mark, head) with the symbolic one-step (seed, output). Offer 3 from $m$ to $a$ on these five alignments.

**Independent oracle.** In observed order $(a,b',v,m)$ enumerate every subset and orient each unordered pair either way or leave incomparable.
Require transitivity, derive covers by absence of intermediates and price all predecessor sets. This enumerates each strict order once ([M4a verifier](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py)). Use these independent event formulas at every mask, checking against actual traces, including the
floor before entry extrema. Compare the full minimum key and graph, or zero passing orders and replayed certificate. Independently compare every
$F$ with affordable permutation minima and check every strict-help toggle.

- Fresh symbolic cost is $1+3n+6$. All long inputs to doubling $(0,1,3,2)$ match narrow practice, including
  scratch keys. Long (work, peak) goes $(19,2)\to(8,1)\to(4,1)$ with narrow then full. $L_{b'}=8$ iff
  $a$ is held, otherwise 19. $L_a=10$ even after $b'$ alone, 7 with $m$. Credit 100 instead yields 4.
  $L_m=9$ fresh. $L_v=11$ guided or 3 with $m$, with respective floors 10 and 2. Thus baseline help is exactly
  $m\to a\to b'$ and $m\to v$. As a separate cap test offer 100 from $a$ to $v$ on the same input-output invariant.
  With $a$ held require 10 without $m$, 2 with it. Compare open tables across all offer variants.
- Direct cost is 4 when covered. On short entries $v$ when held costs 2 with $m$, 10 without. Add $1/2$
  to either route when both schemas are represented. Minimize, using infinity when unavailable. Thus $T(V)\iff b'\in V$. With all skills the short and long minima are $5/2,9/2$.

**Rescue and augmentation, $t=9$.** Exactly 7 of 318 pass. Every order needs $m\prec a\prec b'$. Whole-only (omit $a$ and its incident record)
gives 0 of 32 since even with $m$ the full price is 19. With scopes but no offer obtain 0 of 318 since $a$ costs 10. Replay both certificates.
In C the unique inclusion-minimal repertoire carries the chain with $(n,e,r,L,D,J)=(3,2,3,24,4,320)$. Six orders also include $v$. In A the
chain scores 180 and adding the sole extra cover $m\to v$ gives $(4,3,4,27,17/6,161)$. Check maximality of $v$, admissibility on the base and
absence of any Pareto dominator in $(n,e,L,D)$.

**Reciprocal variant.** Add 4 from $a$ to $m$ on reversed pairs, giving $L_m=5$ with $a$ and one reverse help edge. Adding credit cannot break
feasibility at fixed $t$. At $t=8$ all fully helped costs pass yet 0 of 318 orders pass. Projection forces $b'$. Without $a$ close on 19, with
$a$ but without $m$ on 10. Both remaining leaves (either choice of $v$) have reachable family $\{\varnothing\}$. Verify the certificate, reject
one claiming the leaf as reachable and reject the original at $t=10$. At that budget 27 of 318 pass, $F(\{a,m\})=15$ and
$F(\mathcal H_{\rm uni})=26$. Regime A selects $a\to b',a\to m,m\to v$ at $(4,3,4,26,17/6,160)$ against 161 for $a\to b'$ alone. Require cyclic
tree reconstruction to match the oracle.

**Backward checks.** Transport indices and compare all learning and open rows, full keys, covers and infeasibility against the cited probes and
their exhaustive oracles. Use full scopes unless specified and exactly their offers. Report $(n,e,r,L,D,J)$ in each tuple of six.

| Probe | Expected unified result |
| --- | --- |
| [M3 Word](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m3.py), $t=36$, `WORD_TASKS` | 1,443 passing. C, L, A, R score 400, 451, 761, 45 respectively. Backward, Encode, Decode, Emit. C antichain, otherwise Emit precedes Backward and Decode. |
| [M4a Word Encode](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py), `word_profile`, constant-letter scope | Balanced gives 20 passing at 15 and 238 at 28. Encode progression and Emit to Decode, $(4,2,2,42,9,57)$. |
| [M4b reciprocal](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4b.py), `verify_reciprocal` | Balanced at 8 deadlocks. At 12 DP in empty, Wiring, Cycle, both order gives $(0,10,12,18)$. Wiring to Cycle $(2,1,1,18,11,32)$. |
| [M4b Fraction](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4b.py), `verify_fraction_bridge` | Balanced at 13 and 22 with credit 18 and bounds $3/2$ gives Model to Symbolic $(2,1,1,17,3,23)$. Vertex-only at 22 selects Symbolic alone. |
| [M4c visual](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4c.py), `visual_parts(False)` | Regime A, 26 passing. HVR antichain scores 227 versus H at 230. |

## 4. Completion standard audit

| Obligation | Mathematical guarantee | Executable checks in `scripts/` |
| --- | --- | --- |
| Define the representation | §1 identity, fibre and interaction lemmas, §2A frontier, recovery and KST equivalence | `verify_m1.py`, `verify_m2.py`, `verify_m4a.py`, `verify_m4b.py` |
| Justify the criterion | §2B tradeoffs and Pareto guarantee, §2C redundancy | `verify_m3.py`, `verify_m4c.py`, §3 C/A oracle |
| Construct the representation | §2C exact search and certificates, §2D composition | `verify_m4b.py`, `verify_m4c.py`, §3 `verify_m5.py` contract |
| Establish the scope | §1 hypotheses, §2E finite bound, hardness and limits | `verify_m4c.py` input checks, §3 deadlock and specialization checks. Hardness follows by proof. |
