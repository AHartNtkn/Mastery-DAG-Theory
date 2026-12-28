# Settled Results for the Finite Representational Move Slice

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

This note consolidates the M1–M3 construction at baseline `c1b8e37`. It constructs an optimal finite mastery DAG for a supplied representational move theory, or certifies that its learning and target budgets are infeasible.

## 1. Input class

- **Theory and presentation.** $\mathcal S=(\mathcal T,\mathcal R,\mathcal Q)$ is a finite effective specification. $\mathcal T$ supplies sound typed laws with decidable operations and side conditions on reached data. $\mathcal R$ supplies tagged syntax, effective decoding, decidable canonical forms, terminating checked primitives, storage rules and a finite ranked grammar with a schema size bound. Loops have computable entry caps, outer and nested attempts are bounded, and nested requests strictly descend in interface rank. Underlying mathematical domains may be infinite.
- **Tasks and prices.** Each of the finitely many tasks specifies a represented goal, input and output formats, a canonical output predicate, a decidable relation on decoded values, a tool and a nonempty finite input profile $X_q$ with positive rational masses $\mu_q$ summing to one. The effort prices $\theta=(f,p,r,i,w,d_W,d_R,k,c,s,\lambda)$ are rational and positive except for the nonnegative switch and fan prices $s,\lambda$. The step and target budgets $t,b_q$ are positive rationals. The objective uses a nonzero $\omega\in\mathbb Q_{\ge0}^4$ and positive rational task weights $\alpha_q$ (default $1$).

## 2. Represented moves and effort (M1)

- **Candidates.** Enumerate bounded well-typed trees and explore the profile tasks with all choices enabled. $H=\mathcal H(\mathcal S)$ consists of schemas that succeed somewhere, including helpers and successes on incomplete routes. Restrict exploration to $H$ to collect each schema's successful entry contexts $X_h$ and all successful isolated replays in those contexts. A guard failure leaves the problem unchanged and consumes an attempt. Fresh choices at each request may depend on the current state, tool and history. Mastery restricts autonomous outer attempts and prices the trace. Lower requests can be executed deliberately with guidance, and their replay sets are mastery-independent. The size, rank, loop and attempt bounds make all this exploration finite.
- **Identity.** Equality is structural equality of ordered typed trees after alpha-normalization by binder position. It retains the contracts, cues, guards, literals, traversal, storage policy and requested interfaces, using canonical primitive and interface declarations. Display names, arguments, run lengths, prices and choices at execution do not enter identity. Extensionally equal procedures can have distinct identities.
- **Two storage channels and automaticity.** Internal peak load counts live shared items, including suspended work, plus private items of unmastered frames. A paper write transfers an item out of internal storage and a locate/read brings it back, with internal holdings counted at transfer instants. Mental tasks forbid paper. Mastery zeroes only a frame's own direct fact, edit, test and iteration costs and its private load. Shared load, paper actions, matching, transitions, switching and independently priced child frames remain.

For a trace $\pi$ and mastery set $M$, let $u_v=1_{h_v\notin M}$ for frame $v$ labeled $h_v$, and let $D_{\rm peak}(M)=\max_\xi(B(\xi)+\sum_v u_v b_v(\xi))$ for shared and private internal holdings $B,b_v$. Let $a_v=fF_v+pP_v+rT_v+iI_v$ be direct internal work. With $W,R$ paper counts, $N$ all attempts, $J$ adjacent attempt pairs within each caller's list or the outer list, and $S$ schema changes in those pairs, the prices are
$$
A(\pi,M)=\sum_v u_v a_v+wD_{\rm peak}(M)+d_W W+d_R R+kN+cJ+sS,\qquad
G(\pi,M)=\lambda\sum_v |(C_v\cap M)\setminus\{h_v\}|,\qquad e(\pi,M)=A(\pi,M)+G(\pi,M).
$$
Here $C_v$ is the cue class of $h_v$. Fan charges count mastered competitors even when their guards would fail.

- **Prompted learnability.** $L_h(M)=E_\theta^{\mathrm{learn}}(h\mid M)=\max_{z\in X_h}\min_{\pi\in\Pi_h(z)}A(\pi,M)$, with the focal move and choices cued and $\Pi_h(z)$ the successful isolated replays. $L_h$ is antitone because each replay's $A$ is antitone and its availability is fixed. Only lower-rank mastery can help an unmastered root. At a fixed trace the peak falls exactly when every former peak loses a positive private holding.
- **Open solving.** Minimize $A+G$ over accepted routes $\Pi_M(x)$ with every outer attempt in $M$, the prescribed tool and attempt caps, and output syntax, canonicality and decoded relation satisfied. With $d_x(M)=\min_{\pi\in\Pi_M(x)}e(\pi,M)$ and $\min\varnothing=+\infty$, $E_\theta^{\mathrm{solve}}(q\mid M)=(W_q(M),D_q(M))=(\max_{x\in X_q}d_x(M),\sum_{x\in X_q}\mu_q(x)d_x(M))$. Coverage grows with mastery. Both coordinates are antitone at $\lambda=0$. Positive fan can raise either coordinate, so a shortcut can lower the mean and violate the worst bound.
- **Set-function limits.** At a fixed trace and storage instant, substituting that instant for the peak gives a modular price in $M$. Prompted effort and each open coordinate are in general neither submodular nor supermodular.
  A peak or worst-context maximum can yield the prompted counterexample $2\max(|\{a,b\}\setminus M|,|\{d,h\}\setminus M|)$ up to an additive constant.
  The open counterexamples already hold on a singleton profile with distinct cues, using substitute direct routes and complementary halves of a route.

Evidence on strategy choice, chunking, offloading and cue interference motivates the accounting. The event units and prices are modeling inputs.

*Sources:* [M1-specification-and-effort-model.md](../M1-specification-and-effort-model.md) (§§1–4), [E1-mastery-systems-and-cognitive-grounding.md](../../../E1-mastery-systems-and-cognitive-grounding.md) (§§3–4).

## 3. Admissibility, preservation and attainable preparation (M2)

For $V\subseteq H$ and a strict partial order $\prec$ on $V$, write $P_s=\{u:u\prec s\}$ and $T(V)\iff\forall q,\ W_q(V)\le b_q$. The admissible Hasse family is
$$
\mathcal F(\mathcal S,\theta,t,b)=
\{(V,\operatorname{cov}(\prec))\mid V\subseteq H,\ \prec\text{ a strict partial order on }V,
\ L_s(P_s)\le t\ \forall s\in V,\ T(V)\}.
$$
A prerequisite means compulsory earlier mastery in the chosen order. A cover is a direct prerequisite. Compulsory calls can be executed deliberately.

- **Theorem 1 (frontier reduction and finite reachability).** At an ideal $M$, the permitted frontier consists of $s\in V\setminus M$ with $P_s\subseteq M$. Testing $L_s(P_s)\le t$ is necessary because $P_s$ itself is such an ideal, and sufficient by antitonicity. Single-skill additions from $\varnothing$ reach exactly the ideals, and every maximal history completes in $|V|$ steps. The ideals form a distributive lattice. Its join-irreducibles are the principal ideals $P_s\cup\{s\}$, so finite Birkhoff duality recovers the order. The Hasse graph is its unique minimum-edge presentation.
- **Theorem 2 (exact preservation and collapse).** Relative to fixed M1 data and budgets, the labeled order recovers its attainable states, permitted frontier and prompted costs there, plus terminal per-input minima, worst costs, means and faithfulness. The order can omit affordable steps. It identifies presentations with the same closure and histories ending in the same mastered set. Individual schema applications and tied solving choices need no separate record. Target requirements apply at the terminal repertoire $V$.
- **Derived roles.** For $U=V\setminus\{h\}$, $h$ is target-necessary iff $T(U)$ fails, including a failure due to cost alone. It is learning-necessary in the chosen order iff some $s$ with $h\prec s$ has $L_s(P_s\cap U)>t$. With reordering allowed, test $U\notin\mathcal K$. A non-blocking augmentation is maximal with $T(U)$ true, so deletion preserves admissibility of the restricted order. It improves fluency on $q$ iff $D_q(V)<D_q(U)$.
- **Theorem 3 (exact agreement with KST).** Let $\mathcal K$ be the sets reached by single affordable additions from $\varnothing$, and $\mathcal K|_V=\mathcal K\cap 2^V$. On an attainable $V$, this is an accessible, union-closed learning space. A preparation clause for $s$ is an inclusion-minimal $P\in\mathcal K|_V$ omitting $s$ with $L_s(P)\le t$. The corresponding surmise clause is $P\cup\{s\}$. From an attainable $M$ omitting $s$, adding $s$ is affordable iff $M$ contains a preparation clause for $s$.
  Every faithful DAG ideal belongs to $\mathcal K|_V$. The native family equals the ideals of a unique labeled compulsory order iff every skill in $V$ has exactly one preparation clause, equivalently iff $\mathcal K|_V$ is intersection-closed. With incomparable clauses, their states containing $s$ have unattainable intersection, so a faithful compulsory DAG cannot admit both.

*Sources:* [M2-skills-prerequisites-and-dag.md](../M2-skills-prerequisites-and-dag.md) (§§1–4), [E1-mastery-systems-and-cognitive-grounding.md](../../../E1-mastery-systems-and-cognitive-grounding.md) (§2), [preservation-and-prerequisites.md](../../../../results/preservation-and-prerequisites.md), [modeling-boundaries.md](../../../../results/modeling-boundaries.md).

## 4. Optimality and exact construction (M3)

Let $n=|V|$, $e=|\operatorname{cov}(\prec)|$, $r=\sum_s|P_s|$, $L=\sum_sL_s(P_s)$ and $D=\sum_q\alpha_qD_q(V)$. Minimize $J_\omega(G)=\omega_V n+\omega_E e+\omega_L L+\omega_D D$ over $\mathcal F$. Break ties lexicographically by $(n,e,r,L,D,\operatorname{ids}(V),\operatorname{ids}(E))$ using sorted vertex indices and sorted ordered cover pairs in the fixed enumeration of canonical identities. $L_s(P_s)$ is the exact worst prompted cost over the permitted frontier for $s$. The primary minimizing family transports with the data. A single tie-selected representative can depend on the enumeration.

- **Component lemma.** For each weak Hasse component $C$, at least $|C|-1$ covers are needed and $L_s(P_s)\ge l_s(C):=L_s(C\setminus\{s\})$. A chain in increasing (rank, identity) order attains both bounds for any block since only strictly lower ranks can help. The inner scalar minimum at fixed $V$ is therefore the minimum over partitions into blocks with all $l_s(C)\le t$ of $\sum_C[\omega_E(|C|-1)+\omega_L\sum_{s\in C}l_s(C)]$. The cover tie-break makes each selected component an oriented tree. The reduction includes cover-compressing hubs and edges with zero learning savings, even when the edges fail strict rank increase.
- **Dominance exclusion.** If removing $v$ leaves $U$ with $T(U)$ and $D_q(U)\le D_q(V)$ for all $q$, and $L_s(P_s\setminus\{v\})=L_s(P_s)$ for every surviving $s$, chain each surviving component block in rank order. The resulting presentation has no more covers, saves at least the removed root's match $k$ in $L$, and wins by the objective or the vertex-count tie-break. Pruning a whole repertoire by this lemma requires the learning hypothesis for all relevant orders and a feasible smaller witness.
- **Theorem 1 (feasibility and existence).** $\mathcal F\ne\varnothing$ iff some $V\in\mathcal K$ satisfies $T(V)$. A witnessing history gives a feasible chain, and a feasible DAG gives a witnessing linear extension. Equivalently $V\in\mathcal K$ iff $l_s(V)\le t$ for all $s\in V$. A feasible family has a finite, nonempty primary argmin.

**Exact constructor.**

1. Compile the M1 observations. Cache $L_s$ on mastery masks over $A_s$, the nonroot labels in successful replays for $s$. Cache $(W_q,D_q)$ on $B_q$, the union of cue classes of every frame in accepted task traces, retaining actual outer membership and fan.
2. Start with required $I=\varnothing$ and allowed $U=H$. Process task supports in increasing size. Enumerate masks between $I\cap B_q$ and $U\cap B_q$ with $W_q\le b_q$. Force the intersection and exclude support labels outside the union. Branch absent then present on the first undecided identity. Reject if $I\nsubseteq U$, any $l_s(U)>t$ for $s\in I$, or a task has no compatible passing row. Prune when $\omega_V|I|+\omega_L\sum_{s\in I}l_s(U)+\omega_D\sum_q\alpha_q\min D_q$ strictly exceeds the incumbent, taking each minimum over its compatible rows. At $I=U=V$ these feasibility tests are exact.
3. For each surviving $V$, use the connected components of the undirected helper graph with a link between $x$ and $s$ for $x\in A_s\cap V$. Splitting disconnected blocks preserves the learning bounds and saves covers.
   Within each component contract pairs with $l_s(V\setminus\{x\})>t$. Assign each resulting atom to an existing block or a new block. Retain connected affordable partitions minimizing $(\omega_E e+\omega_L\sum_C\sum_{s\in C}l_s(C),e)$. With $m$ original vertices placed in $d$ blocks, use $m-d$ as a cover lower bound and the sum of full-repertoire $l_s(V)$ as a learning lower bound for that component.
4. For each retained block set $u_s=l_s(C)$ if $\omega_L>0$, and $u_s=t$ otherwise. Close the forced pairs $x\prec s$ with $l_s(C\setminus\{x\})>u_s$ transitively. Find the smallest sufficient additions of helper labels to each forced predecessor set. If each minimum is unique and the resulting strict order has tree covers, it uniquely attains the lower bound on $r$.
   Otherwise root at the least identity, enumerate all parent assignments reaching the root, choose directions independently for each edge and check forced pairs and $L_s(P_s)\le u_s$. Minimize $(r,L,\operatorname{ids}(E))$ over passing orders and merge the local keys by adding numerical terms and merging sorted cover lists.
5. Take the least full key across repertoires and validate its Hasse DAG. On infeasibility, return a replayable exhausted decision tree with the task projections and the failed task, step or mask tests that close every branch.

- **Theorem 2 (end to end).** On the input class in §1, the constructor terminates and decides feasibility exactly. If feasible, it returns the unique tie-selected global $J_\omega$ minimizer over all admissible orders, with M2's frontier, terminal performance and preservation guarantees. The partition bounds and reconstruction account for every order that can attain the winning key.
- **Theorem 3 (hardness).** Exact minimization is NP-hard even for $\omega=(1,0,0,0)$, $\lambda=0$ and skills affordable as isolated foundations. A Set Cover instance becomes one uniform token-copy task with one attempt and a guarded rank-zero schema per set. Each costs 3 to learn and 1 to use automatically. At $t=3,b=1$, feasible repertoires are exactly covers, and minimum vertex count is minimum cover size. A polynomial-time exact algorithm would imply $\mathrm P=\mathrm{NP}$.
- **Time.** After exploration, search takes at most $2^{O(h\log(h+1))}$ times a polynomial in the explicit observation and input size, with $h=|H|$. More precisely, suppressing polynomial factors, prompted queries cost at most $\sum_s2^{|A_s|}$ and the repertoire tree costs at most $2^d(1+\sum_q2^{c'_q})$, where $d$ is the number of undecided labels after propagation and $c'_q$ the free support bits when projecting task $q$. Each helper component with $m$ vertices and $k$ atoms costs at most $\operatorname{Bell}(k)(1+2^m+(2m)^{m-1})$ per inner call. Exploration time has no bound in $h$ alone. Off-the-shelf combinatorial solvers can help scale exact search.
- **December 2026 caveat.** Following the refutation of ETH by deterministic subexponential 3-SAT algorithms, Koana, Kumabe and Nederlof refuted the Set Cover Conjecture with a subexponential minimum-size algorithm in universe size $n$ for sets of size at most $k=o(\sqrt{\log n})$. The reduction here establishes NP-hardness. [arXiv:2612.05927v2](https://arxiv.org/abs/2612.05927v2).

The guarantee concerns supplied inputs, profiles, representations and prices. It gives best priced routes and guided readiness, with no human search, acquisition-time or unseen-input guarantee. M2's agreement criterion characterizes when a compulsory order can represent all native preparations. Infinite profiles or unbounded attempts lose the finite search argument. Mastery-dependent replay legality, competitive prompted costs or non-descending requests can invalidate antitonicity or simultaneous attainment. Negative weights can invalidate pruning. Invalid specifications are errors.

*Source:* [M3-optimality-and-construction.md](../M3-optimality-and-construction.md) (§§1–3).

## 5. Executable prototype and verification

The Python prototype in [src/mastery_dag/](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/61445e4e259e61e1f628b701e826f179c541b26d/src/mastery_dag) uses the same construction for the arithmetic/algebra and word probes, with exact rational effort.

- [verify_m1.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m1.py) verified 23 arithmetic/algebra and 5 word candidates, checked trace contracts and reproduced the effort and set-function examples.
- [verify_m2.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m2.py) passed 924 checks. On AddDigit, MulDigit, Row and Standard, the native family has 13 states and the backbone admits 12. Standard can be prepared by AddDigit alone or by MulDigit and Row together. The backbone omits the state containing Standard with just the latter preparation. On all five word skills the native family and the DAG agree on 24 states.
- [verify_m3.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m3.py) matched the full optimum key in every regime against 1,443 admissible word orders and 4,688 admissible Compare-only orders. It also checked the canonical five-cover hub example, certified infeasibility for all 32 Compare masks at bound 9 and verified the full-probe results below.

Metrics in each tuple are $(n,e,r,L,D,J_\omega,\text{bits})$. With $\ell(x)=\lceil\log_2\max(1,x)\rceil$, the code length relative to the supplied identity dictionary is $\ell(h+1)+\ell(h^2+1)+n\ell(h)+2e\ell(n)$. Arithmetic uses the 20-skill backbone in C, L and R and adds Half and Benchmark in A. All word runs use Emit, Backward, Encode and Decode. Both probes use $\alpha_q=1$ and $\theta=(2,1,1,1,3,1/2,1/2,1,1,1,1/2)$ with the task bounds in M3 §4 and step budgets 60 for arithmetic/algebra and 36 for words.

| Regime | $\omega=(\omega_V,\omega_E,\omega_L,\omega_D)$ | Arithmetic/algebra | Words |
| --- | --- | --- | --- |
| C (compression) | $(100,10,0,0)$ | $(20,7,8,402,421/2,2070,185)$ | $(4,0,0,53,67/3,400,20)$ |
| L (balanced) | $(100,3,1,0)$ | $(20,13,26,301,421/2,2340,245)$ | $(4,2,2,45,67/3,451,28)$ |
| A (fluency) | $(10,3,1,30)$ | $(22,14,27,313,209,6845,265)$ | $(4,2,2,45,67/3,761,28)$ |
| R (learning only) | $(0,0,1,0)$ | $(20,16,29,295,421/2,295,275)$ | $(4,2,2,45,67/3,45,28)$ |

*Sources:* [M1 verification contract](../M1-specification-and-effort-model.md) (§7), [M2 verification contract](../M2-skills-prerequisites-and-dag.md) (§5), [M3 verification contract](../M3-optimality-and-construction.md) (§4).

## 6. Open directions for M4

- **Theory combination.** With fixed observations, disjoint skill blocks, task supports within blocks and no cross-block helper links, feasibility factors and primary optima add. Shared helpers, cue competition and bridge routes require joint recomputation.
- **Progressive difficulty within one schema.** Model nested context classes, partial mastery and transfer, including the work of coordinating repeated iterations.
- **Cross-representation preparation.** Test diagrammatic and concrete-to-symbolic preparation with explicit transfer costs, including backgrounds that help without literal nested calls.
- **Review and encompassing credit.** Treat practice exposure and retention separately from readiness. Test whether time, performance and review history require state beyond the mastered set.

*Sources:* [M3 diagnosis](../M3-optimality-and-construction.md) (§5), [E1 curriculum evidence](../../../E1-mastery-systems-and-cognitive-grounding.md) (§1), [M4 extensions brief](../../briefs/M4-extensions-and-generalization.md).
