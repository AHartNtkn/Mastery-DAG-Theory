# M3. Optimality and construction

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · baseline [`bdb6d1b`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/bdb6d1b) · [M1](M1-specification-and-effort-model.md) §§1–6 · [M2](M2-skills-prerequisites-and-dag.md) §§1–5 · [brief](../briefs/M3-optimality-and-construction.md).

## 1. What to minimize

Use **all** of M2's $\mathcal F(\mathcal S,\theta,t,b)$. Write $H=\mathcal H(\mathcal S)$, $h=|H|$.
For a strict order on $V\subseteq H$ write $P_s$ for all earlier requirements, $E$ for covers,
$n=|V|$, $e=|E|$, $r=\sum_s|P_s|$, $L=\sum_{s\in V}L_s(P_s)$ and $D=\sum_q\alpha_q D_q(V)$.
Here $D_q$ is the M1 open profile mean, $\alpha_q\in\mathbb Q_{>0}$ defaults to 1 per task,
and $T(V)$ requires each worst cost $W_q(V)\le b_q$. Keep every M1 context fixed.

Choose nonzero $\omega\in\mathbb Q_{\ge0}^4$ and minimize
$$
J_\omega(G)=\omega_V n+\omega_E e+\omega_L L+\omega_D D.
$$
Break ties by lexicographically minimizing $(n,e,r,L,D,\operatorname{ids}(V),\operatorname{ids}(E))$.
Use sorted lists of indices and ordered index pairs in a fixed enumeration of canonical M1 identities
(first occurrence in presentation enumeration, `observed.candidates`). Ignore display names and hash iteration order.
This selects one labeled graph even under symmetry. Transport of the data transports the minimizing family,
while a single representative can depend on the enumeration. No automorphism-invariant choice is presumed.

**Rationale.** M2 preserves affordable steps on every allowed history and successful open performance under hard
bounds. The [charter](../../../charter.md) also values compression and making new work easy. Count independent schemas
and direct instructions separately. Each $L_s(P_s)$ is the exact worst prompted price over allowed frontier states
since $P_s$ is reachable and more preparation only helps. Their sum is a conservative aggregate, possibly
combining different histories. Price recurring open work separately to reward useful extra methods.
The weights express exchange rates, without claiming a calibration to acquisition time.
Fewer covers simplify the instructions but can restrict more choices. Hence $r$ favors fewer compulsory pairs
on size ties. Strict order inclusion on fixed vertices strictly increases $r$ and loses an ideal (the down-set
of the new upper endpoint in the weaker order). Neither count measures the number of available histories.

**Rivals and exact comparisons.**

- Lexicographic $(n,e)$ ignores effort within budget. It is represented by $(h^2+1,1,0,0)$
  since $e<h^2+1$. Adding $L$ before $r$ as a tie-break instead favors all attainable learning savings at that size.
- Pure $L$ prices every guaranteed saving. At fixed $V$, with $\omega_E=0,\omega_L>0$, **every**
  skill must attain $L_s(V\setminus\{s\})$ at optimum. A chain in increasing rank attains all these lower
  bounds simultaneously by M1. Thus any missing helper whose omission raises this minimum must precede
  the beneficiary, even well below $t$. Alternatives may tie and transitivity may supply the help indirectly.
  Even arbitrarily many already affordable skills can each require an extra relation this way
  (independent pairs of a fact and a caller with generous $t$). The extra requirements may be transitive.
- For a feasible order change at fixed $V$ saving $\delta$ in total learning and adding $j$ net covers,
  $\Delta J=\omega_E j-\omega_L\delta$. For $j>0,\omega_L>0$ the exact strict threshold is
  $\delta/j>\omega_E/\omega_L$. Equality goes to fewer covers. At the M2 backbone adding AddDigit $\to$ Add
  alone gives $j=1,\delta=6$ despite readiness at 24. In a redesign it can replace another cover (§4).
  At $j=0$ all positive savings win for $\omega_L>0$. Recompute covers after every change.
- For description length relative to the supplied dictionary put $\ell(x)=\lceil\log_2\max(1,x)\rceil$.
  A prefix code uses $\ell(h+1)+\ell(h^2+1)+n\ell(h)+2e\ell(n)$ bits. Fixed headers encode $n,e$,
  followed by sorted global vertex indices and covers in local indices. The headers determine the remaining
  length. At fixed $n$ this agrees with cover minimization. It ignores effort and can trade skills for edges.
  For example use three compulsory independent facts and one three-input task with either one general caller
  of a fourth fact or three singleton-guarded direct facts. All copy a token by lookup, with distinct interfaces
  for helpers and compulsory tasks, one outer attempt, no holdings, M1 default prices except $\lambda=0$,
  $t=3,b=2$. The caller delegates once, costing 4 before helper mastery and 2 after. Each fact costs 3 to
  learn and 1 when automatic. Thus $h=8$, and the two minimal routes cost $(n,e)=(5,1),(6,0)$.
  The latter saves three bits. A partial mixture still needs the caller and helper. Dictionary transmission
  would require another coding assumption.

**Hubs.** Three shared facts requested by each of three callers can force a $K_{3,3}$ of
comparabilities. Use distinct interfaces, direct lookup facts as above, each caller requesting all three
in sequence on the same token with free wiring, no holdings or direct work, and a separate unrelated fact $z$.
Give every schema a singleton target, $\lambda=0$, $t=b=8$. The caller pays four matches, two transitions
and two switches, plus 2 per unmastered fact. All six endpoint skills and $z$ are forced.
The nine covers with $z$ isolated can become six via facts $\to z\to$ callers. These edges give no direct
learning saving and the first three violate strict rank increase. The best cover count is actually five,
by chaining just the six connected endpoints in rank order. Strictly rank-increasing orders need nine
since ranks are 0 and 1. Thus hubs work, and even a zero-saving requirement can serve compression.
The following stronger observation resolves both order search and vertex dominance.

**Component lemma.** In any weak component $C$ of a Hasse graph the number of covers is at least $|C|-1$
(connectivity), and $L_s(P_s)\ge l_s(C):=L_s(C\setminus\{s\})$ by antitonicity.
A chain sorted by (rank, identity) within each block of **any** partition attains both bounds at once,
since only strictly lower ranks affect an unmastered root. Consequently a partition is realizable under
the step bound iff every $l_s(C)\le t$. Each optimal partition admits a forest representative.
With positive edge price or our size tie-break every selected component is an oriented tree.

**Dominance.** Let $U=V\setminus\{v\}$ satisfy $T(U)$, $D_q(U)\le D_q(V)$ for every $q$, and suppose
$v$ saves zero on others, even just $L_s(P_s\setminus\{v\})=L_s(P_s)$ in the tested graph for every $s\ne v$.
Chain each surviving component block as above. Each surviving $s$ in old block $C$ now costs $l_s(C\setminus\{v\})\le L_s(P_s)$,
so learning falls in total by at least $L_v(P_v)\ge k>0$ (a root match), and covers cannot increase.
This proves strict exclusion if $\omega_V+\omega_L>0$, also if $\omega_D>0$ and any mean strictly improves
on omission, and tie exclusion otherwise. Restricting the old order alone need not give the cover bound.
For a repertoire prune require the hypothesis for every relevant order, e.g. absence from all other replays.
More generally compare any feasible addition with its feasible baseline. Writing $\Delta$ for new minus old,
it wins strictly iff $-\omega_D\Delta D>\omega_V\Delta n+\omega_E\Delta e+\omega_L\Delta L$.
At $\omega_D=0,\omega_V>0$ a non-blocking augmentation (M2 §3) loses against its restriction since
it is maximal and cannot save learning or covers. Even a helper must pay through learning savings
when the surviving blocks remain affordable, by comparison with their chains.
For $\omega_D>0$ include fan in the mean gain. Positive prices exclude domination in the priced coordinates.
With zero prices the full key still gives Pareto efficiency in $(n,e,r,L,(D_q)_q)$, since all $\alpha_q>0$.
Linear prices need not expose every Pareto point. See §4 for a profitable pair and a strictly harmful alternative.

## 2. Feasibility and exact construction

**Theorem 1.** $\mathcal F\ne\varnothing\iff\exists V\in\mathcal K(\mathcal S,\theta,t):T(V)$.
When feasible, the primary argmin is finite and nonempty.

**Proof.** A linear extension witnesses attainability by M2 Theorem 1. Conversely a witnessing history as
a chain passes the predecessor tests. Equivalently $V\in\mathcal K$ iff all $l_s(V)\le t$ by the component
lemma and antitonicity. Finiteness follows from finitely many subsets and binary relations, and all feasible
prices are finite. $\square$

For such $V$ the terms $\omega_V n+\omega_D D$ are fixed. The exact remaining minimum is
$$
\min_{\prec:\ \forall s,\ L_s(P_s)\le t}(\omega_E|\operatorname{cov}(\prec)|+\omega_L L)
=\min_{\mathcal P}\sum_{C\in\mathcal P}
 \left[\omega_E(|C|-1)+\omega_L\sum_{s\in C} l_s(C)\right],
$$
over partitions of $V$ passing the component lemma. Use the empty partition for $V=\varnothing$.

### Constructor for `optimize.py`

Compile M1 once. Cache prompted evaluations keyed by $s$ and the mastery mask on $A_s$, the union of
nonroot labels in its successful replays. Cache $(W_q,D_q)$ keyed by the mask on $B_q$, all candidates
sharing any frame cue of any accepted trace for $q$, including nested attempts. These masks suffice by
M1's local work, peak, outer legality and fan formulas. Always check actual outer membership and actual fan.

1. Start with required $I=\varnothing$ and allowed $U=H$. In increasing $|B_q|$ enumerate all
   $I\cap B_q\subseteq X\subseteq U\cap B_q$ with $W_q(X)\le b_q$. If none, close the branch.
   Force their intersection into $I$ and forbid members of $B_q$ outside their union in $U$.
   Every completion must use a listed row. One pass suffices with final rechecking.
2. At each search node reject if $I\nsubseteq U$ or some $s\in I$ has $l_s(U)>t$.
   For each $q$ minimize $D_q$ over its still compatible passing rows, rejecting empty lists.
   A lower bound is $\omega_V|I|+\omega_L\sum_{s\in I}l_s(U)+\omega_D\sum_q\alpha_q\min D_q$,
   by antitonicity of prompted prices and separate relaxation of the task constraints. Prune only if
   strictly above the incumbent $J$. Branch absent then present on the first undecided identity.
   At $I=U=V$ the tests are exact. One may skip a dominated repertoire by §1 with a certified feasible
   smaller witness. Keep that witness available. No monotonicity of open effort is used.
3. For each surviving $V$ solve the inner problem below and keep the minimum full key. Return its Hasse
   graph after `validate_dag`. If no solution, return the exhausted binary decision tree with failed
   task tables or step inequalities at closed nodes (singleton masks suffice at leaves). Propagations
   record the task and fixed masks to regenerate each list. In infeasible runs no incumbent or feasible
   dominance witness can occur. This gives a finite replayable certificate, including an empty root list.

**Partition search.** Join $x,s\in V$ by an undirected link whenever $x\in A_s$. Split across connected
components of these links. In fact every winning block induces a connected link graph. Splitting a
disconnected block preserves every $l_s$ and reduces covers, strictly improving $J$ or its size tie.
Within each component contract all pairs $(x,s)$ with $l_s(V\setminus\{x\})>t$, $x\in A_s\cap V$.
Any order without $x\prec s$ fails by antitonicity, so their endpoints must share a block.

Enumerate partitions of the resulting atoms, assigning each successive atom to any open block or to one
new block. At a leaf keep only connected affordable blocks. For each component retain all minima of
$(\omega_E e+\omega_L\sum_C\sum_{s\in C}l_s(C),e)$ with $e=\sum_C(|C|-1)$ locally.
With atoms already placed in $d$ blocks containing $m$ original vertices, at least $m-d$ covers
are committed, since each future atom adds at most one block. Use this edge count and the sum of
$l_s(V)$ over the entire component for a lexicographic lower bound on the pair. Prune strictly worse bounds.
These tests optimize the primary value and then cover count exactly by the component lemma.

**Order reconstruction.** For each retained partition and block $C$ set $u_s=l_s(C)$ if $\omega_L>0$,
else $u_s=t$. The former is necessary since no individual price can improve on its bound.
Minimize $(r,L,\operatorname{ids}(E))$ locally among oriented trees passing $L_s(P_s)\le u_s$.

- Take the strict transitive closure $F$ of pairs $(x,s)$ with $l_s(C\setminus\{x\})>u_s$,
  $x\in C\cap A_s$. These compulsory pairs increase rank. Write $F_s$ for their closed predecessors.
  Enumerate subsets $X$ of $(C\cap A_s)\setminus F_s$ by increasing size until finding **all** smallest
  additions satisfying $L_s(F_s\cup X)\le u_s$. Write $p_s$ for this size. Every passing order has
  $r\ge |F|+\sum_s p_s$ locally, since other labels cannot help. If each minimum is unique and the
  resulting predecessor lists already form a strict order whose covers are a tree, use it. It attains
  this bound and equality permits no other pairs.
- Otherwise root an undirected tree at the least identity. Enumerate a parent for every other vertex,
  keep exactly assignments reaching the root from everywhere, and try both directions independently
  for every edge. Include the singleton tree. Every orientation is acyclic and all edges are covers
  by uniqueness of undirected paths. Test the full predecessor sets against $F$ and $u_s$ and take
  the stated minimum. A rank chain witnesses existence. No rank filter applies to these orientations.

Sum the numerical keys and merge the sorted lists, comparing all retained alternatives. Local minimization
is exact because the numerical terms add and merging a common disjoint list preserves lexicographic order
on equal-length sorted lists (the first differing member decides). Apply the full key across repertoires.
Pruning on ties here concerns only the designated representative. The scalar optimum over all orders is unchanged.

## 3. Guarantees, complexity and limits

**Theorem 2 (end to end).** For every valid M1 specification with effective finite ranked grammar
and bounds, terminating checked primitives, mastery-independent replay sets, strictly descending nested
requests, decidable contracts on reached data and finite positively rationally weighted profiles,
take M1 rational prices (positive except $s,\lambda\ge0$), positive rational $t,b_q$ for every task,
and §1 weights. The constructor terminates, decides feasibility exactly and, on success, returns the
unique tie-selected global $J_\omega$ minimizer in $\mathcal F$.

**Proof.** M1's tree bound, request-rank induction and finite attempt bounds terminate exploration
and supply exactly the successful identities and replays. All subsequent searches are finite.
Every feasible repertoire survives the necessary tests unless beaten by a proved bound or dominance
comparison. Theorem 1 and the partition identity cover every remaining possibility, including orders
with unhelpful edges. The reconstruction attains the lower bound in primary value and edge count and
exhausts the remaining ties or proves uniqueness. Each resulting forest is its own Hasse graph.
The step tests include empty preparation at foundations. M2 Theorem 1 extends them to every permitted
frontier and guarantees completion from the empty set. Exact task tests give accepted solutions within
all caps and worst bounds. M2 Theorem 2 gives the preservation guarantee. Taking the least key proves
the claim, and a fully closed infeasible tree excludes every repertoire. $\square$

**Theorem 3 (hardness and time).** Exact minimization is NP-hard even with
$\omega=(1,0,0,0)$, $\lambda=0$ and all skills affordable as isolated foundations.

**Proof.** Given Set Cover on a nonempty finite universe, discard empty sets and identify duplicates.
Use the finite theory of a token set with identity operation and decidable membership in the supplied
subsets. Use literal canonical input and output tokens, one identity task with uniform universe profile,
one outer attempt, mental tool. For each set supply one distinct rank-zero production guarded by its
membership predicate, copying the input by a single local table lookup on success. Primitive guard matching
is included in $k$ and no holdings are needed. Use default prices with $\lambda=0$, $t=3,b=1$.
Each nonempty set succeeds somewhere, hence yields exactly one identity. Prompted cost is $1+2=3$,
open automatic cost 1. A repertoire passes exactly when its sets cover the universe. The edgeless
presentation always suffices for learning. Tables, traces and profiles have polynomial size, and the
decision threshold on $n$ is the given cover bound. An uncovered token yields infeasibility.
Thus even this subclass contains Set Cover.

Thus, assuming $\mathrm{P}\ne\mathrm{NP}$, no polynomial-time exact algorithm exists for this problem. $\square$

Deterministic $2^{o(p)}$ algorithms for 3-SAT on $p$ variables refuted ETH in October 2026. Building on
those results, Koana, Kumabe and Nederlof (December 2026) refuted the Set Cover Conjecture by computing the
minimum cover size in time subexponential in the universe size $n$ for sets of size at most $k=o(\sqrt{\log n})$. [arXiv:2612.05927v2](https://arxiv.org/abs/2612.05927v2)
Off-the-shelf combinatorial solvers can help scale the exact search in practice.

**Explicit upper bound.** Let $P$ be M1 exploration time, $N$ the bit size of explicit observations,
identities and numerical inputs, $a_s=|A_s|$, $c_q=|B_q|$. After propagation let $d=|U\setminus I|$
and $c'_q$ count free cue-mask bits when processing task $q$. For each inner call let $m_i$ count
vertices and $k_i$ contracted atoms in link component $i$. With $B(k)$ the Bell number, a worst-case
time bound, suppressing only polynomial factors in $N+h+1$, is
$$
P+\operatorname{poly}(N+h+1)\left[
\sum_s2^{a_s}+2^d(1+\sum_q2^{c'_q})
+\sum_{V\in\mathcal V_{\rm inner}}\sum_i B(k_i)
 \left(1+2^{m_i}+(2m_i)^{m_i-1}\right)\right].
$$
Indeed each cached trace query costs polynomial time including rational arithmetic. The binary tree
has at most $2^{d+1}-1$ nodes scanning task lists of size $\le2^{c'_q}\le2^{c_q}$. At most
$|\mathcal K|$ repertoires enter the inner search ($\mathcal V_{\rm inner}$). Every partial partition extends by singleton atoms, giving at most
$(k_i+1)B(k_i)$ nodes. Each tied partition uses at most subset enumeration per vertex and one parent
and direction choice per nonroot per tree, summing work across blocks. Thus the search is at most
$2^{O(h\log(h+1))}$ times polynomial after exploration. There is no bound on $P$ from $h$ alone.

Infinite profiles or unbounded attempts lose the finite search argument. Mastery-dependent legality,
competitive prompted costs or non-descending requests can invalidate antitonicity or simultaneous
attainment. Negative weights can reverse pruning inequalities. Invalid specifications are errors.
The guarantee covers supplied representations, profiles and prices, with no inference of human learning
time, full alternative readiness, or generalization to unseen inputs.

## 4. Exact contract for `scripts/verify_m3.py`

Use `observe` separately on both M1 builds. Use $\theta=(2,1,1,1,3,1/2,1/2,1,1,1,1/2)$,
$\alpha_q=1$, exact fractions, M2 §5 arithmetic $t=60$ and bounds in its table order, splitting tools,
$(15,14,24,22,37,2,15,11,60,2,15,8)$. Words use $t=36$ and $(17/2,17/2,1,8)$ for mental
and paper Reverse, Encode, Decode. Key by Request. Run C (compression) $(100,10,0,0)$,
L (balanced) $(100,3,1,0)$, A (fluency) $(10,3,1,30)$ and rival R $(0,0,1,0)$.
Require `validate_dag` admissibility, exact vertices, `edges == covers`, closure size, summed step costs,
each task's minima and coordinates per M2, recomputed objective and §1 bits. Check invariance under
iteration-order changes with fixed identity indices.

**Arithmetic.** Let $B=H\setminus\{\text{Partial Products, Benchmark, Half}\}$, $B^+=B\cup\{\text{Benchmark, Half}\}$.
With $t=60$ all four passing repertoires are $B$ plus any subset of the pair. Check via §2 task projection.
In particular Multiply admits just AddDigit, MulDigit, Add, Row and Standard within its six active labels.
Compare forces Common Denominator, MulDigit and CompareInt. In the order neither, Half, Benchmark, both,
Compare means are $10,10,21/2,17/2$ and worst costs $10,10,21/2,21/2$. Benchmark alone as an addition
gives minima $(21/2,21/2,21/2)$. All other tasks agree with M2's backbone.

| Run | Set | $n$ | $e$ | $r$ | $L$ | $D$ | $J$ | bits |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| C | $B$ | 20 | 7 | 8 | 402 | 421/2 | 2070 | 185 |
| L | $B$ | 20 | 13 | 26 | 301 | 421/2 | 2340 | 245 |
| A | $B^+$ | 22 | 14 | 27 | 313 | 209 | 6845 | 265 |
| R | $B$ | 20 | 16 | 29 | 295 | 421/2 | 295 | 275 |

The following lists specify **all** covers. Unlisted vertices are isolated.

- C uses AddDigit $\to$ Standard and each of Standard, Row, MulDigit, Add, Div, Gcd $\to$ Fraction Sum.
- L uses the union of the following paths and arrows.
  - AddDigit $\to$ Add $\to$ Standard $\to$ Fraction Sum.
  - MulDigit $\to$ Row $\to$ Standard $\to$ To fraction, and MulDigit $\to$ Common Denominator.
  - Div $\to$ Gcd $\to$ Fraction Sum, and Gcd $\to$ Reduce.
  - AcrossZeros $\to$ Borrow $\to$ Subtract, and SubDigit $\to$ Subtract.
- A uses L plus Half $\to$ Benchmark.
- R uses L plus Div $\to$ Divisibility, Div $\to$ To mixed and CompareInt $\to$ Common Denominator.

**Optimality cross-check.** At full $B$ omitting AddDigit, Add, MulDigit, Row, Standard, Gcd or Div
from Fraction Sum preparation gives respectively $70,65,66,63,63,71,74$. Thus these eight vertices
form one atom. C needs one more comparable pair beyond the seven forced pairs, uniquely AddDigit
before Standard at that count. For L seven covers also attain all learning minima within
the atom by rearrangement. The other six links in its contracted support component form a tree with
the atom (64 connected partitions). The four subtraction vertices give 10 connected partitions.
The optional pair gives two when both present. Every winning block passes §2's unique-minimum shortcut.
For A the best values in the four repertoire cases above are $6855,6868,6893,6845$.
The pair costs $20+3+12=35$ and saves $30(3/2)=45$. For L versus R each additional R cover
saves only 2. Joining independent support components always loses at positive edge price.

**Words.** All runs select Emit, Backward, Encode and Decode. C is edgeless. L, A and R each have
exactly Emit $\to$ Backward and Emit $\to$ Decode, saving 4 apiece. In every case $D=67/3$.

| Run | $e=r$ | $L$ | $J$ | bits |
|---|---:|---:|---:|---:|
| C | 0 | 53 | 400 | 20 |
| L | 2 | 45 | 451 | 28 |
| A | 2 | 45 | 761 | 28 |
| R | 2 | 45 | 45 | 28 |

The only other feasible set adds Stack. It needs Emit, costs at least 36 to learn, saves nothing
on other replays and raises $D$ to $70/3$ through fan on both reversals. Apply §1 even at pure $D$.
On both full probes C also minimizes code length since it simultaneously minimizes $n,e$.

**Infeasibility and exhaustive checks.** Set only arithmetic $b_{\rm Compare}=9$. All 32 masks on the five active
identities fail. On the middle input only Common Denominator can succeed, costing at least 10
even with automatic helpers (M1 §7.4). Check this certificate independently.
Exercise the general tree search on §1's hub under C. For the six endpoints take facts 0–2 and callers
3–5. Among oriented trees on these endpoints, 207 realize the required pairs, six attain minimum $r=11$.
The first has covers $0\to1,2\to1$ and $1\to3,4,5$ (three outgoing edges). Keep $z$ isolated.

For words and a fresh arithmetic build retaining only the Compare request ($t=60,b=11$), independently
enumerate every subset and all three states of each unordered pair (either direction or incomparable).
Keep transitive relations, form covers, check M2 and compare full minimum keys for every run. Use cached
exact costs to avoid retracing. Each five-identity test has 4,231 full-set orders. Words admit
$219+1,224=1,443$ across sizes 4 and 5. Compare admits $19+438+4,231=4,688$ across sizes 3–5.
C, L and R select the forced Compare trio. C has no edges, L has MulDigit $\to$ Common Denominator,
R adds CompareInt $\to$ Common Denominator to L. A selects all five with L's edge and Half $\to$ Benchmark.
In C,L,A,R order require $J=(300,321,341,16)$ and bits $(17,21,35,25)$.
These values and full-probe results were checked by read-only exact calculations against the baseline,
including exhaustive small orders and component enumeration on the full arithmetic instance.

## 5. Diagnostic audit and M4

Use [E1 §1](../../E1-mastery-systems-and-cognitive-grounding.md) for the published progression and the
one explicit fraction diagram. Topic adjacency alone establishes no internal edge. Class (a) claims a
representational saving for the stated profiles only. Class (b) identifies a missing general distinction.
Class (c) concerns objectives or conventions outside the supplied tasks.

| Evidence and comparison | Diagnosis |
|---|---|
| Grade 4 §§3.5–6 split widths, §2.3.9 singles out borrowing. L separates Borrow and AcrossZeros but shares Add and Subtract across widths and tools. Grade 5 §2.3.5 and larger products likewise share one Standard loop here. | **(a)** One verified schema covers repeated instances with different traces and peaks. Independent vertices per width would duplicate that procedure. |
| Lessons progress from simple cases to harder ones. The DAG cannot express partial mastery of the same procedure or rehearsal of one iteration before a traversal. | **(b)** Model nested context classes, transfer and the residual cost of coordinating repetitions. Test whether these change attainable preparations. |
| Grade 4 §§4.8–9 distinguish place-value strategies and area models. Standard wins the two product cases within 37, while deliberate Partial Products remains available inside plans. Grades 4–5 division (§§5.10–11, 2.4.7–8) separates strategies and remainders where Div is a bounded lookup. | **(b)** An atomic table or symbolic interface can hide internal methods. Vary primitive granularity and include concrete-to-symbolic transformations with explicit transfer costs. No empirical superiority follows from the winning product route. |
| Grade 4 §6.13 separates both mixed conversions, as do the distinct output contracts here. A also recovers both §6.15 comparison methods. C and L cover the same inputs with one, and A uses the shortcut without making it a gate for other skills. | **(a)** Shared helpers and one general comparator suffice for hard bounds. The second method earns its place only under the extra fluency valuation in these runs. No published benchmark prerequisite is inferred. |
| Grade 4 §6.16 and Grade 5 §3.6 separate modeled and symbolic work. The published diagram gives symbolic unlike addition both a modeled predecessor and symbolic fraction-plus-whole preparation, with a shared modeled ancestor. Our Fraction Sum has only computational ancestry. | **(b)** Test cross-format preparation beyond literal nested calls. A shared ancestor need not enter every numerical execution. |
| Prealgebra §§4.16, 5.17–18 distinguish transformations and equation methods. Shift and Scale are separate, unordered foundations even though one input requires a specific execution order. | **(a)** One pair supports both successful sequences without duplicating a method per route or imposing execution order on learning. |
| Grade placement, estimation, decimal conversion, word problems, trial and error and prescribed cross-multiplication extend beyond these demands. | **(c)** Treat scheduling and named-method requirements as external choices. Add explicit targets before claiming coverage. |
| Math Academy credits component practice separately from readiness. AddDigit can be exercised even when Add has no prerequisite in C. | **(b)** Distinguish exposure and retention from readiness. Time, performance and review credit require additional state if they enter the objective. |

For [M4](../briefs/M4-extensions-and-generalization.md), compare joint and separate optimization first.
For fixed observations on disjoint skill blocks, if each task support lies in one block and no helper
link crosses blocks, feasibility factors and §2 gives additive optima. Shared helpers, cue competition or new bridge routes require recomputation.
On richer theories retest the two critical reductions separately, namely finite effective trace pricing
and simultaneous attainment of component learning minima. History-dependent credit can also break M2's
identification of preparations with mastered sets.
