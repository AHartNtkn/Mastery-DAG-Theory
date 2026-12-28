# M4a. Progressive difficulty within one schema

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `4c356fa`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/4c356fa) · [settled M1–M3](results/representational-move-slice.md) · [E2 §4](../../E2-progressive-difficulty-and-diagrammatic-context.md#4-progressive-difficulty-and-graded-context-classes).

One procedure can warrant two assessed skills. The first can make the second affordable even when
the final repertoire gains no new route from keeping both. The construction below prices that decision.
Its crucial hypothesis is **directional credit for learning**. Downward execution coverage alone would
allow reciprocal learning savings and invalidate M3's component bound as an attainable minimum.

## 1. Skills, execution and forward transfer

Fix the finite effective [M1](M1-specification-and-effort-model.md) specification, exploration, prices
and successful isolated replays $\Pi_h(z)$ unchanged. For each $h\in H=\mathcal H(\mathcal S)$ supply
a finite family $\mathcal D_h$ of decidable feature predicates on successful entries $X_h$.
Use their nonempty extensions, identify equal extensions and require $X_h$ itself. Order by inclusion.
Examples are trip count $\le j$, maximum operand width $\le j$, and zero outgoing carries in a fixed
scan. A trace-derived predicate must specify how to resolve replay variability. No chain is required.

$$
\mathcal H_{\rm prog}=\{(h,C):h\in H,\ C\in\mathcal D_h\},\qquad
U_h(M)=\bigcup_{(h,C)\in M} C,\qquad \sigma(M)=\{h:U_h(M)\ne\varnothing\}.
$$

A vertex records independent certification of one scope. $M$ records those certifications exactly.
Every $z\in U_h(M)$ gets full M1 automaticity of $h$'s own frame, including on nested calls.
Thus $C_1\subset C_2$ gives downward execution coverage without adding a vertex, a prerequisite or
a certification to $M$. Several scopes can cover a union. Schema identity remains M1's canonical typed
tree. The class dictionary, like storage granularity, is a modeling input fixed before optimization.

### What transfers outside the covered entries?

Use one fixed rule throughout. It models identical practiced elements and charges
simultaneously live residual items as in [E2 §4](../../E2-progressive-difficulty-and-diagrammatic-context.md#4-progressive-difficulty-and-graded-context-classes).
The empirical motivation supplies no numerical discount. Record structural sites and dynamic loop
boundaries during M1 replay, before aggregating counts. These annotations neither add events nor change legality.

* A direct $F,P,T$ occurrence has a key consisting of schema, tool, canonical tree address
  (including enclosing branch arms), primitive, represented operands and result. Use effective equality.
  Repetitions at one site may match across iteration indices. A different arm, test outcome or operand
  fails the match. Reserve every $I$ and all computations in loop bounds, traversal expressions
  and stopping tests for coordination.
  They have no transferable key. Only charged events can save work.
* A private slot occupied from acquisition through release can transfer only wholly inside one iteration,
  without crossing another loop boundary, child call or paper transfer. Require a nonempty sequence of
  keyed direct actions in that iteration. Key the holding by schema, tool, storage declaration, acquisition
  and release sites, successive stored values and the ordered sequence of those action keys in the iteration.
  Updates continue the lifetime. All other private holdings stay charged outside coverage.
  In particular a live accumulator spanning iterations stays charged even if every edit matches.
* Write $K(\pi)$ for the set of these keys in the **root frame alone**. Put
  $$
  R_h(C)=\bigcup_{z\in C}\ \bigcap_{\pi\in\Pi_h(z)}K(\pi).
  $$
  Each credited key is exercised on every successful realization of some practiced entry.
  This conservative convention needs no choice of a hidden practice history. One witness suffices for
  repeated use. A child cannot donate its actions to its caller.

For a frame of $h$ given certifications $N$, mask all own direct events and private holdings if
covered. Otherwise mask just occurrences with keys in $\bigcup_{(h,C)\in N}R_h(C)$.
Use the union once even with overlapping scopes. A miss has no successful entry in $X_h$.
Retain autonomous M1 guard trials for the full level only, with its own automaticity. A deliberate nested miss
without that level pays in full. Exhausted routes supply no solution.

With $m_a,m_u$ the resulting indicators of **unmasked** events and holdings, use
$$
A=\sum_{a\in\mathcal A(\pi)}m_a\,p(a)
 +w\max_\xi\left[B(\xi)+\sum_{u\ {\rm private,\ live\ internally\ at}\ \xi}m_u\right]
 +d_W W+d_R R+kN_{\rm attempts}+cJ+sS .
$$
Here $\mathcal A(\pi)$ lists direct $F,P,T,I$ events with M1 prices $p(a)$.
Apply the mask frame by frame, preserving M1's isolated storage convention.
Shared items, paper, matches, transitions and schema switches always remain.
An uncovered loop still pays for every entered measured iteration, every stopping test and unmatched
branch work. The peak falls iff **each** old peak loses some counted item. New interaction can keep
it high. Every replay costs at least $k$. A trace with no further charged novelty need incur no
extra private cost. An unpriced guard cannot itself generate a surcharge.

### Two queries on the same traces

**Open execution.** Require each successful autonomous outer application of $h$ at $z$ to satisfy
$z\in U_h(M)$. Only the full level can initiate an unsuccessful outer guard trial, consuming an attempt.
Nested requests remain deliberate. Price all frames with $N=M$ and add
$$
G=\lambda\sum_v |(\operatorname{cueclass}(h_v)\cap\sigma(M))\setminus\{h_v\}|.
$$
Retrieval precedes guard and scope screening. Each distinct competing procedure counts once even
if inapplicable. Adding another level of a represented schema leaves $\sigma(M)$ unchanged
and excluding $h_v$ excludes all its levels. Thus there is no self-fan. Switches compare trees as well.
Use M1's accepted-route minima $d_x$ of $A+G$, infinite for no route, worst $W_q$ and mean $D_q$.
Coverage grows with $M$. Prices can rise with positive fan.

**Prompted certification.** For $s=(h,C)\notin M$ use all of $M$ for descendants. For the focal
frame use only $N_s(M)=\{(h,B)\in M:B\subsetneq C\}$. Write $A_s$ for this application of $A$ and set
$$
L_s(M)=\max_{z\in C}\min_{\pi\in\Pi_h(z)}A_s(\pi,M).
$$
Fan is suppressed throughout. An independently assessed stage must be teachable with its own
simpler preparations even if a broader or incomparable certification happens to precede it.
This is a conservative readiness guarantee. Actual execution always enjoys downward coverage.
On an expansion, previously covered entries from those simpler levels get full frame credit,
and new entries get only practiced keys. With $\mathcal D_h=\{X_h\}$ throughout, both queries
recover M1 on the respective domains.

## 2. Admissibility and exact construction

For strict orders on $V$ write $P_s$ for strict predecessors, $E$ for covers and
$T(V)\iff\forall q,\ W_q(V)\le b_q$. With M2's positive rational budgets define
$$
\mathcal F_{\rm prog}(\mathcal S,\mathcal D,\theta,t,b)=
\{(V,E):V\subseteq\mathcal H_{\rm prog},\ E=\operatorname{cov}(\prec),\quad
  \forall s\in V,\ L_s(P_s)\le t,\ T(V)\}.
$$

**Theorem 1 (frontier and KST agreement).** $L_s$ is antitone on sets omitting $s$.
All [M2](M2-skills-prerequisites-and-dag.md) frontier, preservation and exact agreement
results hold on the certification labels.

**Proof.** Enlarging $M$ enlarges each eligible set, hence each mask. Direct cost and every
instantaneous load weakly decrease. The peak, minima over fixed replays and maximum over entries
preserve this inequality. Saving is strict iff every formerly worst entry has some replay
below the old bound. The predecessor ideal $P_s$ is the least ideal enabling $s$,
so its test is necessary and sufficient. Linear extensions reach every ideal, and a minimal remaining
vertex extends every proper ideal. Maximal histories take $|V|$ steps. Union and intersection give
a distributive lattice with principal ideals exactly its nonzero join-irreducibles, recovering the
order by finite Birkhoff duality. Covers give the unique minimum presentation. The labeled order
and fixed inputs recover all frontier costs and terminal minima independent of acquisition history.

On attainable $V$, native states reached by single affordable additions within $V$ are accessible
and union-closed by appending the second history's missing steps. They include all DAG ideals.
A native state omitting $s$ enables it iff it contains an inclusion-minimal attainable
set omitting $s$ with $L_s\le t$ (a preparation clause).
If each such clause is unique, its members must precede $s$ in every complete history, so these
requirements are acyclic. Every ideal of their closure is attainable by linear extension.
Conversely, two distinct minimal clauses adjoined separately to $s$ give states whose intersection
is unattainable, since any history there would supply a clause inside both. Thus exact agreement
with a compulsory order is equivalent to intersection closure and to unique clauses. $\square$

**Theorem 2 (strict help and components).** Put $\rho(h,C)=(\operatorname{rank}(h),|C|)$
in lexicographic order. If adding $x\ne s$ strictly lowers $L_s$ then $\rho(x)<\rho(s)$.
For every block $B$ put $l_s(B)=L_s(B\setminus\{s\})$. A chain sorted by $(\rho,\mathrm{id})$
attains all these minima and $|B|-1$ covers simultaneously.

**Proof.** A change must affect a focal mask through a proper subset or a descendant through
a strictly lower interface rank. Both strictly decrease $\rho$ toward the helper, a well-founded
order in $\mathbb N^2$. All possible helpers in the block therefore precede their beneficiary
in the chain. In any weak component $B$, antitonicity gives $L_s(P_s)\ge l_s(B)$ and connectivity
requires at least $|B|-1$ covers. This proves both attainments. Arbitrary covers need not follow
$\rho$. With unrestricted focal execution credit the result is false even on a chain of scopes.
In Probe A the broad skill would cut the narrow cost from 10 to 4 and the narrow cuts the broad
from 31 to 12. Neither first step attains its block minimum. Theorem 1 still holds. $\square$

**Exact optimizer.** As in [M3 §§1–2](M3-optimality-and-construction.md), use a nonzero vector
of nonnegative rational weights and positive task weights. Minimize $J_\omega=\omega_V n+\omega_E e+\omega_L L+\omega_D D$
with $(n,e,r,L,D)=(|V|,|E|,\sum_s|P_s|,\sum_sL_s(P_s),\sum_q\alpha_qD_q(V))$.
Count assessed units and instructions separately. Each learning summand is the guaranteed worst
frontier effort. Break ties by $(n,e,r,L,D,\mathrm{ids}(V),\mathrm{ids}(E))$ as in M3, indexing by
schema enumeration then scope size and sorted context indices in fixed exploration order.

1. Compile the masks above. Cache $L_s$ on proper same-schema sublevels plus **all scopes** of every
   nonroot schema in its replays. Cache task rows on all scopes of schemas sharing any frame cue in
   accepted traces. These supports determine masks, outer legality and fan. M1 aggregate counts alone
   cannot identify the exercised elements.
2. Search repertoires with M3's passing-row propagation, required/allowed branching and strict
   incumbent bounds. For required $I$ and allowed $U$, $l_s(U)$ bounds each required cost below,
   and compatible row minima bound each mean below even with fan. A leaf $V$ passes exactly when
   $T(V)$ and all $l_s(V)\le t$, by Theorem 2 applied to one block. Exhaustion with failed row or
   step witnesses certifies infeasibility.
3. At a passing leaf add to $\omega_V n+\omega_D D$ the exact inner minimum
   $$
   \min_{\mathcal P}\sum_{B\in\mathcal P}
      \left[\omega_E(|B|-1)+\omega_L\sum_{s\in B}l_s(B)\right],
   \qquad l_s(B)\le t\quad(s\in B),
   $$
   over partitions, including the empty partition for empty $V$. The component bounds prove necessity
   and the chains prove sufficiency. Link each skill to each label in its learning support.
   Split disconnected blocks of this undirected graph since costs persist and covers fall.
   Contract pairs forced together by $l_s(V\setminus\{x\})>t$ for $x\ne s$.
4. Retain all minimizing partitions with fewest covers. Each winning component must be a tree since
   a chain can attain the bounds. Enumerate all tree orientations per block with predecessor prices
   $\le l_s(B)$ for $\omega_L>0$, otherwise $\le t$. Minimize $(r,L,\mathrm{ids}(E))$ locally and
   combine by sums and sorted merge, which preserves comparisons at equal list lengths. Compare full
   keys across leaves and validate. M3's forced-pair shortcut uses $\rho$ in place of rank.

Thus the partition and tree search lifts intact with the new observations and supports. It terminates
and selects the global optimum. **Dominance** still requires checking learning. If omitting $v$ preserves
$T$, weakly improves each mean and leaves every surviving $L_s(P_s\setminus\{v\})=L_s(P_s)$,
chain the remainder of each old block $B$. Each survivor costs $l_s(B\setminus\{v\})\le L_s(P_s)$
by antitonicity. Covers cannot increase and learning falls by at least $k$.
The smaller graph wins at latest on $n$. A repertoire prune needs this guarantee for all relevant
orders and a feasible witness. Terminal subsumption alone fails this test in Probe A.

## 3. When to split and when to factor

**Theorem 3 (split versus merge).** Let $a=(h,C_1)$, $b'=(h,C_2)$ with $C_1\subsetneq C_2$.
At a fixed attainable background $P$ omitting both write
$u=L_a(P)$, $v=L_{b'}(P)$, $v'=L_{b'}(P\cup\{a\})$ and $\delta=v-v'\ge0$.
The two-step sequence rescues this step exactly when $\max(u,v')\le t<v$.

Compare an order omitting $a$ with $P_{b'}=P$ to the order inserting $a$ immediately below $b'$ with $P_a=P$,
inheriting all successors of $b'$ and no other relations except those forced by transitivity.
Assume both graphs pass and all surviving step costs except $b'$ agree. The split wins strictly iff
$$
\omega_L\delta>\omega_V+\omega_E+\omega_L u .
$$
The reverse strict inequality favors merging and equality selects the merge on $n$.

**Proof.** The step tests give the first claim. The new vertex redirects all incoming covers
of $b'$ to itself and adds one cover. Terminal costs agree because $C_2$ covers $C_1$,
$R_h(C_1)\subseteq R_h(C_2)$ and the cue projection is unchanged. Every affected successor already
has $b'$ as a predecessor. This subsumes $a$ for nested use. A same-schema successor with
$C_1\subsetneq C_3$ and $C_2\not\subsetneq C_3$ could credit $a$ alone. Hence the displayed test
assumes unchanged costs on other surviving steps, as holds when $C_2=X_h$ and there are no
other levels of $h$. Then learning changes by $u-\delta$.
More generally let $j$ be net additional covers and $g$ total savings over **all** surviving
steps, allowing changed preparations. For any redesign adding only $a$ and keeping $b'$ the strict test becomes
$\omega_L g>\omega_V+j\omega_E+\omega_L L_a(P_a)$ by subtraction. $\square$

**Global test.** For any allowed dictionary $Y$ let $m(Y)$ be the minimum of
$\max_{s\in V}l_s(V)$ over $V\subseteq Y$ with $T(V)$ (empty maximum zero, empty minimum infinity).
For the whole-schema dictionary $Y_0$ and enlarged $Y_1$, rescue is exactly
$m(Y_1)\le t<m(Y_0)$ by Theorem 2. If only $a$ is added and $b'$ is forced, every rescue
uses $a$. To establish a compulsory progression also check that no passing history reaches
$b'$ without $a$ in a feasible repertoire. In particular $L_{b'}(Y_1\setminus\{a,b'\})>t$
suffices. An intermediate step in the order can still make the relation indirect.

For globally optimal selection compare the minimum full keys from §2 with and without $a$,
taking infeasible minima as infinity. With $b'$ forced, strict scalar comparison is necessary
and sufficient for strict improvement or strict domination of the entire two-level repertoire
family. Equality favors the smaller $n$ when sizes differ. If the specific cover matters, compare
orders containing it to their complement by finite order enumeration. Local thresholds alone
cannot settle changed routes, other beneficiaries or alternative prerequisites.

**Proposition (helper equivalence).** Match the restricted level to a callable helper and
the broad level to its caller by a label bijection fixing the other skills. For identical tasks
and prices, equality of all single-step readiness and per-input feasibility tests over all masks
and positive rational thresholds is equivalent to equality of the $L_s(M),d_x(M)$ tables.
Indeed a differing pair is separated by the smaller finite price, including against infinity.
Equal tables transport native states, admissibility and objective values by substitution,
and the selected graph under transported indices. A sufficient trace test pairs entries and
replays with equal masked direct totals, peaks and overheads for every background, and pairs
open routes preserving legality and total price including fan. A callable helper can implement
the same savings if its frame masks reproduce the practiced work and residual costs under this test.
Include its own assessment, autonomous coverage and every new match, transition and switch.
In M1, AcrossZeros can affect Borrow through a request. Without a call on any focal replay,
a distinct lower-rank schema cannot change prompted cost at all. Hence the strict saving in
the call-free loop below cannot be reproduced by any existing helper. Factoring changes the
presentation and may also enable independent reuse by other callers.

## 4. Exact contract for `scripts/verify_m4a.py`

Use M1 defaults $\theta=(2,1,1,1,3,1/2,1/2,1,1,1,1/2)$, mental tools, uniform masses,
one outer attempt, $\alpha_q=1$, balanced $\omega=(1,1,1,1)$ unless specified. Re-explore
each profile. Give every schema its full scope and only the extra scopes specified below.
Use rational arithmetic. Generate all prerequisites by optimization.

### A. One bounded affine update schema

On residues modulo 5 and a positive trip count $n$, return $x_n$ for $x_{j+1}=2x_j+1\bmod 5$.
Use one rank-zero tree. Acquire the seed in one shared slot. In each measured structural iteration,
double modulo 5 by one $P$ into a private scratch slot while retaining the state, consume scratch
in a second $P$ adding one modulo 5 and update the shared slot. Return by consuming that slot.
Use all five $(x,1)$ and $(0,8)$, narrow $a$ given by $n\le1$, full $b'$, target bound 4.

The long input visits $0,1,3,2$ twice as update inputs. All 16 edits and eight scratch
lifetimes match single steps. Fresh cost is $1+3n+3\cdot2$, giving 10 and 31.
After $a$, short entries cost 4 and the long one costs $1+8+3=12$ with peak one.
With $b'$ every open minimum is 4 even alongside $a$. Assert the following optima.

| $t$ | Weights | Whole only | Graded winner | Graded $(n,e,r,L,D,J)$ |
|---|---|---|---|---|
| 12 | balanced | infeasible | $a\to b'$ | $(2,1,1,22,4,29)$ |
| 31 | balanced | $J=36$ | $a\to b'$ | $(2,1,1,22,4,29)$ |
| 31 | $(100,10,0,0)$ | $J=100$ | $b'$ alone | $(1,0,0,31,4,100)$ |

Certify every mask omitting $b'$ by the uncovered long input. Whole alone needs 31.
The split saves 19 on expansion against 10 for preparation and two balanced structure units.
Compression prices the chain at 210. Of six subset–order pairs, one passes at 12 and four at 31.
At 11 even the graded problem fails. Check that certification of $a$ still costs 10 given $b'$.
As a cue mismatch control restrict $a$ to $(0,1)$ alone, keeping the entire profile.
Only two long-run iterations match. Twelve edits remain and the peak stays two,
giving $1+8+12+6=27$ on the long entry.

### A control. Width and regrouping

Use only the existing mental Add task with the following profile. Let $g$ be full AddDigit.
Compare proper Add scopes $W$ (width at most two) and $Z$ (zero outgoing carries).

| Input | Width | Carries | Shared peak | Fresh | Given $g$ | Given $g,W$ | Given $g,Z$ | Both trees full |
|---|---|---|---|---|---|---|---|---|
| `12 + 26` | 2 | 0 | 1 | 13 | 9 | 7 | 7 | 7 |
| `47 + 86` | 2 | 2 | 2 | 16 | 12 | 10 | 12 | 10 |
| `312 + 126` | 3 | 0 | 2 | 21 | 15 | 15 | 12 | 12 |

Count a final outgoing digit in the carry feature. Only a retained carry adds storage.
The shorter regrouping case ties the wider carry-free peak. Add's direct work here consists
only of $I$ events. Neither scope transfers those outside coverage or masks AddDigit.
Given $g$, $Z$ lowers worst prompted cost from 15 to 12 through coverage, $W$ leaves 15,
and neither reduces shared load. With both trees full assert $(W_q,D_q)=(12,29/3)$.

### B. Word control

Use the existing Encode tree on `aa`, `bb`, `aabbaabb` and the original Decode task with Emit.
Set bounds 1 and 8 respectively. Grade Encode by single run $a$ and full $b'$.
Fresh Encode costs $1+3n+3$ at length $n$, giving 10, 10, 28. On the long word all eight
edits match, including start at the same site on a new run. Five tests match. Three changed-letter
tests remain, as do eight entries and the private run spanning iterations. Hence expansion costs
$1+8+3+3=15$. Check Emit costs 2 and Decode's two prices $(18,19)$ become $(14,15)$
given Emit. Open costs are uniformly 1 and 8 with the full levels and Emit, giving $D=9$.

At both $t=15,28$ require precisely $a\to b'$ and Emit $\to$ Decode on four vertices,
$(n,e,r,L,D,J)=(4,2,2,42,9,57)$. Whole only is infeasible at 15 and scores 58 at 28
with $(3,1,1,45,9)$ and just Emit $\to$ Decode. Independently enumerate every subset
and irreflexive transitive relation, derive covers, reprice every frontier and compare the full
winning key to partition and tree search. Of 318 graded pairs expect 20 and 238 admissible,
respectively. Of 32 whole pairs expect 0 and 19. Check every block's sorted chain against its
individual minima. At 15 the nine ideals equal the native states. At 28 all 16 subsets are native.

Finally isolate the original mental Reverse task. Master Emit and both length-at-most-two and
full Backward. Its `ab` route has $(A,G)=(4,0)$. Adding full Stack gives $(4,1/2)$.
On Stack's `ab` route assert $(10,1/2)$ despite both Backward levels. This checks distinct
competitor counting in both directions.
