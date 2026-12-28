# M4b. Diagrammatic reasoning and cross-representation preparation

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · baseline [`82cf747`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/82cf747) · [E2 §§2–3](../../E2-progressive-difficulty-and-diagrammatic-context.md#2-diagramaticmaximaliism-repository-findings) · [settled M1–M3](results/representational-move-slice.md).

## 1. Views, readers and conversions

Keep the finite effective M1 class, including its profile, grammar, storage, rank and attempt bounds.
A subject may be a history, its effect or a resulting state. Name the required distinctions before choosing a view.

- $\mathcal T$ supplies the typed subjects, laws, side conditions and interpretation of the relations to be observed.
- $\mathcal R$ supplies a view $r$ as a tagged M1 format with decoder, a computable visible projection $p_r$
  and a finite alphabet of bounded readers on the visible data. Include the visible query address in $p_r$.
  The represented source can retain a witness for semantic checking. Only the projection reaches the reader.
- $\mathcal Q$ fixes each profile, tool, attempts, canonical outputs and relation $C$ on decoded inputs and answers.
  For lossy displays, check against the original subject, e.g. keep source–display pairs with checked consistency.
  A task asking only about the display itself can have a different answer.

Require every guard, choice policy, prompt access and history observation of a view-only procedure to factor
through visible data and its own prior actions. Neither hidden witnesses nor the semantic checker are reader inputs.
Declare typed locate, trace, align, compare, construct and update operations with checkable effects.
Charge a lookup $F$, mental edit $P$, test $T$ or iteration $I$ as applicable, with explicit lifetimes for
cursors, matches and suspended items, and $W,R$ for paper transfers. Structural packing can be free.
Reading a relation off the display requires an event even when the mark is already present.
M1 automaticity applies to direct work and private holdings. Shared alignment, matches and transfers still cost effort.

A construction must meet its guarded geometric or structural postcondition. On partial diagrams an inference
must hold in **every** compatible realization. A case split must cover them, and an update must preserve
all possibilities warranted by the premises. Supply effective checks or checked certificates on reached data.
Thus an incidental crossing licenses no inference. These are the distinctions behind Hyperproof, Shin and
Jamnik in E2 §3. A proof about an entire domain requires a warrant over that domain.

**Proposition 1 (fibre soundness and computational separation).** Write
$Y_x=\{y\in L_o:K_q(y)\land C(d_i(x),d_o(y))\}$ for acceptable represented answers.
A deterministic answer function of the visible data exists on $X_q$ iff
$$
\forall a\in p_r(X_q),\qquad \bigcap_{x\in X_q:\ p_r(x)=a}Y_x\ne\varnothing .
$$
For exact answers with unique canonical syntax and total specification, this is precisely the pair test.
A disjoint pair rules out every view-only deterministic procedure at every mastery level and budget.
Even faithful views of the same effect can have different prices, feasibility thresholds and optimal DAGs.
Opposite conversions need not have equal costs, guards or learning requirements.

**Proof.** The value returned at $a$ must belong to every indicated set. Conversely select a common
answer for each of the finitely many observed values and use that table. For singleton sets pairwise
agreement gives constancy. For general M1 relations, $\{1,2\},\{2,3\},\{1,3\}$ on one fibre meet
pairwise but have empty intersection. See [preservation §1](../../../results/preservation-and-prerequisites.md#1-exact-recovery-preservation-criterion-for-representations)
and DiagramaticMaximaliism ch. 1. The table establishes informational sufficiency only.
An executable witness must also lie in the grammar and meet the prices. In particular, M1's per-input
minimum over open routes alone cannot certify one uniform decoder. Check fibres before allowing a view-only
claim, and verify the actual policy on the whole profile. For a uniform view-only target, compile one
prompt per visible value, sum its masses and require the conjunction of source answer checks in its
fibre. This is decidable by finiteness. One accepted route per such prompt now gives a uniform choice
on that fibre, with the same worst and mean as repeating the chosen route on its sources. An empty
intersection certifies structural infeasibility even before route search.

For an invariant $g$, type a conversion $r\to r'$ by its source domain, destination normal form and
$g_{r'}(y)=g_r(x)$, with any additional fidelity obligations. Reversing the types requires its own
production, guard, cue, reader plan and successful replays. An inverse on a finer invariant can fail
the fibre test even when both directions preserve $g$. Each direction enters M1 exploration independently.
Section 5 exhibits unequal prices for endpoint conversions and opposite optimal reader choices with fixed
theory and prices, proving the separation (DiagramaticMaximaliism ch. 6, Larkin and Simon, Duval). $\square$

## 2. Prompted preparation

Compile $H=\mathcal H(\mathcal S)$, contexts and traces exactly as in M1. A route using a diagram pays
for its actual frames, including any conversions. To model preparation for an unchanged procedure, supply
$\mathcal P$ after this compilation. For each $v\in H$ give a finite list of records $(B,g,\delta)$ with

- $\varnothing\ne B\subseteq H\setminus\{v\}$ a sufficient background for this credit,
- $g$ a finite list of paired source and destination observations with effective maps to a common
  invariant, checked for equality on each listed pair (e.g. a bar count and a scaled numerator), and
- $\delta\in\mathbb Q_{\ge0}$ a proposed saving in prompted effort units.

The alignment explains the comparison. Neither its efficacy nor the magnitude follows from $\mathcal T$.
These are modeling inputs, as in E2 §§3 and 5. Records grant no permission to execute a move and impose no edges.
Take the largest applicable offer, with combined effects expressed by records for unions.
For $v\notin M$ and $\pi\in\Pi_v(z)$ put
$$
\begin{aligned}
d_v(M)&=\max(\{0\}\cup\{\delta:(B,g,\delta)\in\mathcal P_v,\ B\subseteq M\}),\\
A_v^p(\pi,M)&=\max\{A(\pi,M\cup\{v\}),\ A(\pi,M)-d_v(M)\},\\
L_v(M)&=\max_{z\in X_v}\min_{\pi\in\Pi_v(z)} A_v^p(\pi,M).
\end{aligned}
$$
The first term is a counterfactual floor on the **same** trace. Strict rank descent excludes another
$v$ below the root. The credit can therefore cover at most the root's direct work and the actual peak
saving from its private load. Child work, shared load, transfers and coordination survive, including $k>0$.
An empty list recovers M1. An offer is nondecreasing in mastery. Both arguments of the maximum are
antitone by M1, so fixed-set extrema preserve antitonicity and rationality of $L_v$.
Open solving still uses precisely M1's $A+G$, legal outer membership, tools and cue competitors.
At fixed $V$ it is invariant under all changes of $\mathcal P$. No preparation record creates a call.

Define $u\to_{\rm help}v$ for distinct labels iff some $M\subseteq H\setminus\{u,v\}$ satisfies
$L_v(M\cup\{u\})<L_v(M)$. This includes both nested help and preparation after all caps and extrema.
Write $A_v^+$ for the incoming neighbors. A non-neighbor has zero marginal effect at **every**
background by antitonicity. Stripping such labels one at a time gives $L_v(M)=L_v(M\cap A_v^+)$.
This finite test uses no budget. Help can be reciprocal even though execution ranks descend.

## 3. Structural boundary

Keep M2's strict order on $V\subseteq H$, full predecessor sets $P_s$ and Hasse edges $E$.
Require $L_s(P_s)\le t$ for all $s$ and $T(V)$, meaning each terminal worst cost $W_q(V)\le b_q$.
Let $\mathcal K$ consist of sets reached from $\varnothing$ by single additions with $L_s(M)\le t$,
and $\mathcal K|_V=\mathcal K\cap 2^V$. Only the chosen prerequisite order constrains permitted steps.

**Theorem 1 (frontiers, preservation and KST).** All three settled M2 results hold relative to the
augmented data, including when the help graph has cycles.

**Proof.** In an ideal $M$, an absent $s$ is permitted iff $P_s\subseteq M$.
The ideal $P_s$ itself permits $s$ and maximizes its prompted price by antitonicity.
Thus the predecessor tests are necessary and sufficient. Additions preserve ideals and a linear extension
of any ideal reaches it. Every proper ideal admits a minimal remaining element, so maximal histories
finish in $|V|$ steps. Union and intersection give a distributive lattice. Every ideal is the union of
its principal ideals, each join-irreducible since any union containing its generator contains the whole
principal ideal in one summand. This recovers the order by finite Birkhoff duality. Every DAG presentation on these vertices
needs each cover and the covers generate the order, giving unique minimum edges.

Consequently the labeled order recovers attainable ideals, permitted frontiers and prices there, and
terminal per-input minima, worst costs, means and faithfulness from the fixed data. Equal closures
agree, histories reaching one set agree, and tied executions need no record. Affordable steps may be
forbidden. Terminal performance is required only at $V$.

Native histories give accessibility by their last step. Append the missing steps of a second history
to a first in order. Each new background contains the original one, proving union closure.
On attainable $V$ this gives a learning space containing every feasible order's ideals on $V$.
For $s\in V$, take the inclusion-minimal attainable backgrounds in $V$ omitting $s$ and affording it.
Such clauses exist by a history of $V$. At an attainable background omitting $s$, affordability is
equivalent to containing a clause by finiteness and antitonicity.

If each clause $B_s$ is unique, every attainable set containing $s$ contains $B_s$ by its history.
Thus $x\in B_s$ implies $B_x\subseteq B_s$ since $B_s$ is attainable. These predecessor lists are
irreflexive and transitive. Every ideal is attainable by its linear extension, giving equality and
uniqueness by the lattice result. Conversely, distinct clauses $B,B'$ for $s$ give attainable
$B\cup\{s\},B'\cup\{s\}$ whose intersection cannot be attained. The step introducing $s$ would
supply a clause inside $B\cap B'$, contradicting minimality. Hence intersection closure, unique
clauses and exact compulsory-order agreement are equivalent. $\square$

**Theorem 2 (acyclic lift).** For a nonempty block $C$ write $l_s(C)=L_s(C\setminus\{s\})$.
If the induced help graph on $C$ is acyclic, all these minima and $|C|-1$ covers are simultaneously
attained. For acyclic help on $H$, [M3 §§1–2](M3-optimality-and-construction.md) apply with help
supports and help height in place of replay supports and execution rank for order construction.

**Proof.** Take $\eta(s)$ to be the longest directed path length ending at $s$ in the finite DAG.
Extending a longest path proves strict increase on every help edge. Chain $C$ by increasing
$(\eta,\mathrm{id})$. Every internal helper precedes its beneficiary, so support restriction gives
$l_s(C)$ at every step. Connectivity needs at least $|C|-1$ covers and the chain has exactly that many.
Thus feasibility is equivalent to all $l_s(C)\le t$ and the feasible minimum learning sum is their sum.
The argument also works with a height computed only on $C$. $\square$

**Theorem 3 (reciprocal boundary and generalized component lemma).** For a nonempty block $C$ let
$L^*(C)$ minimize $\sum_i L_{v_i}(\{v_1,\ldots,v_{i-1}\})$ over permutations of $C$ with every
summand at most $t$. Use $+\infty$ for no feasible permutation. The exact minimum of edge and learning
charges for a single weak Hasse component on $C$ is
$$
c^*(C)=\omega_E(|C|-1)+\omega_L L^*(C)
$$
when feasible, and $+\infty$ otherwise, including at $\omega_L=0$.

**Proof.** Every predecessor of a vertex lies in its component. In any linear extension each prefix
before a vertex contains its predecessors, so each price weakly decreases by antitonicity. The resulting
chain is feasible whenever the order was, and has the connectivity minimum of covers. Conversely an
optimal feasible permutation as a chain attains both bounds. This proves the formula for nonnegative
weights. For acyclic induced help, Theorem 2 gives $L^*(C)=\sum_s l_s(C)$ whenever all minima pass,
and infinity otherwise. Cycles can obstruct equality.

Indeed §5 realizes two readers $u,v$ with unprepared prices $(10,12)$ and fully helped prices $(7,8)$.
Each helps the other strictly. Either first step exceeds its individual lower bound. At $t=12$ the
two chains cost $18,19$ in learning and the antichain costs $22$, all above $15$. At $t=8$ both
individual minima pass yet no first step exists. This is a mutual-bootstrap deadlock. $\square$

## 4. Exact constructor

**Subset DP (Held–Karp).** Set $F(\varnothing)=0$. In increasing subset size compute
$$
F(S)=\min_{\substack{s\in S\\ L_s(S\setminus\{s\})\le t}}
\left[F(S\setminus\{s\})+L_s(S\setminus\{s\})\right].
$$
The empty minimum is infinite. Splitting at the last step and appending it back proves by induction
that $F(C)=L^*(C)$, finite iff $C\in\mathcal K|_C$. A history ending in $C$ uses only its members.
The §3 deadlock leaves both singleton entries infinite, hence also the pair. Store a minimizing last step
for a witnessing chain. A block of size $m$ takes $O(m2^m)$ learning evaluations and $O(2^m)$ entries.
Use Theorem 2 instead whenever the induced graph is acyclic, returning infinity on any step failure.

Use M3's $n=|V|$, $e=|E|$, $r=\sum_s|P_s|$, $L=\sum_sL_s(P_s)$ and $D=\sum_q\alpha_qD_q(V)$.
Minimize $J=\omega_V n+\omega_E e+\omega_L L+\omega_D D$ with M3's nonzero nonnegative rational
weights and positive task weights. Break ties by $(n,e,r,L,D,\mathrm{ids}(V),\mathrm{ids}(E))$
using sorted indices and sorted ordered cover pairs in fixed M1 enumeration order.

1. **Compile.** Cache prompted tables over the union of nonroot replay labels and record backgrounds
   for each root. These bits determine both trace prices and offers. Compare masks differing by one bit
   to obtain $A_s^+$. Keep M3 task tables on the union of cue classes of all frames of accepted traces,
   including nested attempts. Enforce actual outer membership and fan. Preparation adds no task bits.
2. **Repertoire.** Start at required $I=\varnothing$, allowed $U=H$. In increasing support size list each
   task's passing masks compatible with $I,U$. Force their intersection and forbid support bits outside
   their union. Recheck compatibility at each node. Reject conflicts, empty lists or $l_s(U)>t$ for
   $s\in I$. Branch absent then present on the first undecided index. Prune only for a strict excess
   over incumbent $J$ of
   $$\omega_V|I|+\omega_L\sum_{s\in I}l_s(U)+\omega_D\sum_q\alpha_q\min_{\text{compatible passing rows}}D_q.$$
   Every completion projects to such rows and $P_s\subseteq U\setminus\{s\}$, proving the bound
   without open monotonicity. At $I=U=V$ require $T(V)$ **and** $F(V)<\infty$.
   This is exact by linear extension and the witnessing chain. For infeasibility return the exhausted
   tree with masks, propagations and failed inequalities or rows. For unreachable leaves supply the
   recomputable subset table or reachable masks closed under every affordable addition in $V$,
   containing $\varnothing$ and excluding $V$. No incumbent pruning occurs in an infeasible run.
3. **Partitions.** At fixed $V$ add to $\omega_V n+\omega_D D$ the minimum of $\sum_C c^*(C)$
   over partitions into feasible blocks, with empty sum zero. This is exact by Theorem 3 and disjoint
   union. Split across undirected help components in $V$ and require each block to induce connected
   help. Indeed, restricting a feasible permutation to disconnected parts preserves each prefix price
   by support restriction. Separate chains save covers, winning on scalar or size.
   Contract every pair $x\ne s$ with $l_s(V\setminus\{x\})>t$ into one partition atom since
   $x\prec s$ is then compulsory. Place successive atoms in any existing or one new block.
   With $m$ vertices placed in $d$ blocks, $m-d$ lower-bounds final covers. Use also $\sum_s l_s(V)$
   over the entire component as a learning lower bound. Retain all minima of $(\sum_C c^*(C),e)$
   per component, pruning strictly worse lower pairs. Here $e=\sum_C(|C|-1)$ since the chain
   replacement wins against extra covers by price or tie-break.
4. **Trees.** For each retained block enumerate undirected trees by assigning each nonleast vertex
   a parent so all paths reach the least index. Orient each edge independently, including the trivial
   singleton case. Every orientation is acyclic with precisely those covers by uniqueness of paths.
   Compute full predecessors. Require every $L_s(P_s)\le t$ and, **only when** $\omega_L>0$,
   $\sum_s L_s(P_s)=F(C)$. Minimize $(r,L,\mathrm{ids}(E))$ locally. A minimizing chain witnesses existence.
   At zero learning weight a cheaper chain in learning may lose on $r$. Never impose a help direction
   on an arbitrary cover.

   **Acyclic shortcut.** Use $u_s=l_s(C)$ for positive learning weight and $u_s=t$ otherwise.
   Individual caps are now equivalent to the preceding tests by simultaneous attainment.
   Transitively close $x\prec s$ forced by $l_s(C\setminus\{x\})>u_s$, $x\ne s$, obtaining
   predecessors $R_s$. Find all smallest additions $X_s\subseteq(C\cap A_s^+)\setminus R_s$
   with $L_s(R_s\cup X_s)\le u_s$. Any passing order needs at least $\sum_s(|R_s|+|X_s|)$
   pairs by support restriction. If each minimum is unique and the resulting lists define a strict
   order with tree covers, equality uniquely determines it. Otherwise enumerate trees as above.
5. **Merge and certify.** Add numerical terms and merge sorted lists over blocks, comparing all retained
   alternatives and then full keys across repertoires. Local optimization suffices because merging a
   common disjoint list preserves equal-length lexicographic comparisons at the first differing member.
   Validate covers, ideals' predecessor tests, terminal minima and the full key afresh. The bounds above
   exclude no winner. Finite tables, subsets, partitions and orientations give termination and the unique
   tie-selected optimum, with Theorem 1's guarantees. The subset bound concerns the inner learning
   problem alone. Tree reconstruction and partition search can still require exponential enumeration.

## 5. Verification contract for `scripts/verify_m4b.py`

Use `observe`, successful isolated replays, `Accounting.work` for both masked terms and unchanged `solve`.
Use M1 default prices $(2,1,1,1,3,1/2,1/2,1,1,1,1/2)$, mental, one outer attempt, uniform
profiles, unit task weights and balanced $\omega=(1,1,1,1)$ unless specified. Use exact rationals.
All productions below are rank zero, without loops, paper or child calls. Each successful frame has
one match. Retain named items in slots until consumed, updating in place. Emit final outputs directly.
Only the listed productions are offered. Derive $H$ and every edge.

For each two-candidate optimization independently enumerate the empty order, both singletons and
all three strict orders on the pair. Use `MasteryDAG` for closure and covers, check every ideal's
frontier with the new $L$, reprice all task inputs and compare the full minimum key or infeasibility
against the constructor. Check support masks, DP against both permutations, and replay certificates.
Baseline checks used in-memory M1 traces and independent order enumeration. The extended constructor
and verifier are implementation contracts.

### A. Permutation views

Use histories `e,s,t,ss,st,ts,tt` with `e` empty. Apply adjacent position swaps $(12),(23)$ left to
right. Let $p(i)$ be the exit of token $i$. Wiring $W$ draws the word as successive crossing layers
with identifiable strands and ordered exits. Cycle $C$ draws the directed arcs $i\mapsto p(i)$,
including loops, encoded in source order. Both decode to $p$. Use all seven words for $W$ and
each of the five distinct endpoint tuples once for $C$. Of these two, only $W$ retains actual history.

Test $I=[p(1)>p(2)]$ and $F_1=[p(1)=1]$. Forward tracing and querying the arrival at position 1
agree for `e,s,t` since each permutation is involutive. For `st` the tuple is $(3,1,2)$, giving
$3$ versus $2$ (E2 §2, `translation-exercises.md`). For `ts` it is $(2,3,1)$.
The count projection gives $(1,1)$ for both. Reject endpoint recovery and $I$ on that fibre at
any budget. Both are three-cycles, so orbit membership alone would miss the conflict.
Check the three-set relational counterexample in §1 as well.

Declare each bounded locate or follow as one $P$. The peaks below are (shared, private) simultaneous
counts. The final columns are unprepared $L$ and singleton open $W_q=D_q$.

| Move | Reader plan | Events | Peak | Learn | Open |
|---|---|---|---|---:|---:|
| $W_I$ | Locate exits of strands 1 and 2, hold second privately, compare | PPT | (1,1) | 10 | 4 |
| $C_I$ | Locate each source then follow into same slot, retain both successors, compare | PPPPT | (2,0) | 12 | 7 |
| $W_F$ | Locate entrance 1, trace strand, retain entrance and exit, compare | PPT | (2,0) | 10 | 7 |
| $C_F$ | Locate vertex 1, test loop | PT | (1,0) | 6 | 4 |
| $W\to C$ | For each source unrolled, locate, trace, draw arc from held pair and emit | 9P | (2,0) | 16 | 7 |
| $C\to W$ | As $C_I$ through both successors, then lookup canonical word | PPPPF | (2,0) | 13 | 7 |

Use separate typed requests with distinct cues. The forward guard admits all listed words.
The reverse table on the first two successors returns the shortest representative among `e,s,t,st,ts`
on this image. Check endpoint round trips and that `ss,tt` return `e`. Recovering their original history
from $C$ is impossible. Test the two reads and both conversions against independently composed swaps.

For each predicate separately offer the two competing readers on consistent paired $(W,C)$ prompts
over the seven words, with distinct cues, no preparation, $t=12,b=7$. Each reads only its own panel.
The singleton scores (wiring, cycle) are $(15,20)$ for inversion and $(18,11)$ for fixed point.
The two-reader repertoires cost at least $28$ and $22$ respectively. Thus the optimal DAGs select $W_I$ and $C_F$.
On isolated panels at $b=7$, $t=10$ admits only wiring for inversion and $t=6$ only cycle for fixed point.

**Reciprocal run.** Use just the two separate inversion requests in order $u=W_I,v=C_I$, $b=7$.
Each forces its own reader. Align the ordered exit comparison and offer $3$ toward $u$ from $\{v\}$
and $4$ toward $v$ from $\{u\}$. Check both strict help edges, $D=11$ and Theorem 3's prices.
At $t=8$ certify that only $\varnothing$ is reachable and that both individual minima pass.
At $t=12$ the DP entries for $\varnothing,u,v,uv$ are $0,10,12,18$. Scores for $u\to v$,
$v\to u$ and the antichain are $32,33,35$. The winner has $(n,e,r,L,D)=(2,1,1,18,11)$.
At $t=10$ only that chain passes. At $t=12$ with $\omega=(1,0,0,0)$ the cover tie selects the antichain.

### B. Fraction bridge

Use one addition interface on printed $(a,b,c,d)$ for $a/b+c/d$, with optional labeled unit bars.
Accept a positive integer pair $(N,D')$ iff $D'=bd$ and $N/D'=a/b+c/d$. This fixes product-grid
syntax. Give two requests, both $b_q=3/2$. The illustrated request has $1/2+1/3$ with output $(5,6)$.
The unfamiliar symbolic request has only $2/5+1/4$ and $1/3+2/7$, giving $(13,20),(13,21)$.
Use exactly these inputs. Each bar for $a/b$ has cells $[i/b,(i+1)/b]$ marked iff $i<a$ for
$0\le i<b$, and likewise for $c/d$. The observed schemas in order share the addition cue.

- **Model $m$.** Test presence, missing immediately on bare prompts. Test alignment against the labels,
  common whole and equal cuts. Refine each panel by the other's cell count, repeating each mark bit
  accordingly. Join shaded cells into a single left-packed grid of the same length, then read
  (marked count, length). The sum fits one whole on this profile. Two tests and four bounded edits,
  two private grids at peak, give $L_m=1+6+6=13$.
- **Symbolic $s$.** Read only printed operands. Use six arithmetic facts in order, retaining $h=bd$,
  computing $h/b$ then replacing it by $a(h/b)$, computing $h/d$ then replacing it by $c(h/d)$,
  adding the two scaled numerators and returning the sum with $h$. Three private slots at peak give
  $1+12+9=22$. This works unchanged on all three inputs. The illustrated request makes the model
  observable without requiring it. The bare request forces $s$.

Align subdivision multiplicities with $h/b,h/d$ and marked counts with scaled numerators.
Offer $18$ toward $s$ from $\{m\}$ only, so $L_s(\{m\})=4$. This illustrative transfer hypothesis
implements the E2 §3 fading question. Unfamiliar means absent from the illustrated profile.
Verify the same prompted prices $22,4$ using just the bare contexts.
Check that every accepted bare trace has just $s$ and six facts, with $A=1$ when mastered.
Both requests have worst and mean $1$ with $\{s\}$ and $3/2$ with both. The increase is fan $1/2$
even where the model guard would fail. Toggling preparation at fixed repertoire preserves all solving traces and prices.

| Step budget and weights | Feasible orders | Winner | $(n,e,r,L,D)$ | $J$ |
|---|---:|---|---|---:|
| 13 balanced | 1 | $m\to s$ | $(2,1,1,17,3)$ | 23 |
| 22 balanced | 4 | $m\to s$ | $(2,1,1,17,3)$ | 23 |
| 22 compression $(1,0,0,0)$ | 4 | $\{s\}$ | $(1,0,0,22,2)$ | 1 |

At 13 the symbolic singleton fails $22>13$. With zero credit the pair also fails and no repertoire
works. At 22 the other balanced scores are $25$ for symbolic alone, $40$ for the antichain and
$41$ for $s\to m$. Tightening both target bounds to 1 at step budget 13 makes the prepared pair
fail on fan and leaves no solution. These are conditional price comparisons, without a claim about acquisition.
