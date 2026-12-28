# M2. Skills, prerequisites and faithful mastery DAGs

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical specification** · baseline [`c88002b`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/c88002b) · [M1](M1-specification-and-effort-model.md) §§1–6 · [E1](../../E1-mastery-systems-and-cognitive-grounding.md) §§1–3.

## 1. What counts as a skill

Fix any M1 specification $\mathcal S$, its finite candidate set $H=\mathcal H(\mathcal S)$, admissible rational prices $\theta$,
a positive rational step budget $t=\tau_{\mathrm{learn}}$ and positive rational bounds $b_q=\tau_{\mathrm{target}}(q)$
(a scalar broadcasts to all tasks). Write
$$
L_s(M)=E_\theta^{\mathrm{learn}}(s\mid M),\qquad
(W_q(M),D_q(M))=E_\theta^{\mathrm{solve}}(q\mid M),\qquad
T(M)\iff\forall q\in\mathcal Q,\ W_q(M)\le b_q .
$$
Here $D_q$ is the profile mean. Keep M1's entire exploration, including successful entry contexts on incomplete routes,
fixed when varying $M$ or the curriculum. A skill represents one independently masterable schema at this granularity.
A vertex $s$ qualifies if it can be reached by affordable frontier steps and $L_s(P_s)\le t$ (§2).

**Equality.** Use equality of M1's ordered typed trees after numbering binders by position, with canonical declarations,
retaining contracts, cue, guard, literals, traversal, storage policy and requested interfaces. This is an equivalence
relation by equality of normal forms. Changing a format or cue changes that form. Even at one cue, Common Denominator
uses cross products while Benchmark tests half-signs, Partial Products traverses pairs while Standard requests Row,
and Backward scans in reverse while Stack buffers letters. Reduce and ToMixed require different output formats.
Arguments, width, trip counts, run-time choices and tool settings within the same tree change no such field.
Thus there is one Add across widths and tools, one AcrossZeros across scan lengths and one Shift across equations.

## 2. Admissibility and the frontier

For $V\subseteq H$, require $E\subseteq V\times V$ acyclic. Put $\prec_G=E^+$,
$P_s=\mathrm{pred}_G(s)=\{u:u\prec_G s\}$ and let $\mathcal I(G)$ consist of the order ideals
$M\subseteq V$ satisfying $s\in M\Rightarrow P_s\subseteq M$. The permitted next steps are
$$
F_G(M)=\{s\in V\setminus M:P_s\subseteq M\}.
$$
A prerequisite is compulsory earlier mastery **in this order**. A direct prerequisite is a cover.
A call in a realization can be deliberate. Even nested compulsory calls need no corresponding mastery edge.

A DAG is **faithful** iff both conditions hold.

1. For every $M\in\mathcal I(G)$ and $s\in F_G(M)$, $L_s(M)\le t$.
2. $T(V)$ holds. For each profile input there must be an accepted M1 route within the attempt cap and bound,
   with every outer attempt in $V$, the prescribed tool, syntax, canonicality and decoded relation.
   Minimize M1's full trace price $e(\pi,V)$ including misses, switching and competitors in $V$ at every depth.
   An empty minimum is infinite. Routes may vary by input.

Use the Hasse graph as canonical representative. Minimality of the order is a separate test. The feasible set is
$$
\mathcal F(\mathcal S,\theta,t,b)=
\{(V,\operatorname{cov}(\prec)): V\subseteq H,\ \prec\ \text{a strict partial order on }V,\
\forall s\in V,\ L_s(P_s)\le t,\ T(V)\}.
$$

**Theorem 1 (frontier reduction and finite reachability).** Condition 1 is equivalent to the displayed predecessor
tests. Every ideal is reachable from $\varnothing$ by single frontier additions, and every maximal such history ends
at $V$. The ideal lattice and prerequisite order determine each other.

**Proof.** Transitivity makes $P_s$ an ideal with $s$ on its frontier, proving necessity. For sufficiency,
on each fixed prompted replay, more mastery can only decrease private work and peak load. The replay sets are fixed,
so taking minima and then the maximum preserves antitonicity (M1 §4). Thus $L_s(M)\le L_s(P_s)$ at every frontier.
In particular each foundation passes at $\varnothing$. An enabled skill stays enabled under ideal growth until acquired.
Each addition preserves ideality. A linear extension of any ideal lists legal steps because it contains all predecessors.
Every proper ideal admits a minimal remaining skill, so completion takes exactly $|V|$ steps from the empty state.

Union and intersection give join and meet, hence distributivity. Every ideal is the union of the principal ideals
of its maximal elements. A principal ideal cannot be a union of two proper ideals since one would contain its maximum.
Thus the nonzero join-irreducibles are precisely $P_s\cup\{s\}$, ordered as the skills (finite Birkhoff duality).
With labels, $u\prec_G s$ iff $u\ne s$ and every ideal containing $s$ contains $u$. Every presentation needs each
cover since an intervening path vertex contradicts covering. Finite chains of covers generate the order. Hence equal
closures, equal ideal families and equal attainable states with frontiers are equivalent, with one minimum-edge
presentation, as in the [settled frontier result](../../../results/preservation-and-prerequisites.md). $\square$

### Direct edges and preparation

An edge is **transitively redundant** iff another directed path joins its endpoints. For a cover $u\lessdot v$,
$u$ is maximal in $P_v$. Its requirement is **effort-redundant at budget** iff
$$
L_v(P_v\setminus\{u\})\le t .
$$
The tested set is an ideal. For a nonmaximal predecessor the largest subideal avoiding it instead excludes its
entire upward closure in $P_v$. A passing $P_v$ is inclusion-minimal among sufficient subideals iff every cover
fails the displayed test. Indeed every proper subideal omits a maximal element, and antitonicity gives the claim.

To relax just one passing cover, use the strict order $\prec_G\setminus\{(u,v)\}$ and take its covers again.
It remains transitive since no two-step chain could force that pair. Only $P_v$ changes and $V$ stays fixed,
so faithfulness persists. Simply dropping an arrow from a sparse drawing can change several predecessor sets.
Repeated relaxation terminates by decreasing the number of comparable pairs. It may change frontiers and cover counts.

Say $u$ helps $v$ at $M$, where $u\ne v$ and $u,v\notin M$, if $L_v(M\cup\{u\})<L_v(M)$.
Only a nested invocation of $u$ can produce this saving, hence $\operatorname{rank}(u)<\operatorname{rank}(v)$
by M1. Edges supported by such savings are acyclic by strict rank increase, including all indispensable covers.
Arbitrary requirements must pass the cycle test independently. Every cover violating rank increase gives zero
saving at the tested background and can be relaxed as above. Strict savings alone need neither cross the threshold
nor compose transitively.

## 3. What the compression preserves

**Theorem 2 (preservation and collapse).** Relative to the fixed M1 data and budgets, the labeled order determines
exactly its attainable sets, permitted readiness and prompted costs there, and terminal open minima, worst costs,
means and faithfulness. Its frontier may omit affordable steps. Histories and solving choices need no separate labels.

**Proof.** Recover ideals and frontiers by Theorem 1. Evaluate $L_s(M)$ from the recovered set and M1 contexts,
and evaluate each $d_x(V)$ by M1 bounded search, then take maximum and weighted sum. These decoders are constant
on equal encodings, giving [exact recovery](../../../results/preservation-and-prerequisites.md). Transitive arrows,
orders of acquisition leading to the same set, individual applications of a schema and selections among tied
derivations have no separate records. The profile still distinguishes inputs when pricing them. For example, both
first-equation routes cost 8 at the same repertoire. Alternative preparations can be recomputed from M1 even
when the order forbids them (§4). The unlabeled graph alone supplies no effort prices. $\square$

**Roles in a faithful graph.** For $h\in V$ put $U=V\setminus\{h\}$. Test the following properties separately.

- **Target-necessary** means $\neg T(U)$, including loss of fluency on a still solvable input.
- **Needed for learning in this order** means $L_s(P_s\cap U)>t$ for some $h\prec_G s$.
  These are exactly the predecessor tests on the order restricted to $U$ that can newly fail.
  If even a different order is allowed, the exact test for learning necessity is $U\notin\mathcal K$ (§4).
- **Non-blocking augmentation** means $T(U)$ holds and $h$ is maximal, so it gates no skill and the remaining
  order still passes every step test. Record the changes in all solve coordinates. A strict mean gain on
  $q$ means $D_q(V)<D_q(U)$. Feasibility alone permits neutral or costly extras too.

These are relative tests. Shift and Scale can be unordered foundations while both are target-necessary.
If every accepted derivation of an input requires composite $h$ as an outer attempt, no repertoire lacking $h$
covers it. For a cost barrier, reprice all alternatives at $U$ since fan can fall. Even with all constituents
mastered, a nested composite can be necessary through residual local work or private load. Mastering AcrossZeros
leaves Borrow's test and two edits, and mastering both leaves Subtract's column control. Even automatic constituents
leave matching, transitions and shared load. For Multiply either outer plan may supply coverage if it meets the bound.

## 4. Compulsory orders versus attainable preparations

Let $\mathcal K=\mathcal K(\mathcal S,\theta,t)$ consist of endpoints of chains from $\varnothing$ adding one
$s\in H\setminus M$ at a time with $L_s(M)\le t$. Use $\mathcal K|_V=\mathcal K\cap 2^V$,
so no outside preparation is silently supplied. On this family define
$$
\mathcal C_t^V(s)=\min_{\subseteq}\{P\in\mathcal K|_V:s\notin P,\ L_s(P)\le t\}.
$$
Write $\mathcal C_t(s)$ for $V=H$. Minimality is among **attainable** backgrounds. An affordable set of helpers
may itself need preparation. Restriction simply keeps global clauses lying inside $V$, since every subset of such
a background also lies inside $V$.

**Theorem 3 (exact agreement).** Every ideal of a faithful DAG lies in $\mathcal K|_V$.
For $V\in\mathcal K$, the following are equivalent.

1. $\mathcal K|_V$ is the ideal family of a unique labeled compulsory order, hence a unique Hasse DAG.
2. Each $s\in V$ has exactly one clause in $\mathcal C_t^V(s)$.
3. $\mathcal K|_V$ is intersection-closed.

**Proof.** Theorem 1 gives budget-respecting histories for all ideals. In the native family one can append
a history to another, skipping known skills, since each replayed step has at least its original preparation.
This proves union closure. Prefixes give accessibility, and for attainable $M$ omitting $s$,
$$
M\cup\{s\}\in\mathcal K\iff L_s(M)\le t\iff \exists P\in\mathcal C_t(s),\ P\subseteq M .
$$
Indeed take the prefix before $s$ in a witnessing history and use antitonicity, then minimize by finiteness.
Thus on its reachable ground set this is a learning space. The [E1 §2](../../E1-mastery-systems-and-cognitive-grounding.md)
surmise clauses are $P\cup\{s\}$, precisely the minimal states containing $s$ by the prefix argument.
A set is attainable iff it contains such a clause for each member, by union closure. Unreachable skills have no clause.

Ideals are intersection-closed. Conversely, under intersection closure, intersect all states in $\mathcal K|_V$
containing $s$ (there is at least $V$). This gives the unique least such state and hence a unique preparation.
With unique clauses put $u\prec s$ iff $u$ belongs to the preparation of $s$. This means every history acquiring
$s$ inside $V$ acquires $u$ earlier. Prefixes prove transitivity, and a history reaching $V$ excludes cycles.
Clause containment now says exactly ideality. Theorem 1 gives uniqueness. $\square$

For incomparable minimal $P_1,P_2$, the states $P_i\cup\{s\}$ have unattainable intersection by minimality.
Every sound DAG reaching $V$ must have attainable sufficient $P_s$, hence contain some clause there. It can impose
more, even their union, but cannot admit both states since its ideals intersect. This is the
[disjunctive boundary](../../../results/modeling-boundaries.md) for **one skill**, distinct from two methods for one task.

## 5. Exact verification contract for `scripts/verify_m2.py`

Use one validator on both complete M1 probes, with exact rational arithmetic and
$\theta=(2,1,1,1,3,\tfrac12,\tfrac12,1,1,1,\tfrac12)$. Check identities against $H$, endpoints,
positive budgets and complete task indexing. Reject cycles before computing strict closure. Return or expose
covers, predecessor sets, foundation and other step costs, redundant covers, per-input open minima and both
coordinates. Diagnose failures by cycle, skill with preparation and cost, or task with offending input and cost.
Keep M1 specification errors distinct from infeasibility. Compare against explicit state exploration on the small
restrictions below, checking both reachable sets and next steps. Apply no subject-specific readiness rules.

### Arithmetic and algebra

Set $t=60$. From the 23 identities take the **backbone** $B$ of 20, all except Partial Products, Benchmark and Half.
Use exactly these seven covers. Every vertex except Standard and Fraction Sum is a foundation.

- AddDigit $\to$ Standard.
- Standard, Row, MulDigit, Add, Div and Gcd each $\to$ Fraction Sum.

The **augmented graph** adds Half and Benchmark as isolated vertices. Accept both. Check these $L_s(\varnothing)$
values, including the worst successful isolated context over tools and nested calls.

| Skills | Costs in order |
| --- | --- |
| AddDigit, MulDigit, SubDigit, Div, CompareInt, Half | 3 each |
| Add, AcrossZeros, Borrow, Subtract | 24, 17, 24, 51 |
| Row, Standard, Gcd, Divisibility, Reduce | 16, 70, 34, 5, 44 |
| ToMixed, ToFraction, Common Denominator, Benchmark | 4, 24, 16, 13 |
| Shift, Scale, Fraction Sum | 5, 5, 109 |

For two zeros the mental scan costs $1+7+3(3)$, and Borrow costs $2+3+7+3(4)$.
Row can hold a carry and digit, each equation move can leave one shared equation, and nested Reduce on
$7/12$ uses five Euclidean iterations, giving Gcd $11+10+10+3$ and Reduce ten more.
ToFraction uses $3+13+5+3$ via deliberate Partial Products.

**Step checks and divergence.** Standard's two large contexts cost $(68,70)$ before preparation.
AddDigit saves $(10,12)$, MulDigit saves $(8,8)$ and Row saves $(4,4)$. The one-digit contexts cost less.
Hence $L_{\rm Standard}(P_{\rm Standard})=58$. On the four skills AddDigit, MulDigit, Row, Standard,
the first three are free to learn in any order. The minimal preparations for Standard are exactly
$\{\mathrm{AddDigit}\}$ and $\{\mathrm{MulDigit},\mathrm{Row}\}$, since the latter singletons cost 62 and 66.
The two corresponding states with Standard intersect in its infeasible singleton. Expect 8 states without
Standard and 5 with it. The backbone admits 12 of 13, excluding exactly $\{\mathrm{MulDigit,Row,Standard}\}$.

For Fraction Sum let $a,d,m,g,v,r,j$ indicate mastery of Add, AddDigit, MulDigit, Gcd, Div, Row, Standard
respectively, with Partial Products unmastered. For the two inputs use $n=5,2$ respectively. Prompted minima are
$$
7+12+5(5-a-2d)+3(8-2m+\min(0,2-r-2j))+6+2n+(2n+1)(1-g)+(2n+4)(1-v).
$$
The root and peak cost 7 and 12. Five Add columns span the three products and numerator.
Relative to Partial Products each Standard choice adds $2-r-2j$ before switching, so a constant minimizing choice
attains the bound. The last terms count Reduce with $n$ Gcd divisions and two final divisions.
Thus $L_{\rm Fraction\ Sum}(P_{\rm Fraction\ Sum})=60$. Excluding each maximal predecessor in the listed
cover order yields $63,63,66,65,74,71$ respectively. Check that every backbone cover is indispensable.

**Terminal checks.** Use the last column as $b_q$. Values are open minima on $B$ in M1 profile order.
Check each mean by uniform averaging. Only Compare changes on augmentation.

| Task | Minima | Bound |
| --- | --- | ---: |
| Add, mental / paper | $(15,15,12)$ / $(14,14,11)$ | 15 / 14 |
| Subtract, mental / paper | $(15,19,24)$ / $(16,18,22)$ | 24 / 22 |
| Multiply | $(37,36)$ | 37 |
| Divisibility | $(2,2)$ | 2 |
| Reduce | $(15,15,15)$ | 15 |
| Compare | $(10,10,10)$ | 11 |
| Fraction Sum | $(60,54)$ | 60 |
| ToMixed / ToFraction | $(2,2)$ / $(15,15)$ | 2 / 15 |
| Isolate | $(8,8)$ | 8 |

Here Standard wins the nested products too, with no competitor charge on its own attempts.
The backbone is inclusion-minimal. Unique outer requirements, the same-side comparison and the two equation
moves force the target methods within $B$. The tight Add, Subtract, Multiply and Reduce maxima force respectively
AddDigit, all three subtraction helpers, Row and MulDigit, and Gcd and Div by positive work on maximizing traces.
CompareInt saves 2 against slack 1. Verify every single omission. Within $B$ further omissions cannot restore
feasibility since the only shared mastered cue is the indispensable equation pair.

**Independent negative and rival checks.** Start each test afresh.

1. Add Scale $\to$ Shift and Shift $\to$ Scale to $B$. Reject the cycle.
2. Give Standard no predecessor and include AddDigit $\to$ Fraction Sum. Only Standard should fail, at $70>60$.
3. Omit Div $\to$ Fraction Sum. Reject the nonempty frontier preparation costing 74.
4. Omit Scale from $B$. Reject Isolate at infinity. Independently omit Common Denominator from the augmented graph
   and reject the middle comparison at infinity.
5. With Half and Benchmark, Compare costs $(15/2,21/2,15/2)$, hence $(W,D)=(21/2,17/2)$.
   Half alone leaves $(10,10)$ unchanged. At $b_{\rm Compare}=10$ accept $B$ and reject the augmentation solely
   for fan. At bound 12 the augmented graph passes, yet the complete ideal $B\setminus\{\mathrm{CompareInt}\}$
   costs 12 worst and adjoining Half and Benchmark raises it to $25/2$ before CompareInt restores feasibility.
   Requiring every ideal above that backbone to pass would be strictly stronger than terminal faithfulness.
6. Add AddDigit $\to$ Fraction Sum to $B$. Require identical closure, Hasse graph and costs.
   Separately add AddDigit $\to$ Add. This genuine cover restricts the frontier and lowers Add from 24 to 18,
   yet is effort-redundant. Adding Scale $\to$ Shift alone restricts readiness with zero saving. Accept both
   variants and flag the extra covers. No change of edges alone affects open solving at fixed $V$.
   Check $\sum_s L_s(P_s)$ equals 402 on $B$, 396 with the Add edge, and 418 on the augmented graph.

### Word control

Use $t=36$, reversal bounds $17/2$ under both tools, Encode bound 1 and Decode bound 8.
Accept the edgeless backbone Emit, Backward, Encode, Decode with empty-preparation costs $2,16,16,19$.
Decode's longer run list gives $5+3+7+4$. Open encoding costs 1 and decoding 8 throughout.
Both outer conversions are forced, reversal needs Backward within this set and decoding needs Emit to meet 8.
Accept Stack with sole edge Emit $\to$ Stack. Its mental maximum falls from 40 to 36, paper from 35 to 31.
Reject Stack as a foundation. Here the native family on all five equals the DAG ideals (24 states),
since Stack alone requires preparation and its unique clause is $\{\mathrm{Emit}\}$.
On either tool reversal minima change from $(4,8,8)$ to $(9/2,17/2,17/2)$, hence
$(8,20/3)$ to $(17/2,43/6)$. Stack always loses to Backward and adds fan. Requiring every vertex to be
target-necessary would exclude this costly option and also the mean-improving arithmetic augmentation.

## 6. Handoff to [M3](../briefs/M3-optimality-and-construction.md)

Optimize over exactly $\mathcal F$ in §2. It is finite since $H$ is finite. A feasible order exists iff some
$V\in\mathcal K$ satisfies $T(V)$, since a witnessing history supplies a total order and Theorem 1 gives the converse.
M3 must weigh vertex and cover counts against $\sum_s L_s(P_s)$, the added learning burden against profile mean
gains under hard worst bounds, and the value of preserving alternative preparations if comparing with the full
learning space. Count covers once per order. Restricting to minimal preparations needs justification for the
chosen objective since affordable extra preparation can strictly reduce prompted effort.
