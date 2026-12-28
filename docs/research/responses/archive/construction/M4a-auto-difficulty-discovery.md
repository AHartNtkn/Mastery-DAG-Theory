# M4a-auto. Automatic discovery of progressive difficulty classes

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `32c1b55`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/32c1b55) · [M4a §1](results/progressive-and-cross-representation-extensions.md) · [M5 §§2–3](results/unified-completion-theorem.md)

**Decision for S1.** Generate one-dimensional thresholds on observable work before setting up the optimization. Keep the predicate behind each scope. Let the existing objective decide whether to teach it. This gives logarithmically many cuts per observable with no curriculum input. Even preserving just the unrestricted scalar optimum for every budget can require exponentially many scopes of **one** fixed schema.

## 1. What can be reduced exactly?

Use [M4a](M4a-progressive-difficulty.md) with all nonempty subsets, no offers and the fixed M5 enumeration restricted to whatever labels are retained. Compare IDs in the ambient enumeration. Write $X=X_h$, $N=|X|$ and
$$
Q_z=\bigcap_{\pi\in\Pi_h(z)}K(\pi),\qquad R(C)=\bigcup_{z\in C}Q_z.
$$
Thus $R$ preserves unions. The execution state for $h$ is the covered union $U$, its derived keys $R(U)$ and the bit recording **literal** full certification (for misses). Nonempty $U$ determines retrieval. For a prompted root at predecessor set $P$ use only the union $U$ of predecessor scopes of the same schema properly inside the proposed scope. Let $M$ denote the lower-rank part of $P$. Write $a_z(M)$ for the minimum replay price with automatic root and $u_z(M,K)$ for that with uncovered root and key mask $K$, both fan-free with descendants priced by $M$. Then
$$
p_z(M,U)=
\begin{cases}a_z(M)&z\in U,\\u_z(M,R(U))&z\notin U,\end{cases}
\qquad
L_{(h,C)}(P)=\max_{z\in C}p_z(M,U).
$$
These prices include the recomputed joint peak. Each weakly decreases with more credit and $a_z\le u_z$. The scalar objective charges vertices, covers, summed step maxima and weighted terminal means, with no direct charge for $|C|$.

**Local closure.** For realized $K=R(C)$, $\kappa(C)=\{z:Q_z\subseteq K\}$ is the greatest set with those keys. It contains $C$, adds no key and is idempotent and monotone. At frozen $M,U$ and price ceiling $v\ge L_{(h,C)}(P)$, the greatest extension preserving keys and respecting the ceiling is
$$
\kappa(C)\cap\{z:p_z(M,U)\le v\}.
$$
Without the key constraint take the whole sublevel. This follows entry by entry. At the same predecessor set, expanding $C$ retains its eligible helpers and can gain others, so the frozen test is sufficient. Use backgrounds omitting both alternatives.

**Global caution.** Add has empty root keys throughout §4, yet width and zero carries give different full-step prices. Even an expansion free on every background can break outgoing help. Take a rank-zero identity with only a measured loop of lengths $1,1,0$ on $x,y,z$ respectively, unit match and iteration prices. Expanding $\{x\}$ to $\{x,y\}$ costs 2 in either case on every common background (the first trip on $x$ stays charged). As sole preparation for $\{x,z\}$ the two prices of that next step are 1 and 2 respectively by proper inclusion. Conversely enlarging a represented schema's coverage alone cannot hurt terminal performance when its literal full bit is retained. Fan stays fixed.

**Theorem 1 (simultaneous closure).** Order entries by pointwise comparison of the entire vectors
$$
v_z=\big((a_z(M))_M,\ (u_z(M,K))_{M,K}\big),\qquad
y\preceq_h z\iff v_y\le v_z .
$$
Range over all lower-rank masks and all $K=R(B)$, $B\subseteq X$, including empty. The nonempty downsets (sets containing every entry below any member) of this preorder suffice for feasibility and the minimum **numeric** key $(J,n,e,r,L,D)$. They can be exponential. Equal vectors form one block. With $d$ distinct vectors in a chain only $d$ nonempty prefixes remain.

*Proof.* Simultaneously send every scope to its downward closure. This extensive monotone map preserves weak inclusion. With distinct images retain the order. For any old entry $z$ and $y\preceq_h z$, if $z$ had proper-scope coverage, its covering helper now covers $y$ too. Compare automatic prices. Otherwise all practiced keys persist and even the uncovered price of $y$ is bounded by the old price of $z$. Descendant coverage and full bits only grow. Thus no step maximum rises. Terminal routes persist with unchanged retrieval and weakly lower work.

For collisions, take the images of the old weak components, joining blocks that overlap transitively. In each resulting block, price each image at all other images there. Choose an inclusion-minimal old preimage in that block for this comparison. Every old proper helper of this preimage remains proper by minimality. The preceding price argument therefore bounds the image's minimum by that preimage's old step cost. Distinct images use distinct witnesses. Chain each block by (rank, scope size, ID) to attain these minima by M4a. Each joined block needs at most the old total covers, since the union of the mapped connected graphs is connected. A collision strictly lowers $n$ with no increase in $J$, even if $r$ grows. Hence no numeric winner collides. Restriction gives the reverse bound. $\square$

This also proves a useful dominance rule. If an expansion passes the frozen test at its old price, its new label is absent and it stays strictly inside every same-schema successor scope that credited it, substitute it in place. Every price weakly improves by the same argument. Enlarging may lose an ID tie. In Affine at $t=12$ the four seeds visited by the long run suffice for the same score as all five short seeds. The smaller scope sorts first. This issue already occurs at a winning key in §4, test 4.

**Minimal family and quantifiers.** For fixed observations and prices, let $\xi$ range over permitted budgets and weights (or a single specified setting). With $G_\xi^*$ the unrestricted full-key winner, the unique least family preserving those labeled optima is
$$
\mathcal D_h^{\rm exact}=\{X_h\}\cup
\{C:(h,C)\in V(G_\xi^*)\text{ for some feasible }\xi\}.
$$
Necessity is literal membership. Sufficiency follows by restriction since retained designs keep their prices and relative order. This is an exact finite characterization, potentially as expensive as optimization. Enumerate designs with finite terminal rows, sweep the finitely many threshold cells cut by their step and task worsts, and test whether each design wins in a cell by rational linear inequalities against its competitors (strict against better tie keys). Use independent positive variables $\omega_D\alpha_q$ when $\omega_D>0$ and a separate zero case. For scalar ties one can instead hit each winning family by retaining all vertices of at least one winner per setting. Theorem 1 supplies a sufficient numeric family without knowing winners.

**Theorem 2 (sharp uniform lower bound).** Even with fixed $\mathcal S,\theta,t,\omega,\alpha$, varying $b$ alone can force all $2^N-1$ scopes for scalar optimality.

*Construction and proof.* Use $N$ distinct tokens, one singleton identity task per token, one outer attempt and two methods. Method $d$ acquires its input in one shared slot and returns it by consumption. Method $h$ simply returns a single nested identity call with one attempt. Use scalar token formats. The lower interface's alternatives $g_i$ each match only token $i$ by an uncharged guard, miss otherwise and on success perform one identity fact. Use unit match, fact price 2, shared peak price 2, zero fan, $t=3$, $\omega=(1,1,0,0)$, unit task weights. Thus $d$ costs 3 even when mastered, $g_i$ costs 3 fresh and 1 mastered, and $h$ costs 4 or 2 according as the matching child is unmastered or mastered. No focal keys or coverage can pay for a child.

For nonempty $S$ set $b_i=2$ on $S$ and 3 elsewhere. Each $i\in S$ needs $h$ coverage and $g_i$ preceding a covering level. Hence at least $|S|$ covers (distinct tails on the paths). For proper $S$ at least $|S|+2$ vertices are needed since the required children and one $h$ alone cannot serve the rest. Attain both bounds with $g_i\to(h,S)$ for $i\in S$ and independent full $d$. Equality forces $d$ since covering another token by $h$ needs another child with an outgoing cover. Only one $h$ remains and its scope must be exactly $S$. For $S=X$ the same lower bounds of $N$ covers and $N+1$ vertices are attained by the full $h$ and all children. Here the $v_i$ are incomparable by toggling children. The arbitrary classes encode the task budgets. This is a dictionary size bound, independent of any search-time conjecture. $\square$

## 2. One automatic dictionary

Apply this rule after joint M1 observation, before offers or optimization. Freeze the observed candidate space. Use the following ordered list of scalar columns on **successful isolated replays**. Within each family order sites by canonical AST preorder, then outcomes false before true or fields by increasing position. Count zero at absent sites.

1. For each root `For` or `While` site, total entered iterations across invocations, including unmeasured traversals.
2. For each root Boolean test primitive site, count each outcome separately, including coordination tests.
3. For each root call site, count immediate successful returns. For each declared top-level product field of that return type also count returns whose field syntax is a nonzero integer (exact integer tag, excluding Booleans). Use every successful return, including the final iteration. Treat syntax without an exposed integer tag as noninteger. Opaque formats supply no field projections.
4. Peak internal load of the entire fresh replay, then its fan-free work $A(\pi,\varnothing)$ at $\theta$.

Take the **maximum** across replays for counts and peak. Use the **minimum** for work, exactly the fresh prompted entry price. The count predicates constrain every successful replay. The work predicate asks whether a sufficiently cheap replay exists. Neither depends on replay order, selected mastery or a chosen execution policy. Transfer still uses $Q_z$, independently.

For each column $f$ sort its distinct attained values $c_1<\cdots<c_m$. Use the cut indices $j=1,2,4,8,\ldots<m$ (powers of two strictly below $m$). Set
$$
\boxed{\displaystyle
\mathcal D_h^{\rm auto}(\mathcal S,\theta)=
\{X_h\}\cup\big\{\{z\in X_h:f(z)\le c_j\}: f,j\text{ as above}\big\}.}
$$
Coalesce equal extensions, retaining the first predicate in the stated order as the display and prediction rule. Keep all generating descriptions in order for audit, with full represented by successful applicability. Index the distinct labels by M5. Print the quantifier, readable operation and site or field, statistic, inequality and rational cut. Names are explanatory only.

The powers of two give finer resolution among the first few distinct workloads and make the number of cuts insensitive to duplicate values. This is a fixed modeling choice. It can skip a useful intermediate cut. Single tests keep the explanation short and avoid a product of branches. The integer statistic exploits a common representation convention. It makes no inference about the meaning of zero in an arbitrary sort. No input identifiers, key literals, arbitrary guard evaluations, cross-products of features or per-domain exceptions enter the rule.

**Meaning beyond the profile.** For a new admissible context run the same bounded isolated replay procedure in the frozen space and apply the stored predicate with its original threshold. Return false on no success, including for full. Require effective checks and termination on that context. Specification errors propagate. Equal training extensions can disagree here. For example, Encode length at most two and at most one run separate on `ab`. These are decidable operational descriptions. The construction gives no guarantee of semantic uniqueness, human usefulness or out-of-profile budgets. To certify new profiles reobserve and synthesize again.

**Size and generation.** Let $p$ count loop sites, twice the test sites, call sites, their total projected arity and the two global columns (sum these terms). This is linear in AST size with referenced output signatures counted per call. For $m_f$ distinct values,
$$
|\mathcal D_h^{\rm auto}|\le
\min\left(2^N-1,\ 1+\sum_f\lceil\log_2 m_f\rceil\right)
\le 1+p\lceil\log_2 N\rceil .
$$
Each column contributes exactly that many proper cuts before deduplication. With $T$ the combined size of the indexed AST and explicit replays including site paths, inspected fields and load data, scan and aggregate using site indices, sort each column, then materialize cuts as exploration-order bit vectors and intern by binary trie. Sorting the distinct extensions by size and lexicographic entry list can use size buckets and trie traversal (set bit first). Time is $O(T+pN\log(2N))$ and extra space $O(pN+N|\mathcal D_h^{\rm auto}|)$ in scalar/bit operations and storage units with unit-cost rational arithmetic and comparison. Charge bit costs separately. Use sparse per-replay counters with implicit zeros. Stream fresh totals and loads, or add space for one replay's accounting table. The bound covers synthesis from observations, excluding exploration, context-object conversions and the subsequent M5 search.

**Comparison.** With empty offers the unrestricted optimum bounds the automatic one from below, and full-only bounds it from above (infeasibility $=+\infty$). Full-key equality holds exactly when every unrestricted winning scope is generated. Numeric equality follows if all nonempty downsets of Theorem 1 occur. For example, if the vectors are totally ordered and fresh work separates their distinct values, all required prefixes occur whenever every proper rank is sampled (in particular at most three values). With constant vectors per schema full-only suffices numerically. In Theorem 2 all columns of $h$ are constant, since successful call counts do not encode which child handled the token. For proper nonempty $S$ the automatic score is $2N+1$ versus $2|S|+2$ unrestricted. Full $h$ requires all $N$ children and at least $N$ covers, and the star attains this bound. A class with no transferable keys can still matter through coverage. Apply no such filter.

## 3. Plug-in theorem

Under the [unified hypotheses](results/unified-completion-theorem.md), synthesize on the final observations, then validate M5 offers against the resulting literal labels and paired invariants. An unknown label is an input error. The rule supplies no offers. Every M4a guarantee with empty offers and every M5 guarantee with valid offers holds **relative to this dictionary**.

*Proof.* Each finite column is computable and fixed before mastery, and the dictionary has distinct nonempty extensions including full. This discharges precisely the dictionary hypothesis. In particular, additional mastery enlarges eligible masks, so direct work and every instantaneous load weakly decrease. M5's same-replay full-root floor stays below the ordinary prompted price by rank descent. The capped maximum of this floor and prompted work less the largest triggered offer is antitone, as are the fixed replay minima and entry maxima. Offers leave open execution unchanged. Fan still precludes assuming monotone terminal tests.

Thus the least enabling ideal attains the worst frontier price. Ideal reachability, labeled recovery, Hasse minimality and the view/fibre conditions persist. On attainable repertoires native sets remain accessible and union-closed, with exact KST agreement iff intersection-closed, equivalently unique minimal preparation clauses. With no offers strict help increases (rank, size). In general a linear extension preserves predecessors, so the minimum affordable chain sum and $|B|-1$ covers bound a connected block $B$ and are attained together by an optimal chain. Acyclic help attains individual minima. Cycles use the M5 Held–Karp last-step recurrence, including unreachable blocks at zero learning weight.

Consequently the same support compilation, repertoire search, partition and tree reconstruction optimize the full key. Domination in $(n,e,r,L,(D_q)_q)$ improves the score or a numeric tie coordinate, giving the same Pareto guarantee and the positive-weight specialization. Separation across theories still requires agreement of the recomputed priced tables on matching dictionaries. Replay exhaustion and closed reachable-mask witnesses certify infeasibility only for the synthesized instance. M5's search bounds apply at the new total label count. Polynomial generation gives no polynomial optimization guarantee. $\square$

## 4. Verification contract for `gpt-6.2-sol`

In [progressive.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/progressive.py) expose synthesis from `Observations` and `EffortParams` alone, returning a `ScopeDictionary` with ordered predicate provenance available separately by skill. Use root `loop_iterations`, `T` events with Boolean results and `request` events with successful children (`child.answer.syntax`, declared `Format.fields`), grouped by `site`. Use `Accounting.from_trace` for fresh peak and work. Group by the full context, never just argument syntax.

In `scripts/verify_m4a_auto.py` reuse the observation builders and independent order oracle of [verify_m4a.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py). Use exact rationals, M4a §4 defaults, balanced weights and unit task weights unless overridden. Synthesize for **every** observed schema before any expected-class comparisons. For optimization probes validate winners, compare complete keys with the oracle and M5 with empty offers, and replay failure certificates. Metrics below are $(n,e,r,L,D,J)$.

1. **Affine.** Expect just trip count $\le1$ (five seeds) and full. Fresh costs $10,31$ by group, expansion $4,12$, long peak $2\to1$. With $b=4$, at $t=12,31$ expect respectively 1 and 4 passing pairs of 6, both selecting short $\to$ full at $(2,1,1,22,4,29)$. At 11 certify failure. At 31 with $(100,10,0,0)$ require full alone at 100.
2. **Add.** Reobserve the three mental inputs in the baseline order. For Add expect proper index sets $\{1,2\},\{1,3\},\{1\}$ (one-based), and for AddDigit only full $g$. Column trips $(2,2,3)$ give width $\le2$ ($W$). Nonzero counts in the second returned field $(0,2,0)$ give zero outgoing carries ($Z$). The first entry alone also arises from peak $(1,2,2)$. Check the frozen $Z$ on `50 + 50` (false, only final carry) and `20 + 30` (true). All root key sets are empty for Add. For full Add verify entry prices $(9,12,15)$ given $g$, $(7,10,15)$ given $g,W$, $(7,12,12)$ given $g,Z$, and full-pair open $(W_q,D_q)=(12,29/3)$. Discovery here is a candidate test.
3. **Word.** Expect Encode short `{aa,bb}` by trips $\le2$, also true new-run tests $\le1$, and full. Expect Decode's two-run entry alone as an extra scope by outer trips, plus full Decode and full Emit. Check the two Encode predicates separately on `ab` and `aaaa` (respectively true/false and false/true). At bounds $(1,8)$ and $t=15,28$ expect respectively 188 and 4,688 passing pairs of 5,552 on five labels. The extra Decode level leaves the three-run entry's cost at 19 or 15 according to Emit mastery. Both optima use only short $\to$ full Encode and Emit $\to$ full Decode at $(4,2,2,42,9,57)$. Check Encode expansion $(1,1,15)$ and nine ideals versus 9 and 16 native states respectively on the winner.
4. **Unrestricted oracle.** Instantiate Theorem 2 with two tokens, $h,d$ in that order and scalar token outputs. All automatic dictionaries have only full levels. Compare with all three scopes each of $h,d$ and the two singleton children. For $(b_1,b_2)=(2,3)$ require unrestricted $g_1\to(h,\{1\})$ plus $(d,\{2\})$, $(3,1,1,8,5,4)$. Automatic gives both children $\to$ full $h$, $(3,2,2,8,4,5)$. At $(2,2)$ both give that latter graph and key under ambient IDs. Enumerate all subsets of at most five labels and all their strict orders, since $J\ge n$ and a score-5 witness exists. Expect 253,423 pairs in the unrestricted scan and 318 automatic. Check that the two $h$ price vectors are incomparable. The $d$ vectors coincide, so downset restriction keeps only full $d$ and preserves both numeric answers while changing the first winning $d$ label.
5. **Variability.** Use a rank-zero identity with a measured loop over a freely chosen traversal, one identity edit per trip at a fixed site on the input and no slots. Offer the empty traversal on both inputs and additionally a three-trip traversal on the second. Expect maximum trips $(0,3)$, minimum fresh costs $(1,1)$ and empty guaranteed keys, although the long replay has a key. Only the first input passes trips $\le0$. Reverse and duplicate the successful replay lists and require identical results.
6. **Parsimony and scale.** With $N=1,64,1024$ distinct tokens copied by one identity fact, require $N$ different keys, one scope and the full singleton graph at $t=3,b=1$, $(1,0,0,3,1,5)$. Separately use a sole identity method with $j$ measured empty-body trips on input $j=1,\ldots,N$. Work $1+j$ and trip count induce identical chains. Require exactly $1+\lceil\log_2 N\rceil$ scopes and verify the cut ranks. At $N=8,t=9,b=1$ optimize over all generated levels. Only full covers the longest input, whose coordination stays charged when learning full. Require full alone at $(1,0,0,9,1,11)$. Record column counts, cuts before deduplication and final sizes separately from optimizer time.
