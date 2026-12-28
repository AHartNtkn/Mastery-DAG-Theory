# M4a-domain. Structural domain coverage and sample stability

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft mathematical response** · [baseline `77bce88`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/77bce88) · [M5](results/unified-completion-theorem.md) · [S1 revisions](S1-revisions-dag-structure-and-scoping.md) · [transfer](M4a-transfer-parameterized-and-coordination.md) · [load](M4a-load-novelty-and-convex-overload.md)

**Decision.** Declare the population, its measure and its order before collecting witnesses. Generate thresholds in fixed units. Compress observations only with a proof that covers every competing design. A failing input can refute feasibility by itself. A passing curriculum on a large test pool says much less.

**S1 finding.** The value grid preserves the 95 versus 110 readiness thresholds on the supplied 236 inputs. On the 1,980-input pool in §6, 59 inputs exceed their terminal bounds even with complete automaticity and zero fan. Readiness alone cannot resolve this failure.

## 1. The object being compressed

Keep the revised finite effective M5 hypotheses, including deterministic enumeration of alternatives, mastery-independent legality, common rank descent and checked views. For each tagged request $q$ fix the contract, tool, attempt cap, terminal checks and a finite effective syntax generator with explicit bounds $B_q$. Take

$$
\Omega_q=\{x\in\mathcal R_{\mathrm{in}(q)}:\ x\text{ generated within }B_q,
  x\text{ valid, decodable and accepted by the input contract}\}.
$$

Require a nonempty duplicate-free enumeration in declared order, with effective equality of represented values. Bound lists, labels and literal sizes as well as depth or width. Seven decimal places per operand, bounded coefficient bits and AST depth, finite incidence configurations with bounded proof syntax, or bounded graphs with finite phase alphabet and bounded wires are examples. A point count alone leaves real coordinates unbounded. Quotient by symmetries only with a checked transport of tasks, observations, costs and mass. Written $0.5$ and $0.50$ can exercise different routes.

Write $\Omega=\prod_q\Omega_q$. Only projections matter here. Store $W$ as sets of tagged inputs $W[q]$, equivalent to the rectangle $\prod_q W[q]$. For arbitrary $W\subseteq\Omega$ take its projections. No Cartesian enumeration or joint frequency is needed. Compile any required common-answer fibres over the intended population first, conjoining checks and summing mass. Keep the resulting prompts and obligations fixed through compression.

A total structural classifier $\sigma_q$ partitions $\Omega_q$ into nonempty strata $S_{qi}$ by declared properties such as size and constructor shape. Give them positive rational masses $\nu_{qi}$ summing to one. Within each use a fixed positive rational law $\lambda_{qi}$ summing to one, uniform by default. These are modeling inputs. With $d_{qx}(V)$ the legal open minimum including fan, set

$$
 \mu_q(x)=\nu_{qi}\lambda_{qi}(x),\qquad
 D_q(V)=\sum_i\nu_{qi}\sum_{x\in S_{qi}}\lambda_{qi}(x)d_{qx}(V),\qquad
 W_q(V)=\max_{x\in\Omega_q}d_{qx}(V).
$$

An empty minimum is infinite. All inputs face the hard test. Compute each small stratum exactly. For compression, partition it into cells with known mass and send each cell's mass to its representative. Exact equality of the open cost functions throughout each cell suffices. More generally require the weighted row identity in §3. A repeated discovery contributes no mass. A split apportions the parent's mass by the declared law. Deduplicate before constructing M5 requests.

**Large strata.** For finite rows, if a cell $B$ has proved cost oscillation at most $\delta_B(V)$, the representative estimate has absolute error at most $\epsilon_q(V)=\sum_B\mu_q(B)\delta_B(V)$. Charging certified cell maxima gives a one-sided upper estimate with the same bound. This follows by summing the pointwise deviations. Given exact feasibility and other costs, a uniform score error $E=\omega_D\sum_q\alpha_q\sup_V\epsilon_q(V)$ implies primary regret at most $2E$ by comparing both designs to their estimates. It need not preserve any tie. An unknown range, mass or finite-route guarantee supplies no such certificate. A finite test population $P$ may instead have its own explicitly declared law. Report its means as pool means. Transferring to $\Omega$ requires accounting for the full mass, including absent strata.

## 2. Stable automatic predicates

Use [M4a-auto §2](M4a-auto-difficulty-discovery.md#2-one-automatic-dictionary) with [transfer §3](M4a-transfer-parameterized-and-coordination.md#3-discovery-and-the-grade-4-calculation). In canonical site order take loop trips, both test outcomes, immediate successful returns and nonzero integer product fields, fresh peak, fresh fan-free work and distinct root P/T/I variety. Aggregate successful isolated replays by maximum except for minimum work. Use zero counts at absent sites. Fix the price units before observation. For **every** column use

$$
 T=\{0\}\cup\{2^j:j\in\mathbb N_0\},\qquad p_{f,a}(z)=[f(z)\le a],\quad a\in T.
$$

Compare rationals exactly, including work below one. This choice groups positive subunit values together. The same physical grid must be transported under a change of units. Keep full applicability first, then generating predicates in column order and increasing threshold. Generate only $a<\max f$ in storage, treating the remaining tail as full. Record empty predicates as dormant, coalesce equal nonempty extensions with **all** their generators, and use the first for display. Recompute the quotient after refinement. For comparing two populations expand both lists through the larger maximum, including empty and full sentinels.

For $N$ entries and $p$ columns, $m_f=\max f$, the number of distinct labels is at most

$$
 \min\left(2^N-1,\quad 1+\sum_{f:m_f>0}
       (1+\max(0,\lceil\log_2 m_f\rceil))\right).
$$

The summand counts zero and exactly the nonnegative exponents with $2^j<m_f$. Thus the bound is $O(1+p\log(2+V_{\max}))$ for $V_{\max}=\max_f m_f$. Integer doubling and cross multiplication suffice. If the range stays fixed, every threshold stays fixed. With a larger maximum the list only extends. At fixed replay space every old truth value stays fixed. Equal extensions can still split on new entries, and a new successful schema can change the replay space itself. Neither event is a threshold shift.

**Canonical order.** Use M5's schema, extension cardinality and sorted entry indices **in the declared population**, with entries in deterministic first-observation order. A compressed run inherits this order by the predicate correspondence below. Supply counts and the first differing position for equal sizes, or prove the local order agrees. At equal sizes the set containing the first difference sorts earlier. Sample cardinalities alone can reverse a tie between incomparable scopes. In trial runs without a certified order use local IDs only provisionally. Keep IDs distinct from predicate names.

### Baseline measurements

I evaluated the grid in memory on the successful replay columns at default prices. Counts include full levels. Intersection means identical schema and context extension on the same observations.

| Probe | Rank labels | Grid labels | Intersection | Effect |
|---|---:|---:|---:|---|
| Affine, six entries | 2 | 2 | 2 | Trips 1, 2, 4 and work 16 name the five short entries. Rank work was 10. |
| Add, three targets | 5 | 5 | 5 | Peak 1 isolates the first. Work 16 covers the first two. Outgoing counts 0 and 1 coincide. |
| Word, Encode and Decode | 5 | 5 | 5 | Encode work 10 becomes 16 and variety 6 becomes 8. Decode trips 2 still isolates the first, work 18 has no corresponding proper work cut. |
| Grade 4, 236 targets | 315 | 296 | 266 | Width 2 and 4 persist for column Add and Subtract. Division stages change. |

For Find a quotient digit, grid work 32 and 64 cover 212 and 216 of 222 entries, versus 213 and 217 at rank work 35 and 79. With all lower ranks full their stage capacities are 20 and 38 and each takes full from 110 to 95. For Bring down digits, work 128 covers 132 of 136, costs 46 and takes full from 97 to $379/4$. These are local comparisons. A feasibility threshold requires a joint proof.

## 3. Exact witness-sufficiency theorem

Let $A$ be the population to certify, either $\Omega$ or a declared pool, and $W\subseteq A$ projectionwise. Fix the same joint grammar, prices, preparation declarations, view obligations and task semantics. Require well-defined observations on both. Write $X_h^B$ for all successful entries of schema $h$ on $B$, for $B=W,A$.

**Observation lemma.** Run both passes of [observe](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/trace.py). First discover successful schemas on the unrestricted grammar, including successes on incomplete routes. If those sets agree, the second pass uses the same restricted grammar. Thus old runs and isolated replays agree and $X_h^W\subseteq X_h^A$. This holds for every intermediate population by monotonicity of first-pass discovery. Use the complete context, including represented argument, tool, prompt, relevant workspace and read history. Include successful nested frames at every depth, even on losing routes. Check that successful descendants needed in isolated replay have their observed membership data. A changed schema set requires fresh joint observation, since even old replay minima and intersections can change.

### Finite tests

Use the following tests in order. A witness for a helper entry is a **target input reaching it**, with the route and frame recorded.

1. **Schema and scope incidence.** Require the lemma's schema equality. For every schema and ordered pair of raw predicates $p,r$ (include full and empty), hit every nonempty difference $p^A\setminus r^A$ in $X_h^W$. Here $p^B$ denotes the extension on $X_h^B$. Include any extra declared scope predicates. This reflects emptiness, equality, proper inclusion and full status. Identify each label by the block of generating predicates and use §2's order. Validate the same literal offers, alignments and credits under this identification. Include their required observations in the seed. A provisional collision that makes a record ill-typed must be refined before solving.
2. **Practice.** For every label $s=(h,C)$ require every key in $R_h(C^A)$ to occur in some $Q_z$ with $z\in C^W$, where
   $$
   Q_z=\bigcap_{\pi\in\Pi_h(z)}K_{\rm root}(\pi),\qquad R_h(C)=\bigcup_{z\in C}Q_z.
   $$
   Use whole structural keys, grounded facts and qualifying lifetimes. An occurrence in one replay may fail the intersection. Seeing a key at full scope does not put it in a smaller practice scope.
3. **Learning extrema.** With $H^*$ all full labels, $M$ any mask omitting $s$ and $d_s(M)$ the literal offer credit, write
   $$
   a_z=\min_\pi A(\pi,H^*),\qquad
   u_{sz}(M)=\min_\pi\max\{A(\pi,M\cup\{s\}),A_s(\pi,M)-d_s(M)\}.
   $$
   Both minima use successful isolated replays at $z$. Here $A(\pi,\cdot)$ denotes fan-free work and $A_s$ screens the focal root to proper subscopes. For every $s$ and $z\in C^A\setminus C^W$, require
   $$
   a_z\le R_s^W,\qquad u_{sz}(M)\le\ell_s^W(M)\quad\text{for every }M.
   $$
   Compute new entries in the ambient model. Equivalently hit an argmax of each automatic and prompted row. The two argmax sets can be disjoint.
4. **Terminal extrema and mass.** For every $q,V$ require $d_{qx}(V)\le W_q^W(V)$ for every omitted $x$. Supply positive representative weights $\widehat\mu_q$ on $W[q]$. Require for each stratum $S$ both equal total mass and
   $$
   \sum_{x\in S\cap W[q]}\widehat\mu_q(x)d_{qx}(V)
   =\sum_{x\in S}\mu_q(x)d_{qx}(V).
   $$
   Use extended nonnegative sums. A simple constructive test hits each distinct vector $(d_{qx}(V))_V$ within each stratum and assigns its total mass to witnesses of that vector. This also proves the worst test. Keep a map to the original inputs for price recovery. Aggregate equality alone needs re-execution for individual prices.

All masks mean **all**, including unaffordable backgrounds, relaxed covers and unselected rivals. It suffices to project to the **union** of both models' sound supports. For learning include proper focal scopes, all nonroot replay schemas and offer backgrounds. For open solving include all scopes of every cue competitor on every accepted route, including nested attempts and misses. Full projection by (F) suffices only for terminal comparisons of culminating repertoires. A universal inequality can equally be proved by a checked bound or by excluding a violating assignment in an exact finite circuit.

**Theorem.** Under the fixed data and order above, tests 1–4 are sufficient for identical scoped optimization on $W$ and $A$. They are also necessary for the stronger interface consisting of the same successful schemas, raw predicate quotient with inclusion, literal preparation data, per-label key unions, references, all capacity and worst rows and stratum mass and mean rows. Call equality of this interface *witness sufficiency*. Equality of one optimum alone does not imply it.

**Proof.** Restriction preserves inclusion. A missing difference is exactly a spurious inclusion, so test 1 makes restriction an order isomorphism of the generated scopes, with identical provenance. It preserves literal full bits, root eligibility and the coverage of every old frame under every mask. By the lemma every old $Q_z$ agrees. Unions can only grow and test 2 supplies the reverse inclusion per label. Hence the same eligible unions apply at every old occurrence. This direction matters. A new key can make an old maximizing replay cheaper, even when the new entry is cheap.

All old multipliers, live sums, joint peaks, offer triggers, same-replay floors and legality tests now agree. Fan agrees by schema retrieval. Thus old $a_z,u_{sz},d_{qx}$ agree pointwise, including infinite costs. Test 3 is exactly the condition that adjoining further rows preserves their two maxima. Apply it also to every helper head. Test 4 does the same for task maxima and transports each mean by linearity. This proves both sufficiency and the claimed necessity for the interface. In particular, for fixed $(\rho,c,\gamma)$,

$$
 \Phi_s(M)=\rho R_s+\ell_s(M)-R_s+
       \gamma[\ell_s(M)-\max(c,R_s)]_+
$$

agrees everywhere. For any proposed strict order, both sides of every (H) comparison $\ell_s(P_s\setminus\{u\})>\ell_s(P_s)$ agree. Every required (F) comparison $(h,C)<(h,X_h)$ agrees. Budgets, all numeric coordinates and both ID lists agree. The feasible families correspond bijectively, including simultaneous emptiness. Their least full keys and labeled Hasse DAGs therefore coincide. $\square$

The same result holds throughout $W\subseteq B\subseteq A$ when using ambient IDs and a consistent mass transport, for example by splitting each equal-vector cell among its present members with positive shares. Incidence, key witnesses and maximizers persist by inclusion. Arbitrary reweighting at $B$ is outside the theorem. Even when every maximum is stable, changing the mass on costs 1 and 3 from equal shares to $3/4,1/4$ changes the mean from 2 to $3/2$.

## 4. Deterministic refinement and certification

Fix a nonempty finite $P[q]$ per request, a population order, exact law and a seed $W_0\subseteq P$. Start with the first input of each stratum and any mandatory alignment or view witnesses, or audit an explicitly supplied baseline. If a baseline lacks strata, validate its own design under its own stated measure first. Fill the gaps before claiming any pool mean. For trial solves within a covered stratum one may assign unrepresented mass to the first witness and mark the result provisional. Never infer pool infeasibility from trial infeasibility.

1. Observe $W_k$, build the grid and revalidate offers. Optimize or validate a specified candidate $G_k$ with the revised constructor. Keep the solver status separate from the coverage status.
2. Observe **all** of $P$ jointly, caching it while the data stay fixed. Compare discovery, predicate differences, offers, nested contexts and per-label key unions. Log the originating input for every new context and key. A new context requires inspection even when dominated. A new union member requires a witness even if its current saving is zero. Re-evaluate old entries under the new practice masks.
3. Transport the candidate by predicate blocks. Report a split or undefined label explicitly. Where transport is defined, reprice each head at $P_s$ and $P_s\setminus\{u\}$ for each cover. Check every input against its task bound, all capacities against $t$, changes in $R_s,\ell_s,\Phi_s$ in both directions, every (H) marginal, (F), closure and means. Trace changes back to source inputs, including helper calls. Independently run §3 for **all competitors**, even if the candidate passes or there is no candidate.
4. For each failed existential obligation take the first realizing input in pool order. Use the first extremizer for a failed maximum and the first member of each missing open-vector cell for mass. Resolve discovery and predicate identification before tests that depend on them. Union the requests for witnesses, then scan the batch in reverse order, retaining a point only if needed to keep the current obligations covered. This gives an inclusion-minimal batch for these obligations. Repair order and mass metadata directly. Rebuild after every nonempty batch. Invalid executions or inconsistent externally fixed declarations are specification errors.
5. Stop when §3 is proved and the weights and IDs are certified. Revalidate on the final representation. To report a canonical optimum prove the full key there, or produce an exact infeasibility proof. A budget-limited incumbent carries only its validated performance and any proved bound.

**A constructive shortcut.** One can batch steps 2–4 by demanding a representative of each within-stratum class of identical pricing computations. Compare the full predicate membership vectors and root key intersections of all reached successes, and the complete lists of isolated and target pricing circuits. Include frame schema, success/miss status, accepted-route flags, outer eligibility, cue counts, direct prices and keys, optional holding keys, live sets, shared loads and overhead. Match children recursively or keep their literal contexts. Preserve discovery and incomplete routes too. Check the semantic and fibre obligations separately on every input. Equality gives identical evaluations for every mask by substitution, hence supplies all witnesses in §3. This stronger test can keep many more points than the extrema require. With stable discovery one pass adding the first member of each missing class is already minimal for class coverage. It avoids exponential table enumeration.

**Termination.** In a well-defined instance each missing witness lies outside $W_k$. After structural agreement all failed maxima have an outside extremizer. If every open-vector cell is represented, exact weights can be assigned directly. Otherwise an absent cell supplies a new point. Each strict round adds at least one tagged input, so there are at most $\sum_q|P[q]\setminus W_0[q]|$ such rounds and one final audit. At $P$ identity transport always works. This argument uses finite inclusion, with no monotonicity assumption on price, feasibility or the winner.

**Domain Coverage Certificate.** Record the following replayable data.

- Versioned theory, generator, bounds, canonical order, tool and request tags, view checks, prices, offers, budgets and objective. Include population and pool manifests or reproducible enumerators, strata, counts, masses, missing ranges and digests.
- Seed and ordered batches with source input, route, frame and reason. Include final witnesses, cell map and rational weights, schema and predicate correspondence, ambient ID evidence, per-scope key witnesses, extrema and row proofs or circuit equivalences.
- Candidate validation deltas, exact violations, final solver status and key or infeasibility proof. A checker regenerates observations and verifies each obligation. A digest identifies data and cannot prove coverage.

The fixed point certifies the interface on $P$. For the same stratum definitions, weights, predicate correspondence and ID convention throughout the comparison, equality $I(W)=I(P)$ of the certified interfaces implies $I(W)=I(\Omega)$ **iff** $I(P)=I(\Omega)$. Thus the pool must itself be witness-sufficient, including the population order and mass tests. If the pool is reweighted for this comparison, repeat the transport to $W$. A direct proof over unenumerated cells can establish sufficiency. A deterministic sample alone gives no probability or worst-case guarantee on $10^{14}$ pairs. Even one hidden guard can introduce a schema. Conversely a single impossibility witness can extend beyond a pool if its lower bound holds over the unrestricted grammar.

## 5. Preservation of revised M5

**Corollary.** For any exact finite population in §1, or its certified representation in §3, the [revised theorem](M4a-load-novelty-and-convex-overload.md#3-revised-completion-theorem) holds with the grid dictionary. With $n$ vertices, $r$ comparable pairs, $e$ covers, $\Phi=\sum_s\Phi_s(P_s)$ and $D=\sum_q\alpha_qD_q$, minimize

$$
 J=\omega_V n+\omega_R r+\omega_L\Phi+\omega_D D,\qquad
 (J,n,r,\Phi,D,e,\operatorname{ids}(V),\operatorname{ids}(E)).
$$

**Proof.** Expand the population to finite M5 requests with rational masses. Discovery precedes optimization and every resulting scope is fixed, decidable and nonempty with full present. Mastery increases coverage and eligible key unions. Occurrence multipliers weakly fall, as do every instantaneous load and the peak. Offers increase weakly, so the same-replay floor maximum, replay minima and entry maxima remain antitone even with cyclic preparation. Complete automaticity gives $k\le R_s\le\ell_s$. For fixed $R_s$ the charge is strictly increasing in capacity. Thus strict help and (H) coincide for raw and charged effort, and both worst enabling prices occur at the least enabling ideal. Open solving retains its fan, miss and fibre rules. Under (F) full levels alone give the same terminal coverage, practice and schema fan.

Consequently the order still recovers its frontiers, reachable ideals, terminating histories and unique Hasse presentation. The native affordable endpoints and clauses are determined by the same threshold rows, retaining the intersection-closure criterion for exact order representation, with (H), (F) and terminal checks as in the revised theorem. Positive task weights and the numeric ties preserve Pareto efficiency in $(n,r,\Phi,(D_q)_q,e)$ and on the coordinates before $e$. Joint reobservation and separation still use local versus joint $\ell,\Phi,d_{qx}$, including the reference offset and common mass law. Verify per-input separation on the population or its recovery map. Equal means alone cannot justify gluing.

The finite support search, cyclic reachability bounds, culmination propagation, supported Hasse enumeration and infeasibility replay apply unchanged. With $p'$ labels and $m$ possible support arcs the selection and cover bound remains $2^{p'+m}$ apart from observation, pricing and verification costs. The full-only hardness subclass persists with singleton strata where needed. No bound here makes finding witnesses cheap. Apply §3 to transport the entire result. $\square$

**CP-SAT.** Use the [load encoding](M4a-load-novelty-and-convex-overload.md#4-exact-solver-change) on each frozen instance. Compute references before exclusions. Keep raw budgets and raw marginal separation, literal offers, joint peaks and the selected excess and hinge with zero charge on absence. In table mode insert exact transported means. In trace mode retain the hard bound on every representative minimum and weight its open cost by its exact assigned mass. Equality of all rows makes either formulation equivalent to expansion. Scale rational expressions by common denominators and reduce by gcd, checking domains, intermediate sums, products, offsets and sentinels for overflow. Reject an unrepresentable model. Never round a stratum mass. Enforce closure and (H) separation at every lexicographic solve, fix only proven optima, then resolve vertex and cover bits in ambient order. Finite separation excludes only invalid assignments. Independent revalidation of the full key and proven solver status are required. Approximate means certify only their specified objective.

## 6. Deterministic verification contract for gpt-6.2-sol

Implement population validation, generation, mass transport, auditing, refinement and certificate replay in `src/mastery_dag/domain.py`. In `progressive.py` generate §2 predicates, retain provenance and support certified M5 ordering. Keep each schema's full label last and use a consistent index throughout search, reporting and solver tie passes. Rebind budgets and task weights by stable request tag when constructing fresh Request objects. Update affected probe assertions and S1 stage selection by predicate and recomputed extension. Use `scripts/verify_m4a_domain.py` for the following checks. Run with exact fractions, one worker, solver seed zero, hash seeds 0, 1 and 42. Require identical mathematical outputs.

1. **Insertion.** In [Affine](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a.py) use seed residue zero and trips $(1,4,8)$, then $(1,2,4,8)$. Rank cuts change from $(1,4)$ to $(1,2)$, losing the test at four. Both grid lists are $(1,2,4)$. Assert equality on all old inputs for each raw predicate and the split of the initially coalesced trip cuts 1 and 2. Reproduce §2 on the supplied probes. Repeat discovery with duplicates at the generator boundary and permuted witness arrival.
2. **Exact reduction.** Take all 40 Affine pairs, residues 0 through 4 then trips 1 through 8 in lexicographic order, one uniform stratum. Use $W=\{(0,j):1\le j\le8\}$, each of mass $1/8$. For fixed trips the two P events, I, private lifetime, shared state and replay shape are independent of residue. There is no grounded fact or branch distinguishing residues. The five entries therefore agree as pricing circuits. Check every mask, reference, key union, predicate block and stratum row against exhaustive observation. The grid gives trip prefixes of lengths 1, 2, 3 (work 16), 4 and full. With defaults, no offers, balanced weights and $(t,b)=(11,4)$ the exact key on **both** is
   $$
   (111/4,2,1,83/4,4,1,(0,4),((0,4),)).
   $$
   Check independent strict-order enumeration and CP-SAT table and trace modes with full-key proof. Repeat under N and O against their own exhaustive keys.
3. **Refinement.** Start with $(0,1)$ alone. Its full-only optimum costs 15. The lifted unaided head reaches 31 at eight trips, violating 11. Use pricing classes refined by exact trip count. One batch adds $(0,2)$ through $(0,8)$, then no violation remains. Require the hard case in the audit log and the key above. Corrupt one recorded key witness, one mass and one scope comparison separately and require replay rejection. Also append trip count 8 to counts 1 through 5 at residue zero with $t=31,b=4$ and weights $(100,10,0,0)$. Full alone still wins at 100, but its price after the one-trip stage changes from $17/2$ to $43/4$. Candidate feasibility and primary score cannot certify this interface.

I checked the insertion, exhaustive versus compressed Affine tables and constructor keys in memory at baseline. The production verifier, solver comparisons and negative tests are implementation obligations.

### Test 4. Grade 4 audit and reproducible pool

Use [build_with_units](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py), all 66 tagged requests, the same seven symbolic units and tools, defaults, empty offers, $t=120$, balanced weights and the frozen [S1 target bounds](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py). Keep the baseline's 236 inputs in request and profile order, including $6000000-1827453$ and $540/30$. The probe supplies contracts and examples without an exhaustive bounded population declaration. The following is a finite stress pool within the symbolic formats. It keeps seven-place paper column problems, at most four-place quotient-task dividends, one- and two-place decimals, and angles through 360. It exercises two-digit triangle sides and fraction components through 12 in the specified boundary cases. Bounds on target syntax do not truncate helper entries.

**Generator.** For each request concatenate its baseline, the applicable extras below in order, then the mutation stream. Write numerical values as canonical numeral strings wherever the format expects strings. Preserve tuple nesting, natural indices, Boolean fields and decimal spelling. Filter by format and operation domain, additionally requiring the denominator of Reduce to be at most 12. Keep first occurrences up to the original count plus 28. Exhaust short streams without padding.

| Request | Ordered extras |
|---|---|
| Paper Add | $(9999999,9999999),(9999999,1),(9090909,909091)$ |
| Paper Subtract | $(1000000,1),(9999999,8888888),(9000000,8999999)$ |
| Paper Quotient | $(dk+r,d)$ for $d=11,19,29,79,89,98,99$ in that order, then $k=99,909$ within each, then $r=0,d-1$ within each. Keep $dk+r\le9999$. Append $(9999,99),(9899,99),(9999,98)$. |
| Fraction comparison | $(11/12,9/10),(2/3,8/12)$ as written pairs |
| Reduce | $11/12,0/12,12/12$ |
| Decimal comparison and sum respectively | $(0.09,0.1),(1.0,1.00)$ and $(9.99,0.01),(0.99,0.99)$ |
| Unit kind | Every symbol in declaration order |
| Angle class, sum and part respectively | $1,89,91,179,181,359$ and $(359,1),(180,180)$ and $(360,1),(90,90)$ |
| Triangle angles | $(89,90,1),(91,88,1),(0,90,90),(60,60,60)$ |
| Triangle sides | $(8,9,17),(8,9,16),(8,9,18)$ |
| Quadrilateral | $(1,0,\mathrm{false}),(0,1,\mathrm{false}),(0,2,\mathrm{false})$ |

For each original input walk string leaves depth first from left to right. For each digit position from left to right substitute one character from `0918546273` in that order, leaving everything else fixed. Interleave these **raw** per-input streams round-robin in profile order, skipping exhausted streams, before filtering. This rule preserves widths. It does not attempt every combination of extrema. For the pool stratum key recurse through tuples, replacing digit-leading strings by the tuple of component lengths after splitting at the decimal point. Keep all other leaves literal. Use equal mass per attained shape within request and uniform mass within shape.

**Refinement rule for this run.** Validate S1's `witness(effort)` on the baseline, then audit that same labeled order on the pool. Keep the seed. Use singleton classes for any input with a child attempt on any restricted route, a conservative way of checking novel helper contexts. For the remaining one-attempt inputs group within request and stratum by the ordered list over all routes of

$$
 (\text{root schema},\text{outcome},\text{accepted},\text{overhead},
 \text{direct price/key sequence},\text{holding ID/key sequence},
 \text{live loads},\text{ordered scope memberships}).
$$

Use [the trace cost representation](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/progressive.py) with exact structural equality, including unkeyed occurrences and shared loads. For these single roots the successful routes exhaust their isolated replays, since the prescribed root has the same initial context and no caller. All 90 grammar schemas already succeed in the seed. Thus the shortcut in §4 applies. Take the first input of each missing class. Route each further member's mass to the first retained member, keeping each baseline member's own mass. Order the retained lists by pool position. This specifies the entire witness set without printing thousands of rows.

### Audit result at the baseline

I ran the enumeration, pricing and refinement in memory. The initial 89-full-label S1 witness has 111 covers and 376 comparable pairs. It passes at 110. On the grid the S1 construction with quotient work 32 and bring-down work 128 passes at 95 with 91 vertices and 113 covers. The thresholds on the **236 inputs** are sharp. All raw prices lie on the quarter lattice. At $379/4$ for the grid and $439/4$ for full-only, the ascending rank and scope-size sweep granting all reached help still excludes both full division algorithms. Every affordable history is contained in that sweep by antitonicity and acyclic support here. Only those algorithms solve $603/3$ and (F) requires full. This establishes feasibility thresholds independently of objective optimality.

| Quantity | Baseline | Pool |
|---|---:|---:|
| Tagged inputs | 236 | 1,980 |
| Successful schemas | 90 | 90 |
| Schema–context pairs | 2,149 | 18,251 |
| Distinct successful nested schema–context pairs | 1,873 | 16,076 |
| Grid labels | 296 | 399 |
| Distinct keys across full unions | 756 | 1,413 |
| Quotient digit / bring-down automatic references | 78 / 88 | 183 / 359 |
| Peak step of the transported 89-vertex witness | 110 | 369 |
| Sum of its L charges | $4249/2$ | $6445/2$ |

The pool has 205 request–shape strata. One batch adds 1,472 witnesses, giving **1,708** at the class fixed point. In unit order the pool counts are $(159,189,223,283,114,653,359)$ and the witness counts are $(159,113,223,253,114,513,333)$. For reproducibility hash the UTF-8 Python representation of the list of 66 lists of raw input syntaxes, using tuples internally. The SHA-256 values are

- Pool `3fd94929918710aa280017f13188cbaa495475f06162c588d3b6273b8b7b0690`
- Witnesses `366470ad40f55f936ba8e579b8fa7a8bdd749fd39f9ab66a8604bdc3ad1961e0`

Reobserving the witnesses gave 17,990 schema–context pairs. I checked exact equality of the nested context sets, all 399 corresponding references and key unions, and the transported candidate's step charges, unsupported covers and all 66 worst/mean pairs against the pool. Its summed pool mean is $7094053821157/7317500400$ in both runs. **Nine** labels have different local indices. Require the verifier to reconstruct the pool indices and check the class correspondence independently.

There are 567 new grounded F keys and 90 new procedural keys (47 T, 26 I, 17 P). Full references rise on 32 heads. On the transported order, 31 step capacities and 23 task worsts increase. Four steps exceed 120, eleven requests fail and the cover from Shift and sum partial products to Scale both fraction fields has zero marginal. Consequently even the cover test changes.

**Exact pool verdict — infeasible at every learning budget.** For each input minimize fan-free work with every schema automatic over all accepted routes, ignoring outer eligibility. This lower-bounds every repertoire's open minimum by pointwise mask domination, nonnegative fan and route inclusion. It exceeds the frozen bound on **59 inputs in 11 requests**. For $9899/99$ the unrestricted grammar accepts exactly two routes. With default prices their automatic costs are

| Route | Matches | Transitions | Switches | Writes / reads | Shared peak | Cost |
|---|---:|---:|---:|---:|---:|---:|
| Long division | 112 | 89 | 52 | 104 / 104 | 1 | 360 |
| Partial quotients | 131 | 103 | 62 | 117 / 117 | 2 | 419 |

The minimum 360 exceeds $47/2$. This input alone certifies emptiness on the refined witnesses, the pool and any population containing it with these same contracts, grammar, prices and bounds. There is no feasible Grade 4 DAG to compare at convergence. Keep the failing bounds visible in S1. Extending the target population calls for an explicit review of route availability and terminal budgets before interpreting a learning threshold.
