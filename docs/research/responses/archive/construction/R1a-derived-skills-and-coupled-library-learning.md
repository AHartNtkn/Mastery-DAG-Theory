**Tentative solution (unapproved working baseline; Revision 5 audited by orchestrator and verified in production by Sol) · Baseline 3a772a3**

# R1a. Learning a library by factoring checked derivations

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

Fix an admissible $I=(T,R,Q)$ under [tentative R0](R0-non-cheating-theory-input.md) and a finite multiset $\mathcal C$ of successful §2 derivations with their answer roots.
The corpus is an intermediate of the constructor. Success is a hypothesis about these particular runs. The constructor needs neither a success test nor annotations saying which steps belong together.
The object to compress is the work of reproducing those solutions, including how their spellings and witnesses become available. The guarantee is conditional on the traces, including any redundant work or sampling bias they contain.

## 1. One kind of skill

Record a run as a typed DAG. Each vertex is **one** [R0 action](R0-non-cheating-theory-input.md#2-the-generated-one-step-interface), including its explicit operands, ordered term positions, citations and results.
Wire every use to its source, including the read licensing a follow, the child pointers licensing a definition, names and pointers inside terms, and children used in construction. Add sinks for answer roots.
Keep field roots, prompt names and givens as sources. Record the exact identity partition of wires separately for occurrence handles, name tokens and receipts. A receipt identifies a given or a producer and output position, even for duplicate facts or repeated reads.
Two paths to the same occurrence agree. Forming $f(q,q)$ creates two distinct child occurrences, both distinct from $q$. To expand either child, follow its edge and read it there. No receipt on $q$ licenses that expansion.
An existential vertex binds its whole tuple once. Its head is a family of facts over those very binders. Independent vertices may interleave.

A **skill** is a nonempty open piece of this graph, with typed parameters and the following interpretation $G(\vec u)\longrightarrow \nu\vec z.\,E(\vec u,\vec z)$.

* Take one typed parameter per external handle or name class and one literal import per outside fact or observation receipt class, including all pattern dependencies. A handle is external exactly when its source lies outside the primitive expansion of the site. A `form` inside the site, including inside a child call, produces an internal handle. Within each kind, two wires must bind the same resource iff in the same class. Distinct name tokens may denote the same object.
* An explicit sorted working-term parameter records its exact support, the possibly empty set of handle and name classes occurring in its argument. Include these classes even if used only inside terms. Repeated uses require literal agreement. Independent term slots may coincide, as in $X=u=9$ below.
* The guard checks the inputs and cited imports and performs external reads and follows in dependency order against recorded outcomes. A follow binds a pointer, never its meaning. Check patterns and identities as soon as bound. No inference, new spelling or witness is needed to decide the guard.
* The remaining vertices give the effect. Require a symbolic §2 replay with the parameters rigid. Each premise must match literally, each equality step must specify its position or operands, and every local name must be fresh at its binder. Reads on local constructions must follow from the known constructor skeleton. Require every other read to be an external probe. This conservative test can refuse pieces that inspect opaque copies inside new constructions.
* Make available the resulting spellings, observations, facts and names. Export every fresh tuple together with its whole head, even if a consumer uses only part. A client plugs outputs into like-typed inputs by literal substitution and fresh renaming. A later guard can require a fact over that same token. A term of equal value cannot supply a spelling handle.

Use the probe vertices once on success. Guarding a learned move does not give a separate reader. An effect can be as small as exposing a child or proving one equality.
Its evidence of progress is its use in a solution graph, with no promise of decreasing a distance to the goal on other applications.
Skill identity retains the open graph, including observation and binding structure, up to graph isomorphism and renaming. Equal conclusions alone lose intermediates [needed for composition](../../../results/modeling-boundaries.md#4-extensional-equality-collapses-distinct-procedural-skills).

**Replay lemma.** For any well-scoped match, every realization of the entry context extends through the effect for every sequence of legal joint witness choices.
Indeed, substitute the match in a topological replay. The probes establish exactly the syntax used by defining equations. Formation allocates occurrences according to R0. Literal rule instances survive substitution, including substitution at fixed positions outside parameter holes.
Each existential law supplies its entire head in the current realization. Extend by any satisfying tuple and continue the induction. No step can distinguish two such choices by their denotations.
Consequently wiring two checked pieces with the second guard discharged preserves replay. In particular this proves no assertion about the canonicality of a new answer.

## 2. Where the open graphs come from

**Two scopes.** Fix the checked slices after the deterministic alignment below. The §3 benchmark allows any partition into raw actions and calls with an acyclic quotient, recursively in definitions too.
A definition must expand to a nonempty region of a slice up to instantiation. Expose exactly the crossing inputs and keep all results. Permit renaming and sorted subtree holes in explicit terms with consistent sharing, subject to §1. Every slot occurs in the expanded data. Keep action and law identities, syntax labels, ordered operands, rewrite paths, citations and binding structure rigid.
The [E6-inspired](E6-deriving-skills-from-theories-and-tasks.md) constructor below generates only recurrent proposals and accepts them by strict descent in the same $J$.

### 2.1. Align equality chains once

Number vertices in checked order. Store action, ordered results, input wires (producer ID, output index) in kernel first-use order and reverse uses including answer sinks. Count citations with multiplicity even when the dependency list deduplicates wires.
Flatten each maximal binary tree of transitivity, descending only through transitivity receipts with one use. Its ordered leaves prove $t_0=t_1,\ldots,t_{k-1}=t_k$.
Split into maximal adjacent runs of equal support (union of name and handle tokens on both sides of each leaf). Left-fold transitivity within runs, then left-fold their results.
Assign the tree's sorted old IDs to the new joins in postorder. Recompute literals and wires, retaining its root ID. Topologically sort by least ready old ID (Kahn), renumber and check the slice from fresh sources.
Only private joins change. The leaves precede the root, its literal and clients persist, and each join still matches literally. Trees partition the joins, so this costs one pass plus sorting and replay. It aligns bracketings even when decoding and calculation were combined early. It neither commutes factors nor saturates equations.

### 2.2. Mine the current run DAGs

Store a call as a definition ID, actual arguments and a map of boundary wires to expanded ports. Keep the original primitive IDs under each current node. Contracted inputs are the distinct crossing wires in first-use order in the chosen expansion. Keep internal orders fixed.
After contraction use Kahn with ties by least underlying aligned ID. Index runs in corpus order and current vertices in this order. Use lexicographic integer tuples throughout.

For each vertex $v$ compute its inclusive ancestor bitset $C_v$ by topological union. Propose
$C_v$, $C_v\setminus C_u$ for each strict ancestor $u$, and the cone walking back from $v$ through laws and equality rules only (stop before definitions of spellings, syntax actions and calls, including at the root).
The difference opens an entire premise at once. The last walk isolates inference even with many spelling premises. Also propose each whole prefix for multiple exits such as a fact and emitted leaf.
Serialize cones by depth-first postorder from $v$ following stored input order within the set, visiting once. Use current order for prefixes. Deduplicate identical ordered sites (run, tuple of indices). Require at least two current instructions. Check acyclicity on contraction, including for the inference walk which can cross a gap.
Before bucketing, admit a site only if every external handle port (§1), including any used solely in a term or imported literal, traces back through zero or more `follow` steps to a prompt field root.

Bucket by ordered colors (opcode, law or constructor ID, read kind and constructor for both reads and their defining equations, follow index, congruence indices or substitution path where applicable, callee ID for calls). Treat read names by type. The bucket is only a filter.
Within each bucket scan ascending sites, keeping a site iff disjoint from those kept and the simultaneous quotient stays acyclic. Offer this pack and every individually feasible pair from the bucket, deduplicating and requiring $q\ge2$ sites.
Order packs by decreasing $(q-1)(m-1)$ for $m$ **expanded** actions per site, then more distinct runs, larger $m$, then ascending tuple of sites. The priority estimates repeated primitive work beyond one copy and one instruction per use. Scoring uses §3.

### 2.3. Lift one pack simultaneously

Zip its ordered instructions. Number external handles, names and receipt classes separately by first occurrence scanning actions then outputs, tuples left to right, visiting imported literals at first citation. Identify internal outputs by instruction and port. Require the same typed partitions, internal wires and rigid data. Reject a failed check anywhere.
For terms use the following constrained anti-unification. Start with sorted unknowns for explicit term fields (including arguments of imported atoms), shared at repeated wires. Equate symbolic outputs and premises with their R0 rule instances, using the same variables for repeated law arguments. For a call use its open expansion with fresh formal arguments equated to the call data.
Force each constructor inspected by congruence or along a substitution path to the common observed head with fresh argument variables. Equate the selected subtree to the cited left side and rebuild with the right side. Compute a most general first-order unifier with occurs check, keeping resource tokens rigid. Reject clashes.
Read each remaining variable's vector of concrete values by matching the unified fields to each site. Keep a vector literal when all entries agree after renaming. Otherwise take one slot keyed by the entire vector if sort and exact external support agree and no local result occurs inside. Where impossible, recurse under a common head or reject.
Also try descending through common heads first, abstracting only at disagreements. Share equal vectors in each policy. Check both by §1 rigid replay and literal re-expansion at every site. This prevents abstracting inside a law at one occurrence while treating its consequence as opaque at another.

In a definition compare a child after substitution literally against the parent region with parent parameters rigid. Take unions of supports under composition. Test the parent guard on expansion. A probe on a parent-built handle stays local, and a premise produced inside the parent becomes available only after production.

### 2.4. Refactor and reprice

```text
P ← aligned raw runs
repeat
    for pack in the order above
        for each valid lift, starting from a fresh copy of P
            make one definition containing the aligned instructions in site order
            replace all packed sites by calls, wiring every client to its former output
            check quotient, expansion, actual guards and replay, then score the entire plan
        take the best trial for this pack if it strictly improves J and restart
    if no pack improved J, break
while one written call can be inlined improving (J, unfolded call count)
    take the best such inlining, retaining primitive order and trimming unreachable definitions
return P and the direct definition edges
```

Break trial ties by fewer unfolded calls then outer abstraction first. This avoids freezing shared syntax where replay imposes none. For inlining tie by owner (runs then definitions in creation order) and instruction index. Use exact rationals.
A new definition can call earlier ones. Mining only run quotients can hide opportunities inside a body. To avoid graph isomorphism search, skip a lift matching an existing definition in all three invariants (expanded primitive color multiset, $(p,g)$, resource bucket). This can miss distinct skills.
Recompute §3 prefixes, competing successes and maxima across unfoldings, even outside the pack. A verified chosen wiring supplies one success immediately. Stop testing each other compatible skill at its first success. Never charge from isolated savings.

**Cost.** Let $n$ count primitives, $B$ bound the combined size of the input and one expanded trial including terms, wires, theory and price data. Use shared term DAGs with structural interning. This size is polynomial in the input since each site expands into recorded fields, with at most $n$ levels of annotations. Each accepted pack reduces the run instruction count. Strict size bounds the unfolded call count by $n^2$ (charge each call to its first primitive and depth), so cleanup terminates too.
There are $O(n^2)$ sites and $O(n^4)$ packs per round, at most $n$ rounds and $O(n^4)$ cleanup trials. Generation including explicit traversals takes $O(n^2 B)$ before packing. Sort pack keys by site ranks.
For fixed maximum focus size $f$ and import count $a$ among competing guards, a conservative total bound is $O(n^5(B^3+n^3 f! B^{a+2}))$ operations on interned IDs and polynomial-bit rationals. This allows cubic structural checks per pack and $n$ competitors at each unfolded call.
Try at most $f!$ bijections and $B^a$ receipt tuples. Unbound slots already have writable witnesses transported from a training match by renaming the focus. Unrestricted guard search can be exponential. The graph search needs no cut-size bound. It promises neither all profitable moves nor a global approximation ratio.

## 3. One minimum over libraries, factorizations and solution covers

Select a set $L$ of lifted graphs, and a partition of each run and selected definition into raw vertices and disjoint instances of selected graphs.
Require exact expansion, acyclic quotients, and reachability of each definition from a run. References in a definition must have strictly smaller expanded vertex count. Each records the substitution and port wiring.
Choose a topological order of each quotient. Recursively expand those orders with fresh binders to obtain the primitive replay.

**Visibility.** At every unfolding $i$, outer or nested, the entry record for every trial consists of the initial sources and exactly the primitive prefix strictly before the first vertex of $i$. This includes earlier results outside the enclosing definition's imports.
Only a trial's own probes can supplement its record. Keep those observations private. Cache chosen probes by primitive vertex and publish their handles and receipts once, at that vertex. Even an early parent probe gives no other trial advance access.

**Retrieval.** A raw instruction specifies its action directly. A call supplies an unordered focus of the distinct incoming handles and name tokens of its expanded piece, including those in term arguments.
These resources require provenance. Explicit working terms can be written on demand, so their slots cost matching effort but do not index retrieval. Let $M_i$ contain every learned skill with the same multiset of resource types (kind and sort).
Try each on the focus by all type-preserving bijections. Success means some bijection and well-scoped term assignment pass §1, without checking a continuation. The chosen call must pass on its actual wiring.
Match imports literally against prefix receipts, binding term slots consistently. For fixed bindings, each atom or observation (including operands and result) needs as many distinct receipts as it has import classes. Any injection works because different keys have disjoint lists. Replay uses the recorded citations.
This test is finite. Matched terms are explicit subterms. For unbound slots compute the least set of (sort, support) pairs generated by constants, focused names, focused pointer meanings with their required arguments, and theory operations. Union supports at each formation.
Only finitely many pairs exist. Induction on formation and on term depth gives exactly the writable pairs. No term search bound is needed.
Let $p_s$ count handle, name and term parameters, $g_s$ count distinct imports plus external read and follow vertices, and $a_i$ count successful skills once each. Reserve matching and guard charges including identity checks even on failure.

$$
r_i=\rho+\sum_{s\in M_i}(b p_s+e g_s)+d a_i.
$$

This prices coordination per pattern at a supplied focus. Finding foci, enumerating bindings and symbol-level running time are outside the price model.
Port permutations merely reindex bijections and term assignments. Abstracting a fixed term into a new slot preserves the focus by exact support. Every previous success survives by reinstating that term. For the same calls and wiring, $g_s$ stays fixed and $p_s$ increases, so no charge can fall.
For example, proofs of $1+7=8$ and $3+3=6$ compete at the empty focus. At §4 prices both cost $26/16$. Passing $1$ through an extra slot makes **both** cost $27/16$.

**Preparation and replay.** Let $N_v$ count directly written raw vertices and $I_v$ index directly written references in a run or definition $v$.
For a written reference $\ell$, reserve $R_\ell=\max_{i\text{ unfolding }\ell}r_i$ over its concrete occurrences in the selected runs. A run reference has one occurrence. A definition prepares the instruction once for the most demanding observed context.
Use positive rational prices, weights $w_j$, raw execution cost $c$, residual learning cost $\lambda\ge c$ and header $h$. Minimize

$$
D_t=h+\lambda N_t+\sum_{\ell\in I_t}R_\ell,\qquad
J=\sum_{t\in L}D_t+\sum_j w_j\left(cN_j+\sum_{\ell\in I_j}R_\ell\right).
$$

Mastery makes internal coordination routine. Only the invocation is charged again. Every R0 action still replays. Break ties by fewer reference occurrences in the fully unfolded runs, counting all nesting levels.

**Fact tables.** In a flat library of $K$ closed proofs with no inputs or probes, each call costs $\rho+dK$. On unit-weight runs, adding a size-$m$ fact at $q$ disjoint raw sites while keeping $N$ existing calls saves $q(cm-\rho-d(K+1))-(h+\lambda m)-dN$.
Frequent sums or products can repay setup. [Minton competition](E6-deriving-skills-from-theories-and-tasks.md) gives diminishing returns as the table grows, since every call faces another successful guard.

**Inlining.** Expand one written reference to $s$ by one level, composing substitutions, wiring ports and renaming binders. The quotient order refines in place, so remains acyclic. Keep the identical primitive order and trim unreachable definitions.
The same primitive wires and order give each surviving occurrence the same focus, prefix receipt multiplicities and private probe outcomes up to renaming. Every surviving competitor therefore has the same trial result, and trimming can only lower prices.
Each exposed child site inherits a subset of its former occurrences. Thus reserves cannot rise, and the exposed instructions cost at most $D_s-h$ in a definition.

**No-1-Use-Memorization Lemma.** On unit-weight runs any skill with just one written reference across runs and definitions strictly increases $J$.
Inlining that reference $\ell$ makes the entire $D_s$ unnecessary. The exposed instructions cost at most $D_s-h$ in a definition. In a run their cost is $\le cN_s+\sum_{k\in I_s}R_k=D_s-h-(\lambda-c)N_s\le D_s-h$.
Hence the saving is at least $h+R_\ell>0$. This applies even to a skill with prepared children. It excludes single-use memorization in every minimum, without promising generalization from repeated identical examples.

**Co-occurrence theorem (unit weights).** Let $W$ call $A$ directly. If their unfolded counts agree, inlining $A$ strictly improves $J$.
Indeed, with $k_{vA}$ written calls in owner $v$ and $m_v$ unfolded copies ($1$ for a run), $m_A=\sum_v m_vk_{vA}$. Here $m_A=m_W$ and $k_{WA}\ge1$. Reachability forces $k_{WA}=1$ and all other summands zero. The lemma forces inlining if retaining that body and those placements. For a fixed nested path, counts are nondecreasing down the path, so equality at the ends gives the same conclusion at its last edge.
Thus a minimum cannot retain a separately learned child used only once per copy of this one wrapper. Two slots in one definition, or one slot and an independent call, escape the argument. Even two distinct contexts need not pay for a definition.

**Corpus co-presence alone is insufficient.** Repeat the checked 49-step decimal slice for `29+1` twice. Take §4 prices except $b=100$. A wrapper including the initial read needs a handle, so even one invocation exceeds the all-raw 98. Yet the closed eight-step calculation in §5, specialized literally, saves $16-9-2(25/16)>0$. Pairing in every run cannot force selection of the wrapper. Even at fixed prices a minimizer can choose raw work or a different cover.

**Prerequisites.** Draw $s\to t$ exactly for references to $s$ in selected $t$. Each satisfies $R_\ell<D_s-h$, since otherwise inlining would weakly lower $J$ and strictly reduce the tie count.
Indeed the reference must cost strictly less even than preparing its expansion on just this site's contexts, by the same argument. This credits only the residual work saved with the children of $s$ already available.
Strict size gives a DAG of [selected preparations](../../../results/modeling-boundaries.md#3-compulsory-prerequisite-dags-cannot-represent-disjunctive-preparations-directly). Another route may use different prerequisites.

**Exact scope.** A benchmark optimum exists. The raw cover is feasible. Each reachable definition has a concrete occurrence, so its graph, explicit subtree holes, sharing, factorizations, wirings and orders come from finite data up to renaming. Strict size bounds nesting, and §3 trials terminate. The replay lemma and alignment proof preserve the checked answers.
§2 returns a feasible upper bound at the declared [effort prices](../../../results/modeling-boundaries.md#2-correctness-and-symmetry-do-not-determine-automaticity-or-transfer). Final cleanup gives the same single-use and direct-edge inequalities by local comparison. It does not establish optimality over the benchmark.

## 4. Three unit-weight corpora

Use $w_j=c=\lambda=h=1$, $\rho=3/2$ and $b=e=d=1/16$ throughout. In equality chains instantiate the law, take symmetry for a backward use and substitute at the indicated occurrence on the right of the accumulated equation. Join independent chains by transitivity.

### Decimal addition

Use [R0 place value](R0-non-cheating-theory-input.md#representation-r--open-terms-with-spelling-constraints). Write $F_j,D_j,Z$ for first, digit and empty tail. Read each label and follow once per arrow.

| Inputs | Observed paths | Output formed from right to left |
| --- | --- | --- |
| 47, 58 | $F_4\to D_7\to Z,\quad F_5\to D_8\to Z$ | $F_1(D_0(D_5(Z)))$ |
| 36, 85 | $F_3\to D_6\to Z,\quad F_8\to D_5\to Z$ | $F_1(D_2(D_1(Z)))$ |
| 999, 1 | $F_9\to D_9\to D_9\to Z,\quad F_1\to Z$ | $F_1(D_0(D_0(D_0(Z))))$ |

Take $[p]=[q](j)$ at each first node, $[q](x)=[r](10x+j)$ at each digit with the argument just reached, and $[r](x)=x$ at the end. Chain by transitivity. Substitute both expansions into the right side of reflexivity of the input sum.
Numerals are left sums of ones. For each of $3+5=8,\ 7+3=10,\ 6+4=10,\ 4+5=9,\ 3+7=10$, reassociate $x+(k+1)$ to $(x+k)+1$ repeatedly at the innermost sum until the numeral is literal.
Thus $7+8=7+(3+5)=(7+3)+5=10+5$ and $6+5=6+(4+1)=(6+4)+1=10+1$. Also $9+1$ is literally $10$, so $9+1=10+0$ by reversed right identity.

**Regrouping $S$.** Given $X,u,v,f$ and a citation of $u+v=10+f$, export

$$
(10X+u)+v=10X+(u+v)=10X+(10+f)=(10X+10)+f
=(10X+10\cdot1)+f=10(X+1)+f.
$$

Use associativity, substitution of the citation, then three triples of law, symmetry and substitution (associativity, multiplicative identity, distribution). Thus $|S|=11$.

**Aligned columns $T$.** Given $A,B,u,v,f$ and the same low-sum premise, write $L=10A,M=10B$. Derive

$$
\begin{aligned}
(L+u)+(M+v)&=((L+u)+M)+v=(L+(u+M))+v\\
&=(L+(M+u))+v=((L+M)+u)+v=(10(A+B)+u)+v.
\end{aligned}
$$

These changes cost $2+2+2+3+3=12$ actions. Independently use $S(A+B,u,v,f)$, then transitivity gives $10((A+B)+1)+f$. Thus $|T|=24$.
The other cut $R$ comprises those twelve actions and the join, importing the conclusion of $S$ instead of the low sum. Both factors are contractible since $A+B$ is an explicit term.

* Use $T(4,5,7,8,5)$ and substitute $4+5=9$ to get $10(9+1)+5$.
* Use $T(3,8,6,5,1)$. Substitute $(3+8)+1=((3+7)+1)+1=(10+1)+1=10+2=10\cdot1+2$ by reassociation, the small sum and reversed multiplicative identity.
* Put $P=10\cdot9+9$. Use $S(P,9,1,0)$ and substitute $S(9,9,1,0)$ at $P+1$ to get $10(10(9+1)+0)+0$, citing the same low equality twice.

Replace each remaining $9+1$ by $10\cdot1+0$ via the two reversed identities. Form the displayed outputs, read, follow and expand them as above. Reverse each output equation and compose. The leading $1$ meets $W$.

### Ordered words in $F_2$

Take `aA`, `baA`, `aAb` with $A$ denoting $a^{-1}$. At $p$, skill $S$ reads $a$, follows to $q$, reads $A$, follows to $t$. With $y=[t]$ it has $[p]=a[q]$, $[q]=a^{-1}y$ by definition.
Here is the left-unit proof with [R0's right-sided laws](R0-non-cheating-theory-input.md#reduced-free-group-words). Put $z=(y^{-1})^{-1}$.

$$
\begin{aligned}
(ey)y^{-1}&=e(yy^{-1})=ee=e=yy^{-1},\\
ey&=(ey)e=(ey)(y^{-1}z)=((ey)y^{-1})z=(yy^{-1})z
=y(y^{-1}z)=ye=y.
\end{aligned}
$$

Cite $yy^{-1}=e$ and $y^{-1}z=e$ again when reused. The lines take $1+2+2+2=7$ and $2+3+3+1+2+1+2=14$ actions.
Substitute at $q$, reverse associativity, use the inverse law and compose with the second line to obtain $[p]=a(a^{-1}y)=(aa^{-1})y=ey=y$.
Including four probes and two definitions, $|S|=4+2+7+14+(1+3+2+1)=34$. Export $t$ and the equality. On `aA` and `aAb` return $t$ directly, respectively empty and `b`. It stays opaque to $S$.

For `baA` read $b$ at $r$, follow to $p$ and take $[r]=b[p]$. Invoke $S$, read empty at $t$ and take $[t]=e$. Substitute $[p]=[t]$ then $[t]=e$ to get $[r]=be$.
Form empty then prepend $b$. Read the new $b$, follow, read its empty child, and use both definitions and substitution for $[\mathrm{out}]=be$. Finish by symmetry and transitivity. All answers are reduced and factor order is preserved.

### Euclid I.1 and dependent transfer

Use the [extended geometry theory](R0-non-cheating-theory-input.md#contextual-geometry) with one I.1 request and two independent transfer requests on fresh prompt pairs.
In each run match arbitrary names $A,B$ with $D(A,B)$. Write $a=d(A,B),\,b=d(B,A)$. The I.1 skill $S$ proceeds as follows.

1. Obtain $0<a$ by separation, $a<a+a$ by increment and $a=b$ by distance symmetry. Substitute once on the rightmost summand and separately on the left to get $a<a+b$ and $b<a+a$.
2. Use the triangle inequalities $x<y+z,\ y<x+z,\ z<x+y$ at $(a,a,b)$, citing the former result twice and the latter once. Infer $\mathrm{Cross}(c(A,B),c(B,A))$. One joint incidence step introduces $C$ with $O(C,c(A,B))$ and $O(C,c(B,A))$.
3. Apply radius separately to get $d(A,C)=a$ and $d(B,C)=b$. Use symmetry of $a=b$ and transitivity for $d(B,C)=a$. Emit $C$ as a variable leaf. Export the leaf, the fresh name with both incidences, the positive length and the two required equations.

Thus $|S|=5+2+5=12$. The transfer skill $T$ uses $S$ followed by $R$, which imports $A,B,C$, positivity $0<a$ and the two equations.
Distance symmetry and transitivity give $d(C,B)=a$. Substitute the two reversed equalities separately into $0<a$ to obtain $0<d(A,C)$ and $0<d(C,B)$.
Apply converse separation twice. With $D(A,C),D(C,B)$ instantiate the ray law at $(A,C,B)$ to introduce one $E$ with $\mathrm{Bet}(A,C,E)$ and $O(E,c(C,B))$.
Radius gives $d(C,E)=d(C,B)$. Emit $E$ and return both leaves. Thus $|R|=2+4+2+3=11$, $|T|=23$. Each transfer uses its own single $C$ throughout, whichever joint witness was chosen.

## 5. Discovery checks and limits

### Worked traces

Use §4 in written order with the two $S$ occurrences inside the aligned sums placed before the independent twelve steps. Make fresh law applications except for the indicated shared citations. For $x+k$ start with reversed associativity, then use law, symmetry and substitution down the left branch. Start $7+8$ by reflexivity and substitution of reversed $3+5=8$, and $6+5$ by reversed associativity. Start $(3+8)+1$ at reflexivity and use fresh reversed identities for the final $9+1$. Join input, calculation and output chains by transitivity.
No skill boundaries enter the search. The following $J$ comparisons charge only the affected work through the indicated acceptance, keeping other actions raw.

| Trace | First pack $(q,m)$ | Next enclosing pack $(q,m)$ | Raw | After first | After enclosing |
| --- | --- | --- | ---: | ---: | ---: |
| Decimal | $(4,11)$ | $(2,24)$ | 70 | $91/2$ | $594/16$ |
| Words | $(3,34)$ | — | 102 | $325/8$ | — |
| Geometry | $(3,12)$ | $(2,23)$ | 58 | $161/4$ | 33 |

* **Decimal.** At each last regrouping substitution, subtract the cone of the cited low sum. The four ordered remainders agree. Free vectors for $X,u,v,f$ are $(4+5,3+8,P,9),(7,6,9,9),(8,5,1,1),(5,1,0,0)$. Abstracting $X$ at its free root matters since even $9$ starts with $+$. Priority 30 beats the repeated law/symmetry pair at 29.
  After contraction, that pair at priority 25 cannot pay even at 26 uses. With $S$ in the empty-focus bucket and at least one varying operand, the price is at least $31/16$ per invocation, saving at most $26/16$ before setup of 3. Next the final join minus the low cone gives priority 23, ahead of numeral prefixes at most 21. It contains one call and thirteen raw instructions. Literal factorization forces $X=A+B$. Both concrete expansions and the rigid $S\to T$ substitution check.
  $S$ alone has $(p,g)=(4,1)$ and costs $30/16$. The [descending-first lift](R1a-verification-audit.md) shares one slot for the left subterm vector $(2,1)$ in both $A$ and $u$. Appending two unit summands gives $A$ and five gives $u$, leaving four slots in $T$. Its guard fails at both standalone $S$ calls. They cost 35 ticks each. The two $T$ calls and the $S$ reserve inside $T$ cost 36 each, so §2.4 selects $26+(2\cdot35+3\cdot36)/16=594/16$.
  With five slots for $T$ under outer-first lifting, both guards pass throughout, giving $26+5(37/16)=601/16$. Flat $S,R$ cost $26+(3\cdot36+3\cdot37)/16=635/16$ since the imported $S$ conclusion matches at both $R$ entries and the second standalone carry.
  Further numeral compression is possible. The two $S$ calls on $999$ share their low predecessor, so extensions through it overlap. Neither is consumed by $T$. The two $T$ calls have different low-proof branches and different input decodings. The next substitutions also differ in position. The edge survives further factoring and inlining at full-corpus $J=3939/16$.
* **Words.** The full cone at $[p]=[t]$ in the two direct runs recurs in `baA` after subtracting the cone producing $p$. The same four probes determine the two definitions and $y$ stays opaque. Priority 66 selects all three ahead of the next pack at 64. With $(p,g)=(1,4)$ the cost is $35+3(30/16)$. There is no repeated wrapper.
* **Geometry.** The three length-12 prefixes and two whole transfers tie at priority 22. Three runs win. Contracting I.1 leaves two matching whole prefixes of twelve instructions including its call. Both skills have $(p,g)=(2,1)$. Each finds $D(A,B)$ by a bijection on the unordered pair. The first price is $28/16$, then $32/16$ for each, giving $13+12+4(32/16)=33$. The I.1 call passes the very same $C$ to the ray derivation.

### Checked Wake slices at `3a772a3`

We reran the [R1b Rev 6 experiment](R1b-empirical-report.md) with one in-memory change to production Sleep. We filtered sites by §2.2 provenance before bucketing. Wake and replay ran unchanged. Hash seeds 42 and 17 agreed on the plans and learned traces. Indices start at zero after alignment. Costs are ticks ($16J$).

| Corpus | Slice sizes | Initial sites | Packs by round | Accepted $(q,m,p,g)$ | Cost trajectory |
| --- | --- | ---: | --- | --- | --- |
| Words | 21,75,75 | 1,681 | 422 → 39 → 10 | $(2,51,6,4),(2,6,1,4)$ | 2736 → 2006 → 1986 |
| Decimal | 49,49 | 716 | 105 → 1 | $(2,29,4,7)$ | 1568 → 1192 |
| Geometry | 22,22 | 330 | 237 → 0 | $(2,22,2,1)$ | 704 → 424 |

All selected expansions passed joint fresh-store replay and site checks. Selected buckets in each final library are distinct, hence each call costs $25+p+g$. These seven training slices yield no edges. The geometry training pair contains only I.1.

* **Words.** The inference cone at 74 imports two handles rooted at the formed answer, so it fails §2.2. The cone at 71 takes 11–56 and 67–71 in `aAb` and `bBa`. It imports $[p]=x[q], [q]=x^{-1}[t], [t]=y[r], [r]=e$ on four input handles and proves $[p]=y[r]$. The second pack reads, follows and defines each letter of the `aA` prefix at 0–5 in `aA` and `aAb`.
* **Geometry.** Both prefixes include all 22 actions, including the joint binder and both incidence facts.
* **Decimal.** Transitivity leaves with old IDs 17,19,21,25,36 group as $(17),(19),(21,25,36)$. The cone at aligned 36 takes 13,21–25,35,36. It proves
  $(10X+9)+1=10X+10=10X+10\cdot1=10(X+1)$
  by associativity, multiplicative identity reversed under congruence, distribution reversed and two joins. The vector $(2,3)$ abstracts to $X$, with $(p,g)=(1,0)$. Both instantiations replay. The zero enters later by congruence and reversed additive identity on the input sum. At 1508 ticks this pure plan loses to the 29-action pack on 3–25,35–38,41–42.
  Forming empty and then digit zero at 26–27 gives a legal site with zero ports. The selected carry contains neither formation. The cut at 43–48 fails §2.2 because it imports the answer root formed at 28 and two descendants.

**Co-occurrence in this cover.** The 29-action region contains the eight actions once. Factoring them only there gives two unfoldings but one written call. Inlining saves $16+26=42$ ticks. An inner carry outside this wrapper could supply a second written use. Cones exclude unrelated interleavings and exact imports exclude unused receipts, but probes feeding genuine premises remain causal. Banning mixed pieces would change the problem.

**Held-out checks.** At seed 42 each arm passed fresh replay at its stated cap and exhausted the budget one tick below.

* **Words `aAaAb`.** After Wake vertex 16, receipts 8, 11, 14 and 16 satisfy the 51-action guard on the suffix with handles $(2,3,4,5)$ and $(x,y)=(a,b)$. Every focus proposed in this run has at most two handles. The sole goal input root adds nothing to a support already containing it. Only the six-action reader dispatches, twice, with all twelve actions retained. Retrieval costs $28\cdot29+10=822$ ticks against $12\cdot16=192$ saved, giving **8,432 learned versus 7,802 primitive**. Prompt provenance alone cannot ensure dispatch or a gain.
* **Decimal `199+1`.** The outer 9 fails the empty-child test. At the inner 9, transitivity at Wake vertex 60 gives $[p]=[r](10\cdot1+9)$. The outer-first slot $X$ in $[p]=[r](X)$ matches this argument. One call contributes 27 of 29 actions at **6,353 versus 135,161**. Forcing the equally priced descending lift fixes $X=Y+1$, which cannot match that argument. All six retrievals then fail at a total run cost of 135,371 ticks.
* **Geometry.** Dependent transfer retains all 22 I.1 actions at **3,037 versus 3,350**. With the separate §4 library, $T$ dispatches on $D(A,B)$ and retains all 23 actions including I.1 at **438**.
