**Tentative solution (unapproved working baseline for R1b; audited by orchestrator and Sol) · Baseline bb37303**

# R1a. Learning a library by factoring checked derivations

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

* Take one typed parameter per external handle or name class and one literal import per outside fact or observation receipt class, including all pattern dependencies. Within each kind, two wires must bind the same resource iff in the same class. Distinct name tokens may denote the same object.
* An explicit sorted working-term parameter records its exact support, the possibly empty set of handle and name classes occurring in its argument. Include these classes even if used only inside terms. Repeated uses require literal agreement. Independent term slots may coincide, as in $X=u=9$ below.
* The guard checks the inputs and cited imports and performs external reads and follows in dependency order against recorded outcomes. A follow binds a pointer, never its meaning. Check patterns and identities as soon as bound. No inference, new spelling or witness is needed to decide the guard.
* The remaining vertices give the effect. Require a symbolic §2 replay with the parameters rigid. Each premise must match literally, each equality step must specify its position or operands, and every local name must be fresh at its binder. Reads on local constructions must follow from the known constructor skeleton. Require every other read to be an external probe. This conservative test can refuse pieces that inspect opaque copies inside new constructions.
* Make available the resulting spellings, observations, facts and names. Export every fresh tuple together with its whole head, even if a consumer uses only part. A client plugs outputs into like-typed inputs by literal substitution and fresh renaming. A later guard can require a fact over that same token. A term of equal value cannot supply a spelling handle.

Use the probe vertices once on success. Guarding a learned move does not give a separate reader. An effect can be as small as exposing a child or proving one equality.
Its evidence of progress is its use in a solution graph, with no promise of decreasing a distance to the goal on other applications.
Skill identity retains the open graph, including observation and binding structure, up to graph isomorphism and renaming. Equal conclusions alone lose intermediates [needed for composition](../results/modeling-boundaries.md#4-extensional-equality-collapses-distinct-procedural-skills).

**Replay lemma.** For any well-scoped match, every realization of the entry context extends through the effect for every sequence of legal joint witness choices.
Indeed, substitute the match in a topological replay. The probes establish exactly the syntax used by defining equations. Formation allocates occurrences according to R0. Literal rule instances survive substitution, including substitution at fixed positions outside parameter holes.
Each existential law supplies its entire head in the current realization. Extend by any satisfying tuple and continue the induction. No step can distinguish two such choices by their denotations.
Consequently wiring two checked pieces with the second guard discharged preserves replay. In particular this proves no assertion about the canonicality of a new answer.

## 2. Where the open graphs come from

Use the following finite search space. These are adaptations of the [dependency mining, explanation and equivalence ideas in E6](E6-deriving-skills-from-theories-and-tasks.md).

1. **Equivalence before alignment.** In a run take disjoint contractible blocks of inference with no fresh binders. Contractible means the simultaneous quotient is acyclic. Hold fixed the boundary resources and every result cited outside. Include the original and all replayable replacements using at most the block action count and only explicit terms and subterms of that run in scope at the block, including its boundary terms.
   Work backward from the exits. Require each replacement vertex to feed an exit. Use §2 rules, including read definitions only with their receipts. Keep the concrete justification of each alternative.
   Thus one may group equal terms in a local equivalence class and align through different representatives, paying for every transport to a literal consumer. For instance, two substitutions at disjoint positions can occur in either order if both intermediate terms occur in the vocabulary.
   For a shorter alignment, given $a=b$ and $b=c$, deriving $b=a$ and substituting on the left of $b=c$ can align with one transitivity step if only $a=c$ exits.
   Relational atoms can be transported by substitution too. No merging of handles, observations or witness events is allowed. Retain just variants replaying the whole run. This finite family of representatives suffices without assuming saturation terminates.
2. **Cuts.** In each variant take all nonempty contractible vertex sets. Expose the incoming wires, retaining citations, and the results, retaining binders. This includes interleaved work and singleton actions. Mark the occurrences by their positions in the solution. No term-size exploration of $T$ supplies candidates.
3. **Lift the explanation.** Align one or more cuts with the same action and wiring skeleton, renaming bound tokens by their producers. Keep rule identities, constructor labels, branches of term positions used by rules, and ordered arguments rigid.
   In explicit term data descend through common symbols or abstract a whole sorted subtree to an input slot. At disagreements abstraction is required. Allow consistent reuse of a slot for equal vectors of aligned subterms. Abstract external names and handles by typed slots, preserving occurrence paths. Never abstract a local result to an entry parameter.
   Propagate the same choices throughout citations and conclusions. Keep exactly patterns passing §1 and reproducing their occurrences by substitution. In particular, a digit read cannot vary while its defining equation stays fixed.
   Freeze one global catalogue before selecting variants. Include all singleton lifts and simultaneous anti-unifications across all runs and variants, even for mutually exclusive cuts.

Alignment, coverage, open factorization and §3 trials all preserve §1 partitions and exact supports. A term argument must be explicit at the site, available or written there with in-scope resources. Under substitution take the union of constituent supports.
An instance reproduces the graph including its cited sources. In an open definition substitute into the child and compare its vertices and wires literally with the parent region, keeping parent parameters rigid.
This **factorization** grants no additional action in R0. Test the enclosing guard on the expanded graph. A child probe on a parent-built handle stays local to the replay, and a parent-produced premise becomes available to the child only after production.

## 3. One minimum over libraries, factorizations and solution covers

Select one variant per run, a set $L$ of lifted graphs, and a partition of each run and selected definition into raw vertices and disjoint instances of selected graphs.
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

**Prerequisites.** Draw $s\to t$ exactly for references to $s$ in selected $t$. Each satisfies $R_\ell<D_s-h$, since otherwise inlining would weakly lower $J$ and strictly reduce the tie count.
Indeed the reference must cost strictly less even than preparing its expansion on just this site's contexts, by the same argument. This credits only the residual work saved with the children of $s$ already available.
Strict size gives a DAG of [selected preparations](../results/modeling-boundaries.md#3-compulsory-prerequisite-dags-cannot-represent-disjunctive-preparations-directly). Another route may use different prerequisites.

**Finite optimum theorem.** Joint enumeration returns a minimum reproducing valid corpus answers.
There are finitely many block choices, bounded-length proof graphs on finite terms, cuts, alignments, subtree choices and slot partitions up to renaming. Each exact cover correspondence fixes its substitutions. Orders, covers, libraries and guard tests are finite. The all-raw cover exists.
Enumerate these choices together and minimize over admissible plans. Expansion terminates by size. The replay lemma handles each open piece. Block replacements preserve their clients and add only consequences for fixed names, leaving every legal witness choice and answer root valid.
Exactness is relative to §2 and the [effort parameters](../results/modeling-boundaries.md#2-correctness-and-symmetry-do-not-determine-automaticity-or-transfer). No efficiency or all-instances guarantee follows.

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

## 5. Exact reuse thresholds

Fix the displayed traces and compare all subsets and partial covers of the indicated occurrences, holding other work raw. These are small exact comparisons within §2. The all-cuts test below has a larger comparison class.
Rigid whole problems occurring once always lose by §3. For example, storing only the literal proof for `47+58`, `36+85` or `999+1` costs its raw count plus $1+3/2+(2+10+1)/16$ each.
The corresponding surcharge for `baA` is $1+3/2+(1+7+1)/16$. Even factoring such a definition cannot save its sole reference.

**One factor.** With $q$ disjoint occurrences of size $m$ on unit-weight runs at common invocation price $s_0$, strict improvement over raw is equivalent to $q(cm-s_0)>h+\lambda m$. Every profitable use saves the same amount before setup.
In words $s_0=3/2+(1+4+1)/16=30/16$. Two uses suffice. All three select $S$ at top level for $35+3(30/16)=325/8$ against $102$ raw. No prerequisite is needed.

**Two factors.** Let $x>0$ occurrences of $S$ stand alone and $y>0$ occurrences of $T$ each comprise $S$ and $R$ of sizes $m,n$. Allow either part raw or learned separately, including inside $T$, or invoke $T$ for the pair.
Fix the primitive order with each pair contiguous, $S$ then $R$, and independent placements. Let the solo prices of $S,R,T$ be constants $s_0,r_0,t_0$ respectively, with $s_0<cm$ and $r_0<cn$.
For $X\in U\subseteq\{S,R\}$ write $E_X$ for all its sites and $r_i(U)$ for the invocation price at site $i$ with library $U$.
With just $S,T$ learned assume constant prices $s,t$ across all placements, including price $s$ inside $T$, and require $s<cm$.
Assume even the largest $T$ price is below $s_0+r_0$. With $[z]_+=\max(0,z)$ define savings relative to $c(xm+y(m+n))$ by

$$
\begin{aligned}
F_0&=\max_{U\subseteq\{S,R\}}\sum_{X\in U}\left(\sum_{i\in E_X}[c|X|-r_i(U)]_+-h-\lambda|X|\right),\\
F_T&=y(c(m+n)-t_0)-h-\lambda(m+n),\\
F_{ST}&=x(cm-s)+y(c(m+n)-t)-2h-\lambda(2m+n),\\
H&=F_{ST}+\lambda m-s.
\end{aligned}
$$

**Threshold theorem.** On unit-weight runs the $S\to T$ library strictly beats raw and every flat library in this family exactly when $H>\max(F_0,F_T,F_{ST})$.
Without $T$, fixed prefixes make the positive savings independently attainable for each $U$. An unused skill cannot maximize this expression since trimming saves its setup and never raises any site price. The empty set gives zero.
Given any plan using $T$, compare directly with invoking $T$ on every pair, writing $R$ raw inside $T$ and keeping $S$ only if still used. Each split cost at least $s_0+r_0$, strictly more than the new invocation.
Writing $R$ raw adds at most $\lambda n$ if previously referenced inside $T$, covered by its setup $h+\lambda n$. Each surviving reference costs at most its former price, since even the enlarged set of contexts for $S$ inside $T$ now has constant price $s$, no greater than any previous price with additional competitors.
Hence the flat possibilities to compare are $T$ alone or both $S,T$ with $S$ used on every standalone occurrence. These give $F_T,F_{ST}$.
Factoring the one $S$ in the written $T$ saves $\lambda m-s$ more, giving $H$. This exhausts the choices.

| Corpus | $(x,y)$ | $(p,g)$ for $S,R,T$ | $16(s_0,r_0,t_0)$ | $16(s,t)$ | Raw | Best flat | $S\to T$ |
| --- | --- | --- | --- | --- | ---: | ---: | ---: |
| Decimal | $(2,2)$ | $(4,1),(5,1),(5,1)$ | $(30,31,31)$ | $(37,37)$ | 70 | $635/16$ | $601/16$ |
| Geometry | $(1,2)$ | $(2,1),(3,3),(2,1)$ | $(28,31,28)$ | $(32,32)$ | 58 | $273/8$ | 33 |

Even counting every compatible guard as successful gives $T$ at most $44/16$ and $32/16$ respectively. Both flat minima use $S,R$. Common raw work is omitted.
All three decimal skills share the empty focus. The low sum admits $S,T$ throughout, giving $(24+9+2+2)/16$ together. With $S,R$, the price is $36/16$ plus $1/16$ wherever $R$ finds an $S$ conclusion with $X=A+B$.
This happens at both $R$ entries and at the second standalone $S$, since the first used $P=10\cdot9+9$. Thus flat costs $26+(3\cdot36+3\cdot37)/16=635/16$ and nested costs $12+14+5\cdot37/16=601/16$.
In geometry both $(A,B)$ and $(B,A)$ let each guard find $D(A,B)$ by the corresponding bijection. All four written $S,T$ references retain $32/16$, giving $13+12+4\cdot32/16=33$ under either ordering. The putative $131/4$ would require charging only one success per reference.

**A certificate over all geometry cuts.** Fix the three displayed proofs, including transitivity in each I.1 and two separate reversals per transfer. Allow every §2 cut and lift on these traces.
Color vertices by law or action, distinguishing substitution positions by one-based argument paths from the relation symbol. The rigid rules and paths of §2 preserve colors in every instance. Their counts are

| Count | Colors |
| ---: | --- |
| 2 | ray |
| 3 | separation, increment, substitutions at $<.2.2$ and $<.1$, crossing, joint incidence |
| 4 | substitution at $<.2$, converse separation |
| 5 | distance symmetry, transitivity, emit |
| 7 | equality symmetry |
| 8 | radius |

In a best flat library let $M$ be the set of distinct invocation counts per skill. Then $M\subseteq\{2,\ldots,8\}$ by the single-use lemma and color preservation.
A raw vertex accounts for one occurrence of its color, a definition vertex for $m\in M$. The least number of such vertices to supply $k$ occurrences satisfies $D(0)=0$ and $D(k)=1+\min_{j\in\{1\}\cup M,\ j\le k}D(k-j)$.
Each invocation costs at least $13/8$ since every nonempty cut needs a parameter or import (there are no point constants) and the chosen guard succeeds.
Counting only one header and one group of invocations per distinct multiplicity gives the lower bound $|M|+(13/8)\sum_{m\in M}m+\sum_{\text{colors }a}D(k_a)$.
For $|M|=0,1,2,3$ minimizing this recurrence over the subsets gives respectively $58,271/8,265/8,293/8$, attained at $\varnothing,\{3\},\{2,3\},\{2,3,4\}$.
For four or more the bound is at least $14+4+13\cdot14/8$. Thus $33$ beats every flat cover. Every optimum on these fixed traces has an edge, without identifying which edge.

**All cuts and variants.** Repeat a unit corpus $q\ge1$ times. A fixed plan repeated with shared definitions costs $F+qB$ for setup $F$ and one corpus replay $B$, since duplicate contexts leave reserves unchanged.
Freeze the global catalogue of lifts of cuts across **all** variants, including singleton lifts, before selecting one variant per run. Duplicate cuts impose no new alignment constraints. Enumerate every one-copy flat plan $P$, including raw, with costs $F_P,B_P$.
For any flat solution on $q$ copies, repeat its cheapest covered copy priced under the full library, even if other copies chose different variants. Flat definitions have no internal reserves and trimming unused skills only helps. Conversely each $P$ repeats, giving exact flat minimum $\min_P(F_P+qB_P)$.
The proposed plan strictly beats it exactly for integers $q$ satisfying every bound

$$
q>\frac{F-F_P}{B_P-B}\ (B_P>B),\qquad
q<\frac{F_P-F}{B-B_P}\ (B_P<B),\qquad F<F_P\ (B_P=B).
$$

This interval can be empty. Reuse amortizes learning, while competition can make a library more expensive on each further replay.
