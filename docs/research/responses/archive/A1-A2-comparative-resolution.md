# A1–A2: comparing inference units and routine-work requirements

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Results

This response addresses the fifth A1/A2 briefs. The attached texts match the repository versions at commit **9e941147950f2eb7131f69dc29e712f479464787**, apart from a trailing newline. The current charter, B1/B2/B3 questions, and review of the fourth response are the dependencies used here. The fourth review accepts the essential-support construction and its conditional coverage results; the present task is to compare the competing divisions and justify which distinctions their graphs must preserve. [A1] [A2] [Review]

There are four different conclusions.

1. **Several rival divisions are completely derivable and comparable.** On finite Horn sources, all sound guards, essential supports, minimal generating bases, unavoidable generators, packet finders, and their specified protocols have effective, exhaustive constructions. Minimal premises do not imply an indecomposable inference. A unique fine basis exists on a precisely characterized class; on the acyclic unary subclass it is the cover relation of the theory-derived order. On general finite Horn sources an invariant choice of one minimal basis need not exist.
2. **Required observations exclude some identifications and validate others.** Equality of eventual consequences does not preserve the application domain of a selected inference, its exported intermediate evidence, or which parts of its use are supplied by prior routines. Whole-packet finding and singleton search have the same final packet behavior under private temporary references, but a mastered whole-packet finder need not supply its individual searches. A generic checked-ticket executor can preserve work if its checking and ticket-construction phases remain represented.
3. **The residual transfer choice is a project requirement with exact consequences.** Renaming the entire theory and routine library is different from giving a fixed library every symmetry-related ability. Both named and transport-closed accounts satisfy the common formal requirements used below. They disagree on the very same specified-move task. All policies in the declared finite reversible-adapter class are classified, their equivalences are proved, and an algorithm decides whether an adapter or replacement is already implemented by the declared routines. Thus the remaining choice is not an unproved claim that a mathematical correspondence might exist.
4. **One explicit preservation requirement gives a canonical preference.** Once the routine account is fixed, require that every exact capability state remain expressible, combine mastered units by routine closure, and minimize the number of generator capabilities. The join-irreducible capabilities are then the unique minimum family. This eliminates redundant dispatcher units while preserving weaker, independently usable black-box abilities. Their order graph alone can still lose joint capabilities, so the recovery data are specified too.

The conclusions are scoped. They do not assert that every finite procedure is one skill, that a complete algorithm is automatically routine, or that the project's optimal-DAG question has been solved. The current charter requires those distinctions to be justified. This response derives complete alternatives, rejects specific false claims, and identifies the exact requirement that changes the disputed merger or prerequisite. [Charter]

### What each part establishes

| Part | Question resolved |
|---|---|
| I.1–I.5 | Complete rival inference families; which equalities really agree; the exact completeness scope of unavoidable generators |
| I.6–I.9 | Independently usable factors and all factorization choices; boundary effects; the natural-choice obstruction; transport between theories |
| I.11 | Body finders, all packet finders, singleton search, initial evidence, and checked-ticket execution |
| II.1–II.3 | Independent grounds for the task comparisons; rival observation requirements; reasoning with operations |
| II.4–II.8 | Complete transfer-policy classification; fixed-task disagreement; mergers; alternative evidence-search units; tagged dispatchers |
| II.9–II.11 | Concrete graphs and prerequisite decisions; complete-graph recovery; the exact project decision |
| III | Complete finite decision procedure for adaptive implementations and exact capability substitution |
| IV | A conditional, canonical minimum generator construction once routine-task preservation has been fixed |
| V | Requirement-by-requirement closure, executable checks, and pinned sources |

“Routine” below always refers to an explicitly declared export or routine command language. A correctness proof establishes that an implementation works. Crediting its execution, its controller, or its selection as routine is stated separately. Graph construction may calculate a method without making the work of selecting that method disappear from the user's task.

## Part I. Rival divisions derived from the same theory

### I.1. Source, public boundary, and independently justified structure

Let \(A\) be a finite set of addressed judgments. A finite definite Horn presentation \(T\) determines its closure operator

\[
C=C_T:\mathcal P(A)\longrightarrow\mathcal P(A).
\]

An explicit store \(K\subseteq A\) records the judgments currently materialized; it need not equal \(C(K)\). The elementary mathematical questions are whether a proposed conclusion follows from supplied judgments, which judgments suffice, and which additional judgments an execution makes available. These questions justify retaining \(C\) and the judgment addresses before any skill partition is proposed.

A source isomorphism is a bijection \(\rho:A\to A'\) satisfying

\[
\rho[C(S)]=C'(\rho[S])\qquad(S\subseteq A).
\tag{1}
\]

This preserves every addressed consequence question. A redundant clause addition or deletion leaves \(C\) unchanged. It is therefore an allowed presentation change for the consequence tasks in this note. Proof terms, textual proof search, and the wording of primitive clauses are outside this source equality unless separately supplied as task data.

Three starting interfaces must remain distinct:

1. The desired conclusion \(a\) and a store handle are given; a sufficient support still has to be found.
2. A rule \((S,a)\) and a store handle are given; the references witnessing \(S\subseteq K\) still have to be found or their absence recognized.
3. The rule and those references are given; its one-conclusion update can be executed.

Deriving the rule family addresses none of these work differences by declaring them free. It supplies all mathematically admissible supports and their application conditions.

### I.2. A finite range of rival rules

We compare four axes suggested directly by these tasks: whether demanded evidence must be essential, whether a contract may have a nontrivial inference decomposition, whether a generating subfamily is chosen, and whether intermediate judgments/protocol choices are observed. They yield the following complete finite families.

#### 2.1 Every sound guarded one-conclusion contract

\[
Q_C=\{(S,a):S\subseteq A\setminus\{a\},\ a\in C(S)\}.
\tag{2}
\]

The guard demands exactly the listed judgments. Its local partial operation is

\[
F_{S,a}(K)=K\cup\{a\},\qquad
\operatorname{dom}(F_{S,a})=\{K:S\subseteq K\}.
\tag{3}
\]

Validity does not require novelty. A progress invocation additionally requires \(a\notin K\).

#### 2.2 Every essential-support contract

\[
P_C=\{(S,a)\in Q_C:
 a\notin C(S\setminus\{s\})\text{ for every }s\in S\}.
\tag{4}
\]

The single-removal test is equivalent to inclusion-minimality by monotonicity. It asserts that each demanded premise is necessary for that support to establish that conclusion. It does **not** assert that the inference has only one independently usable phase.

#### 2.3 Every inclusion-minimal prime generating basis

For \(B\subseteq P_C\), let \(C_B\) be closure by iterating rules in \(B\). Define

\[
\mathfrak B_C=
\{B\subseteq P_C:C_B=C,\ \text{and }C_{B\setminus\{r\}}\ne C
  \text{ for every }r\in B\}.
\tag{5}
\]

This is a family of alternative candidate sets, not a canonical choice of one set. Its members are minimal under deletion, rather than necessarily smallest in cardinality.

#### 2.4 Every unavoidable prime generator

\[
I_C=\{r\in P_C:C_{P_C\setminus\{r\}}\ne C\}.
\tag{6}
\]

This canonically extracts the prime contracts that every generating basis requires. §I.5 proves its exact completeness scope. §I.6 derives a familiar fine division—order covers—and all its protocols intrinsically from a substantial source subclass, without assuming a primitive method graph.

These alternatives do not purport to enumerate all human heuristics. Each completely enumerates a stated class of finite inference contracts or protocols. A proposed heuristic outside those criteria needs its own derivation and completeness claim.

### I.3. Complete algorithms

For \(n=|A|\), compute \(C(S)\) for each of the \(2^n\) supports by ordinary finite Horn saturation. Then:

1. Enumerate all \((S,a)\), \(a\notin S\), and retain exactly those satisfying (2).
2. Test each single-premise deletion to obtain (4).
3. Enumerate every subset of \(P_C\), compute its closure table, retain those whose table equals \(C\), and discard each retained subset with a retained immediate deletion. The result is exactly (5).
4. For each prime \(r\), compute the closure table of \(P_C\setminus\{r\}\). This gives (6).
5. To enumerate all progress protocols over any selected finite rule family, enumerate all starting stores and all successive valid additions of novel conclusions. A path has length at most \(n\), so the search is finite. For each step retain the chosen rule and its demanded support; erasing them is a separate quotient.

These are exponential or worse algorithms, but they terminate and are complete. No family of methods is assumed at the start. All tests use the finite source closure, supplied judgment addresses, and the explicitly chosen criterion.

For each positive entailment, forward chaining can retain the rule and prior
judgment references used when its head is first added. This constructs a
finite proof certificate as well as the closure answer. The certificate's
internal spelling is not an extra skill identity in the proof-irrelevant
account. If all admitted progress certificates are wanted, the bounded path
enumeration above supplies them rather than making an arbitrary proof choice
part of the source equality.

**Completeness of the prime family.** If \(a\in C(K)\setminus K\), some inclusion-minimal \(S\subseteq K\) entails \(a\), since \(K\) is finite. Thus \((S,a)\in P_C\). Conversely any such prime with \(S\subseteq K\) entails \(a\). Hence

\[
a\in C(K)\setminus K
\iff a\notin K\ \land\ \exists(S,a)\in P_C\;(S\subseteq K).
\tag{7}
\]

In particular \(C_{P_C}=C\), so \(\mathfrak B_C\ne\varnothing\). This proves full coverage of essential one-conclusion contracts and of every novel one-conclusion consequence, not full coverage of every possible heuristic.

### I.4. Same available conclusions does not mean same candidates

#### Theorem I.1: sound and prime rules give the same unlabeled progress transitions

Let

\[
E_R=\{(K,K\cup\{a\}): (S,a)\in R,\ S\subseteq K,\ a\notin K\}.
\]

Then \(E_{Q_C}=E_{P_C}\).

**Proof.** One inclusion follows from \(P_C\subseteq Q_C\). For a sound rule enabled at \(K\), minimize its support to a prime support \(U\subseteq S\subseteq K\). The prime rule makes exactly the same one-fact update. ∎

This equality erases **which rule was selected and which evidence it demanded**. It is equality of family-level transition relations. It is not a bijection between candidate operations, a proof that their guards are interchangeable, or a justification for merging their mastery capabilities.

There is also an exact equality condition:

\[
Q_C=P_C
\iff
\forall(S,a)\in P_C,\quad S=A\setminus\{a\}.
\tag{8}
\]

If a prime support omits another judgment, adjoining that judgment gives a sound nonprime support. Conversely every sound support includes a prime support; when that prime already exhausts \(A\setminus\{a\}\), the two supports must coincide. The empty prime family satisfies the condition vacuously.

#### Theorem I.2: guard-sensitive substitution and complete derivation participation distinguish all these candidates

The map \((S,a)\mapsto F_{S,a}\) in (3) is injective on \(Q_C\).

**Proof.** Equality of partial-map domains identifies their unique inclusion-minimal store, so it identifies \(S\). At \(K=S\), the result is \(S\cup\{a\}\); because \(a\notin S\), equality identifies \(a\). ∎

Contexts that can observe definedness and the exact resulting materialized store therefore distinguish every pair of distinct candidates. Every candidate also has a one-step progress invocation from \(K=S\). If admitted derivations include all such invocations and selected rule identities are retained, the one-step derivation of one candidate separates its participation support from every other candidate. Thus both equality proposals are discrete on \(Q_C\), on \(P_C\), and on any selected basis, under these precisely stated inputs.

Therefore \(Q_C\) and \(P_C\) are B1-equivalent under these equality proposals **only when their candidate sets are literally equal**, equivalently (8). Their family-level transition agreement does not establish B1 equivalence.

**Decision.** If the independent work requirement is “every demanded item must be necessary to this inference,” \(P_C\) is the unique full family meeting it; \(Q_C\setminus P_C\) is excluded by a concrete failed deletion test. Without that requirement, an extra guard could itself be an intentional recognition task. Logical redundancy alone does not prove that every guarded heuristic is illegitimate.

This decision concerns the inference with output \(a\). If a complete service also exports the references found for every member of \(S\), replacing \(S\) by a smaller prime support can discard additional reusable references. The theorem therefore does not establish that a prime service dominates the corresponding nonprime **finder plus inference service**. §I.11 derives the finder alternatives separately.

### I.5. Generating bases expose genuine intermediate work

#### Theorem I.3: a prime generating basis has the full one-step interface exactly when it is the full prime family

For every \(B\in\mathfrak B_C\),

\[
E_B=E_{P_C}\iff B=P_C.
\tag{9}
\]

**Proof.** The reverse implication is immediate. Suppose \(r=(S,a)\in P_C\setminus B\). If a rule \((U,a)\in B\) were enabled at the initial store \(S\), then \(U\subseteq S\). Prime minimality of \(S\) forces \(U=S\), contrary to \(r\notin B\). Thus \(B\) cannot add \(a\) in one step from \(S\). It can eventually derive \(a\), since \(C_B=C\); every such progress derivation must first materialize another judgment. ∎

This is a structural difference, not a cost assignment. A missing direct contract requires at least one independently usable intermediate judgment under the visible materialization interface. Both families have the same eventually attainable individual conclusions, but not necessarily the same attainable exact stores: the basis expansion can leave additional intermediate judgments materialized.

#### Theorem I.4: unavoidable primes and unique-basis sources

\[
I_C=\bigcap_{B\in\mathfrak B_C}B.
\tag{10}
\]

Moreover,

\[
C_{I_C}=C
\iff |\mathfrak B_C|=1.
\tag{11}
\]

When these conditions hold, \(I_C\) is the unique minimal prime basis.

**Proof of (10).** If deleting \(r\) from all primes destroys completeness, every complete subfamily requires \(r\). If deletion preserves completeness, a minimal generating subset of that deletion exists and omits \(r\).

**Proof of (11).** If \(I_C\) generates \(C\), every minimal basis includes a complete subfamily \(I_C\), so minimality forces equality. Conversely, if the unique basis is \(B\), every generating subset of \(P_C\) includes a minimal basis and hence includes \(B\). Consequently each member of \(B\) is unavoidable; (10) gives \(I_C=B\). ∎

Thus **finite closure structures with a unique minimal prime basis** form an effective, isomorphism-invariant source class on which the fine-generator rule is complete and canonical. This is a positive answer beyond unary theories. On other closures, \(I_C\) still supplies every unavoidable prime, but cannot be advertised as a complete generating family. §I.8 supplies a general obstruction to repairing that failure by canonically choosing one arbitrary minimal basis.

The theorem does not establish that unavoidable generators, or all prime contracts, are the only heuristics whose application can become automatic. It establishes the exact consequences of those rival mathematical qualification rules.

### I.6. Intrinsic factors and protocols in acyclic unary theories

Assume

\[
C(\varnothing)=\varnothing,
\qquad C(S)=\bigcup_{s\in S}C(\{s\}),
\tag{12}
\]

and assume singleton consequence is antisymmetric:

\[
y\in C(\{x\})\ \land\ x\in C(\{y\})\implies x=y.
\tag{13}
\]

These semantic conditions characterize the finite consequences of acyclic unary implication systems without facts, including presentations with redundant clauses. Define

\[
x<y\iff x\ne y\ \land\ y\in C(\{x\}).
\]

This is a strict partial order. Equations (12) imply

\[
P_C=\{(\{x\},y):x<y\}.
\tag{14}
\]

Every prime therefore has a minimal singleton premise, including every transitive composite. This directly separates premise minimality from factor indecomposability.

#### Theorem I.5: covers are the unique minimal prime basis

Let \(x\prec y\) mean \(x<y\) with no \(z\) satisfying \(x<z<y\). Then

\[
H_C=\{(\{x\},y):x\prec y\}
\]

is the unique member of \(\mathfrak B_C\), and \(I_C=H_C\).

**Proof.** Finiteness makes every comparable pair a finite composite of covers; recursively insert an intermediate until no gap remains. Hence covers generate \(C\). Every prime generating family must contain every cover. Otherwise a derivation of \(y\) from \(x\) would use a nontrivial chain with an intermediate \(z\), contradicting the cover condition. Since every complete family contains the complete subfamily \(H_C\), deletion-minimality forces equality. ∎

There is an exact agreement condition:

\[
P_C=H_C
\iff \text{there are no three distinct }x<y<z.
\tag{15}
\]

Thus both rival divisions are complete and canonical on the same theory. They coincide exactly at order height at most two. Otherwise the prime division admits additional contracts with theory-derived, independently usable intermediate factors.

#### Complete derivation of the protocol family

Enumerate all nonempty directed paths in the cover graph \(H_C\). Equivalently, enumerate all finite sequences

\[
x_0\prec x_1\prec\cdots\prec x_m,
\qquad m\ge1.
\tag{16}
\]

This is exactly the family of saturated linear singleton-inference protocols. Every member satisfies the stated condition, and every protocol satisfying that condition is listed. Each comparable endpoint pair has at least one such protocol. The source determines the cover graph and all its paths; it does not start with an assumed free path category.

Adjoin identity paths for composition. Concatenation gives the free category on the theory-derived cover graph. There is a canonical functor to the thin entailment category, mapping a path to its endpoint contract. It is surjective on each nonempty hom-set. It is injective on every hom-set **iff every comparable pair has exactly one saturated chain**.

This gives a second exact comparison. Endpoint-only contexts identify all parallel protocols. Contexts that can inspect the intermediate judgment trace distinguish different paths. If whole protocols themselves are admitted invocable types, the one-invocation derivation separates their participation supports; participation equality is then finer than endpoint-only substitution precisely when parallel protocols exist. If the counted types are instead cover edges, that is a different candidate set and must be compared as such.

### I.7. Export boundaries are mathematically consequential

For a noncover contract \(x\Rightarrow y\), let a cover factorization be (16) with \(m\ge2\), \(x_0=x\), \(x_m=y\).

Starting with exactly \(K=\{x\}\), the direct local contract (3) produces

\[
\{x,y\},
\]

whereas a protocol that materializes every intermediate produces

\[
\{x_0,x_1,\ldots,x_m\}.
\]

These exact stores differ. A client asking for an intermediate judgment distinguishes them. If the macro instead uses local temporary judgments and exports only \(y\), its target-output contract can agree with the direct operation. That agreement depends on an explicit scoping/projection boundary, not merely on both computations proving \(y\).

Consequently:

- Covers are indecomposable in the **thin judgment-entailment category**.
- A one-fact progress update is already indecomposable under exact visible-store composition: two positive additions cannot finish with only one added fact.
- The cover expansion of a prime contract is not an equality of exact visible-store operations unless the intermediate exports are deliberately hidden.

The theory supplies both the intermediate judgments and their standalone application conditions. Which exports a skill promises must be specified. Recovering a hidden protocol description from a vertex does not show that mastery of that vertex exports every factor capability. Conversely, excluding a composite vertex does not necessarily lose its description: a labeled cover graph recovers every comparable contract and every cover protocol.

The source therefore resolves the mathematical decomposition, but that decomposition alone does not decide whether the composite has an additional vertex, whether mastering it exports its factors, or whether mastering the factors makes the composite's recognition and control routine.

### I.8. No natural minimal-basis choice on all finite Horn sources

**General claim.** A finite source can determine all admissible minimal bases without distinguishing any one of them invariantly. Therefore choosing one basis and declaring its members the skills is not a canonical construction on all finite Horn sources.

For this claim only, take \(n\ge3\) judgments and

\[
C(\varnothing)=\varnothing,
\qquad C(S)=A\quad(S\ne\varnothing).
\tag{17}
\]

The prime family consists of all directed singleton implications between distinct judgments. A subfamily generates \(C\) exactly when its directed graph is strongly connected. Thus minimal prime bases are precisely edge-minimal strongly connected subgraphs.

Every permutation of \(A\) is an automorphism of \(C\), and the permutation group acts transitively on the prime implications. An invariant subset of \(P_C\) must therefore be either empty or all of \(P_C\). The empty subset is incomplete. The full subset is not minimal: any arrow factors through a third judgment and can be deleted. Hence no minimal basis is invariant under all source automorphisms.

A rule selecting one minimal basis naturally under all isomorphisms would have to select an automorphism-invariant basis on this source, which is impossible. The full family \(\mathfrak B_C\) is invariant and completely computable. Also \(I_C=\varnothing\), since every prime factors through another judgment; it is therefore incomplete.

For \(n=3\), the verifier enumerates five minimal bases: two directed cycles with three arrows and three bidirectional paths with four arrows. All six permutations preserve the source; none of the five bases is fixed by all six. These facts illustrate the general proof and are not needed as premises of it.

This obstruction applies to selecting a minimal **prime-rule subset** without further data. It does not rule out canonical larger candidate families, a canonical family of choices, an invariant quotient with a different stated meaning, or a different theory-derived skill construction.

### I.9. Correspondences and their limits

An isomorphism (1) transports \(Q_C\), \(P_C\), every member of \(\mathfrak B_C\), and \(I_C\) by

\[
(S,a)\longmapsto(\rho[S],\rho(a)).
\]

It transports exact guards, materialized updates, prime deletion witnesses, and all progress protocols. On the unary subclass it transports the entailment order, its covers, and every saturated path. These statements follow directly by applying (1), and its inverse, to the defining tests. They do not depend on a skill equality chosen afterward.

A general consequence-preserving map need not preserve primality or indecomposability. It can merge premises, strengthen the target theory, or make a formerly essential condition dispensable. A monotone map between entailment posets always maps each source contract to a target contract. Even an order embedding can map a cover to a noncover if the target introduces an intermediate judgment.

On general finite sources the directed condition is explicit:
\[
f[C(S)]\subseteq C'(f[S])\qquad(S\subseteq A).
\]
Enumerate every function \(f:A\to A'\) and test every \(S\) to obtain the
complete family of such maps. Enumerating bijections and testing equality
instead gives every source isomorphism. Both searches terminate.
For a source contract \((S,a)\), its full translated boundary is the sound
contract \(f[S]\Rightarrow f(a)\). If \(f(a)\in f[S]\), a supplied reference can
be reused. Otherwise every essential target realization is obtained by
enumerating the target prime supports \(U\subseteq f[S]\) for head \(f(a)\).
There is at least one by prime completeness. The possible progress protocols
over a chosen target basis are likewise enumerated from the initial store
\(f[S]\). Keeping the full translated boundary, rather than committing to
one smaller support, retains all alternatives for a later translation.
Soundness is preserved; reflection of inapplicability, exact intermediate
exports, and routine credit require the stronger corresponding hypotheses.

For protocol-level maps, there are two exact options:

1. Restrict to cover-preserving order embeddings. Map each cover to its corresponding cover and extend by concatenation. The construction respects identity and composition.
2. Add refinement data: for each source cover, choose a target cover path between the mapped endpoints. All admissible choices are finite and derivable. A chosen assignment extends uniquely to paths by substitution; assignments compose by substituting the chosen target paths.

Without a selected refinement, the theory determines the whole set of possible expansions. Do not assert that “all expansions” automatically gives a strictly compositional correspondence: expanding first through an intermediate theory can force a visit to one of its judgments, whereas the final target may admit a different route between the same endpoints. The contract-level map remains canonical. The protocol-level choice must be retained or its weakened composition law stated.

The protocol alternatives above are stated for order embeddings, so distinct
source endpoints remain distinct. A general monotone map may identify them;
its translated contract is then an identity, and its path interpretation must
admit the corresponding empty path.

Thus arbitrary choices are characterized by exact admissible paths and exact source/target boundaries. The result is not that every theory relationship has the same effects on skill candidates.

### I.10. B1 consequences and the precise remaining choice

| Rival rules | Proven agreement | Proven disagreement | Result for B1 |
|---|---|---|---|
| All sound guards versus prime guards | Same family-level one-fact progress transitions | Different selected-operation domains whenever (8) fails | Equivalent only after the disputed guard observations are erased; prime rules are complete for essential evidence |
| All primes versus a minimal basis | Same eventual individual consequences from every store | A missing prime requires an intermediate before its conclusion, by (9) | Different candidate eligibility; full graph recovery can retain both descriptions, but does not settle routine capability |
| Unavoidable primes versus all bases | Every basis includes the unavoidable rules | Unavoidable rules can be incomplete | Complete canonical fine division exactly on unique-basis sources, by (11) |
| All primes versus covers on acyclic unary sources | Both derived canonically and complete for entailment | Extra composite contracts exactly when (15) fails | Concrete factorization resolves minimal-premise ambiguity; it does not itself credit composition as routine |
| Endpoint contracts versus saturated protocols | Same attainable endpoint judgments | Different intermediate traces exactly where parallel paths exist | Equality depends on an independently stated export/observation boundary |

Several exclusions are now unconditional within their stated claims. Raw presentation rules do not give a source-invariant consequence construction under redundant edits. Unavoidable primes do not give a complete generator family on every finite Horn source. Guard-erased family transition equality does not establish equality of selected candidate operations. A cover factorization with visible intermediates does not equal a one-fact store update. A naturally selected minimal prime basis does not exist on all finite Horn sources.

The surviving prime and fine-generator accounts are **not** separated merely by soundness, full entailment coverage, complete candidate generation, or source-isomorphism invariance: the theorems prove those properties for both on the unique-basis class. Nor does storing the complete fine graph force the corresponding skill policy; it can recover every composite contract while declining to give each an independently mastered vertex.

An additional project requirement must decide the following concrete issue: does a factorable contract qualify for an independent mastery capability, and, if so, exactly which recognition, parameter-selection, evidence-finding, control, and intermediate-export abilities does that capability include? The charter says complex tasks may compose heuristics and explicitly leaves open which parts of a complete algorithm can become automatic. It does not state closure of skill eligibility or routine capability under valid mathematical composition.

These are the qualifications in the current charter, not claims about the
process of acquiring automaticity. [Charter]

The mathematical result needed for a proposed collapse is a **work-interface substitution theorem**: on every admitted initial boundary and adaptive continuation, the proposed replacement must preserve the promised results, definedness, reusable intermediate references, and the residual work not supplied by the mastered abilities. A theorem observing only the final judgment is insufficient when an intermediate reference is among the promised observations. A counterexample at one of those interfaces rejects that collapse under that requirement. If both interfaces are deliberately admitted as alternative project requirements, the output must preserve both verdicts as conditional constructions; a theorem about closure alone cannot choose which interface the charter should require.

This is a delimited nonuniqueness result, not a general impossibility claim about theory-derived skills. It identifies two complete, invariant positive constructions, proves where they differ, rules out several false identifications, and identifies the exact additional mastery obligation needed to choose between the survivors.

### I.11. A further derived division: finding an evidence packet

The addressed evidence interface supplies another plausible family, independently of whether its members entail a novel judgment. For every \(F\subseteq A\), define

\[
\operatorname{Find}_F(K)=
\begin{cases}
\text{the references for every }f\in F,&F\subseteq K,\\
\mathrm{failure},&F\nsubseteq K.
\end{cases}
\tag{18}
\]

The store is opaque and read-only. Failure returns no partial references. There is one candidate for every nonempty packet; the empty packet needs no evidence retrieval. The entire family is derived by enumerating the subsets of the source judgment set. Its completeness claim is for exactly these all-or-nothing packet-finding tasks, not arbitrary recognition heuristics.

Compare all packet finders, the distinct demanded-body finders of \(P_C\), and the singleton finders. These are different candidate divisions grounded in the same addresses and task interface. Full packet finding includes work not demanded by any novel inference: a judgment with no nonidentity consequence can still need to be located or distinguished from absent evidence.

#### Theorem I.6: exact composition criterion for packet finding

Let \(\mathcal R\subseteq\mathcal P(A)\) be the supports of the available finder operations. Permit finite adaptive calls, branching on success/failure, reference forwarding, and private local temporary references. Then

\[
\operatorname{Find}_F\text{ is implementable uniformly for all initial }K
\iff
F=\bigcup\{U\in\mathcal R:U\subseteq F\}.
\tag{19}
\]

**Sufficiency.** Invoke the available finders whose supports lie in \(F\). If any fails, return failure and discard the private temporary references. If all succeed, their references cover exactly \(F\), so return that packet. The returned success/failure and references agree with (18) for every \(K\).

**Necessity.** If the right side misses \(x\in F\), compare \(K=F\) and \(K'=F\setminus\{x\}\). A finder with support outside \(F\) fails on both. Every available support lying in \(F\) omits \(x\), so it succeeds with identical references on both. All possible adaptive transcripts are identical, whereas \(\operatorname{Find}_F\) succeeds on \(K\) and fails on \(K'\). No permitted composition implements it. ∎

In particular the singleton finders form the **unique deletion-minimal family of packet finders capable of implementing every packet finder**. They suffice by (19). Implementing \(\operatorname{Find}_{\{x\}}\) forces the singleton support \(\{x\}\) to be available, again by (19). Thus all packet finders and singleton finders have the same complete private-boundary packet-finding functionality while prescribing \(2^{|A|}-1\) versus \(|A|\) candidate operations. A whole-packet candidate and its singleton protocol agree at the declared final interface; public intermediate successes would refine that interface.

The demanded-body finders alone suffice for every packet iff they include every singleton. For a particular target packet, (19) gives the exact weaker condition. This is an actual comparison on the same theory, rather than a declaration that inference bodies supply every recognition heuristic.

#### Supplied references change the exact criterion

Suppose valid references \(J\subseteq A\) are supplied in advance, so initial stores range over \(K\supseteq J\). They need not lie in the requested packet \(F\). Then

\[
\operatorname{Find}_F\text{ is implementable}
\iff
F\subseteq J\cup\bigcup\{U\in\mathcal R:U\subseteq F\cup J\}.
\tag{20}
\]

For sufficiency call the indicated finders, combine their references with \(J\), and project to \(F\). If a call fails, the missing judgment cannot be in the already supplied \(J\), so it belongs to the requested \(F\) and failure is correct. For necessity choose an uncovered \(x\in F\) and compare stores \(F\cup J\) and \((F\cup J)\setminus\{x\}\). Every available finder returns the same report on both, while the target differs. This proves the claimed sensitivity to initial evidence.

These theorems concern finding **initially present** evidence. An inference service that materializes an initially absent judgment does not implement the same task. A source automorphism can transport all finder supports and their semantics. To credit a transported finder as already routine requires either that exact parameterized finder be a mastered capability or a separate justified routine-adapter premise. Mathematical existence of the automorphism alone does not supply that premise.

#### Execution after a checked ticket can have a different granularity

If the input type already includes a checked rule identity \((S,a)\), its soundness certificate, and all required premise references, then one generic operation can construct the licensed conclusion record from that ticket. Treating each rule-specific instance as a different skill is not forced by the existence of different heads. Their closed instances have different output behavior, but they can be instances of one explicitly parameterized operation.

That rival moves work to the ticket-production boundary: selecting a rule, certifying soundness, finding its references, and validating the typed ticket remain accounted for. It does not establish an unconditional merger of the complete recognition-and-inference services. A statement that the generic constructor is routine is still a qualification rule; a proof about its uniform implementation does not prove that every preceding ticket-production task is routine.

Thus packet finding, inference-contract factorization, and checked-ticket execution give three mathematically distinct division axes. The source and interface derive the alternatives and their exact compositions. The report must not silently identify one axis with the whole B1 skill boundary.

### I.12. Runnable finite verification

`verify_move_rivals.py` is a standalone standard-library program. Its successful run checks:

- all 4,115 sets of nonidentity definite Horn clauses on at most three judgments, yielding 71 distinct closure operators independently cross-checked against intersection-closed families;
- 289 sound guarded rules, 147 prime rules, 81 minimal prime bases, all 383 relabelings, and 660 distinct raw-operation pairs;
- all transition, equality-condition, unavoidable-generator, unique-basis, and missing-prime/intermediate assertions on those closures;
- all 243 labeled strict partial orders on at most four judgments, with 830 comparable pairs, 620 cover pairs, and 842 saturated factorizations;
- 222 explicit-store disagreements between nontrivial cover expansions and direct updates;
- 12 endpoint pairs with parallel saturated factorizations, and the exact criterion for faithfulness of the path-to-contract quotient;
- 16,658 packet-finder target/initial-reference profiles across all 278 support families on at most three judgments, checked against an independent complete-response-profile and obtainable-reference criterion;
- the finite selector obstruction in §I.8.

Among the checked closures, 64 have a unique minimal prime basis and seven have multiple bases. These numerical checks exercise the definitions and detect finite counterexamples. The preceding proofs, rather than finite checking, establish the universal results.

## Part II. Which work distinctions survive, and why?

### II.1. Requirements established before choosing a quotient

The required comparison is between **uses of mathematics with specified input and output obligations**, not between descriptions alone. The current questions independently require the account to distinguish given evidence from evidence still to be found, optional use from compulsory execution, and the work supplied by earlier mastery from the work still required. They also require comparison of complete graphs, including labels and dictionaries. These requirements precede the rival partitions below. [A1] [A2] [B1] [B2] [B3]

For the finite positive, proof-irrelevant evidence tasks studied here, this gives the following minimum tests.

| Test | Independently specified question | Why a final-conclusion test is insufficient |
|---|---|---|
| Addressed application | Does this particular inference apply on the supplied evidence boundary? | A different route to its conclusion need not enable this inference. |
| Evidence discovery | Can the required existing references be returned from the information initially supplied? | Derivability, materialization, and possession of a reference are different relations. |
| Execution | Given the required references, what certified judgment and persistent update result? | Recognition success does not itself execute the inference. |
| Reusable result | Which returned references and publicly materialized judgments can a subsequent task use? | A hidden temporary and an exported judgment give different continuation abilities. |
| Prior coverage | Which of these tasks or phases have an implementation using the declared earlier routines? | A mathematically valid implementation can still use an unprovided routine. |

These are tests of specified abilities, not a requirement that each test receive a separate vertex. A parameterized skill can export several such abilities. The complete graph must then say what its one mastery status supplies.

There are two explicit scope choices. First, the evidence interface uses an opaque store: knowing its handle does not reveal its membership bits. Second, evidence references are capabilities, not freely forgeable names. A state records the materialized judgments \(K\) and the references actually supplied to the caller \(J\subseteq K\). References are canonical per judgment for these observations; allocation identity and alternative proof-term spellings are not observable. Both the opacity boundary and the routine interpretation are part of the work account being compared. The abstract Horn closure does not prescribe a physical storage layout.

### II.2. Rival preservation requirements and their adjudication

There are four mathematically different observation levels suggested by the work.

| Rival requirement | What it preserves | Decision |
|---|---|---|
| Eventual consequence only | Whether a judgment can eventually be derived | Insufficient for the required addressed application and evidence tests. Theorems I.2–I.3 give exact separators. It remains correct for the narrower entailment-only task. |
| Open boundary behavior | Initial applicability, returned references, conclusion, and persistent effects of every addressed task | Required by the tests in II.1. Distinct guards cannot be erased merely because their conclusions agree. |
| Boundary behavior plus routine coverage | The preceding observations for each declared earlier routine state, with remaining work distinguished | Required when answering what prerequisites make easy. It distinguishes mathematical implementability from supplied routine implementation. |
| Public derivation history | Selected steps, intermediate evidence acquisitions, or proof histories in addition to the boundary | Stronger. Required if those records are requested or exported. It does not follow merely from requesting the final certified judgment. |

The comparison is not decided by stipulating that all histories matter or that no history matters. A public intermediate reference has an independently usable continuation and must survive. A private temporary is not promised to that continuation. The direct-update/cover-expansion distinction in I.7 and the private-reference condition in I.11 identify exactly where these accounts differ.

If all intermediate events are public, compare the complete event-producing machines. If only the declared boundary is public, two internal procedures are equivalent when every permitted boundary continuation agrees. The sufficiency theorem in II.10 applies to either choice after its report alphabet is fixed. It does not turn one observation requirement into the other.

The two issued B1 equality proposals consequently agree on the raw guarded contracts under I.4's complete one-step derivations and definedness-sensitive contexts: both partitions are discrete. On whole cover protocols they need not agree. Invocation participation distinguishes two separately callable protocols, whereas endpoint-only substitution identifies parallel paths. Their partitions agree on that protocol family exactly when every comparable endpoint pair has a unique saturated path, or when the substitution observations are strengthened to expose the complete path. These are proved agreement conditions, not an appeal to sample derivations.

### II.3. Reasoning with an operation is a distinct addressed task

The distinction is between input obligations, not between the names of operations. Take a finite partially ordered set and a monotone unary operation \(f\) that is nonconstant and not the identity, with independent variables \(u,v\). The table and order relation decide

\[
u\le v\ \Longrightarrow\ f(u)\le f(v)
\]

by checking all ordered pairs. This reasoning task can start with a proof of \(u\le v\) while the values of \(u\) and \(v\) remain unspecified. Evaluation of \(f(u)\), in contrast, takes the value of \(u\) as input. Every diagonal assignment \((d,d)\) satisfies the supplied premise; nonconstancy supplies two such assignments with different \(f(u)\) values. The premise therefore does not determine the evaluation result. Nonconstancy and antisymmetry also imply that \(f(u)\le f(v)\) is not universally true: otherwise every two image values would be mutually below one another and hence equal. Thus this feasible singleton premise is essential, and \(f\ne\mathrm{id}\) makes the conclusion's term-function address different from the premise's. A graph that answers only value-evaluation queries has not thereby answered this proof-transformation query or its routine-coverage question.

This claim is effective on finite algebras. Fix a finite variable context, a public name for every value of each finite sort, and finite primitive predicate symbols with explicit tables, including equality or order. The value names permit evaluation outputs to be addressed as value equalities. Generate all term functions by repeatedly closing the projections and those constants under the operation tables. The process terminates because the set of functions on the finite assignment set is finite; induction on terms proves completeness. Address a judgment by a predicate and its argument term functions. Enumerate assignments to decide every finite support entailment and whether a support is feasible. Enumerating supports then produces every essential feasible one-conclusion contract. This extends the fourth response's equality-only instance to other supplied finite predicates.

An evaluation contract and a property-based inference can therefore be derived from the same algebra and compared at their actual boundaries. They are not automatically different skills: one explicitly parameterized service could export both. Nor does the ability to evaluate the operation automatically supply the reasoning service. Finite enumeration proves that the reasoning is computable; routine credit still needs the stated execution ability.

The Horn theorems requiring arbitrary stores, particularly their indistinguishable-store lower bounds, do not automatically transfer to an algebra's restricted feasible stores. For an algebra instance the witnesses must be feasible, or the finite synthesis procedure in Part III must be run with the feasible initial states. This restriction prevents an invalid inference from an infeasible evidence pattern.

### II.4. Same theory and same tasks for every transfer policy

Here is a general source class on which the disputed decisions have exact answers. Let \(X\) be a finite set of input judgments, let \(r\notin X\), and let \(\mathcal S\) be an antichain of nonempty subsets of \(X\). Set

\[
T_{\mathcal S}=\{S\Rightarrow r:S\in\mathcal S\}.
\]

Its entire essential nonidentity inference family is precisely the displayed family: only \(r\) can be newly derived, and an inclusion-minimal support for it is exactly a member of \(\mathcal S\). Thus the candidate inference family is computed from the theory. The division into recognition and execution abilities remains the explicit qualification rule compared below.

An initial store \(K\subseteq X\) is supplied only by its handle. Initially \(J=\varnothing\). For each derived support \(S\), the recognition service \(R_S\) is the all-or-nothing finder \(\operatorname{Find}_S\) of I.11. The executor \(E_S\) takes actual references for \(S\), produces a certified reference for \(r\), and publishes \(r\). The support and rule certificate are public metadata; that metadata does not reveal \(K\).

Three tasks are compared, on these same sources:

* **Specified candidate:** \(S\) is identified, but its evidence has not been found. Return its packet or report inapplicability. Applying \(E_S\) remains optional.
* **Find an opportunity before selecting a move:** only the goal \(r\) is identified. Return some \(S\in\mathcal S\) with its references, or report that none applies.
* **Return all opportunities:** return every applicable \(S\) with its references.

The first task does not pretend that the candidate is unselected. The latter two address the earlier boundary explicitly. In all three, the actual evidence must still be discovered. A supplied ticket for \(E_S\) is a fourth, strictly different initial condition.

Let

\[
\Gamma_T=\{\sigma\in\operatorname{Sym}(X):\sigma\mathcal S=\mathcal S\}.
\]

Extend each permutation by fixing \(r\). This is the complete group of these address permutations preserving the source. It is obtained by enumerating the finitely many permutations and checking the support family.

The comparisons share a declared controller language: finite sequencing, branching on returned reports, use of public parameters, and forwarding references already obtained. A chosen finite controller may be executed through this language. If coordinating those actions is itself a required new task, its controller must be represented as additional work; its existence is not a proof of automatic coordination. The results below concern the stipulated controller credit and the named services available to it.

For a subgroup \(H\le\Gamma_T\), additionally credit the certified store-view and reference adapters in \(H\), including their use at a supplied member address. The identity subgroup credits no nontrivial adapter. Full \(\Gamma_T\) credit supplies all these adapters. A store-view adapter redirects an address query; it does not first enumerate the unknown store. Handle equality is not an observation of hidden membership.

The mathematical conjugacy identity is

\[
R_{\sigma S}(K)=
\sigma\!\left(R_S(\sigma^{-1}K)\right).
\tag{II.a}
\]

Failure transports to failure; successful references and the corresponding execution certificate transport along \(\sigma\). Equation (II.a) proves correctness. Crediting the adapter's selection and execution as routine is the additional premise being compared.

### II.5. Exact classification and agreement theorems

**Theorem II.1 — Every policy in the declared reversible-adapter class.** If credited source automorphisms include identity and are closed under finite routine composition, they form a subgroup \(H\le\Gamma_T\). Conversely every subgroup meets these conditions.

**Proof.** A permutation has finite order. Its inverse is a nonnegative power of itself and is therefore credited. Closure under multiplication and inverses gives a subgroup. The converse is the definition of a subgroup. ∎

Thus enumerating all subgroups gives every alternative within this specified adapter mechanism. It does not purport to enumerate generic lookup routines, noninvertible transformations, theorem interpreters, or arbitrary macros. Those change the command language.

Let \(L\subseteq\mathcal S\) be the available named finders and write
\(HL=\{\sigma S:\sigma\in H,S\in L\}\).

**Theorem II.2 — Specified-candidate coverage.**

\[
\operatorname{Covered}_H(L,S)\iff S\in HL.
\tag{II.b}
\]

**Proof.** Membership gives the routine implementation (II.a). Conversely, suppose \(S\notin HL\). Compare the initial stores \(K=S\) and \(K=\varnothing\). Every finder made available by \(L\) and the credited adapters has some support \(U\in HL\), hence \(U\ne S\). Antichainness and nonemptiness imply that \(U\) is a subset of neither store. Every such finder fails on both. Every adaptive controller receives identical reports and obtains no differing evidence. But \(R_S\) must succeed on the first store and fail on the second. No such controller implements it. The argument covers every finite adaptive strategy, not just a fixed scan. ∎

**Theorem II.3 — Choosing one opportunity and reporting all require the same libraries on this class.** Each of the last two tasks in II.4 is covered exactly when \(L\) meets every \(H\)-orbit of \(\mathcal S\). Their minimal sufficient libraries are exactly the transversals of those orbits.

**Proof.** If an orbit is missed, select \(S\) in it and use the two stores in the preceding proof. At \(K=S\), antichainness makes \(S\) the only applicable support; at the empty store none applies. Even returning one correct support with its evidence must distinguish these stores. Thus every orbit must be met. Conversely, meeting every orbit implements every addressed \(R_S\) by (II.b). A finite scan returns all successes or its first success, and correctly reports none when every call fails. Deletion minimality is exactly one representative per orbit. ∎

This removes a task-selection issue in the fourth review: **the disputed transfer verdict does not depend on making “report every justification” the uniquely required task.** On this class, the before-selection task of finding one applicable justification with evidence has exactly the same coverage condition. Neither theorem automatically qualifies the scan itself as an additional skill.

**Theorem II.4 — Exact equivalence of transfer policies.** Two subgroups give the same answer to every specified-finder task at every library iff they induce the same orbit partition on \(\mathcal S\).

**Proof.** Equal partitions have equal saturations \(HL\), so (II.b) gives equal answers. If the partitions differ, some \(S,U\) are in one common orbit and in distinct orbits for the other policy. The library \(\{S\}\) and target \(U\) separate the answers. ∎

Different subgroups can therefore be equivalent for these tasks. If adapter identities themselves are requested outputs, the task class is stronger and this equivalence need not hold.

The universal conclusions across this whole range are exact:

\[
\begin{array}{ll}
S\in L &\Rightarrow \text{covered under every policy},\\
S\notin\Gamma_TL &\Rightarrow \text{not covered under any policy},\\
S\in\Gamma_TL\setminus L
 &\Rightarrow \text{identity and full-group policies disagree}.
\end{array}
\]

An empty support family has no specified-candidate tasks; the other two tasks return the constant answers “none” and the empty opportunity table. If the antichain consists of the empty support, its packet is already available; the recognition lower bound disappears. Producing its conclusion remains a separate execution task.

### II.6. What invariance does and does not prove

Under a source isomorphism \(\rho:T\to T'\), the entire input transforms:

\[
\operatorname{Covered}_{T,H}(L,S)
\iff
\operatorname{Covered}_{T',\rho H\rho^{-1}}
(\rho L,\rho S).
\tag{II.c}
\]

This is presentation invariance. Internal transfer would instead say, with \(T\) and \(L\) fixed, that every conjugate of a supplied routine is also supplied. In closure notation the difference is

\[
c_{T'}(\rho L)=\rho c_T(L)
\qquad\text{versus}\qquad
c_T(L)=c_T(\Gamma_TL).
\]

The first does not imply the second. The identity-subgroup account satisfies the first and fails the second whenever an orbit is nontrivial. The full-group account satisfies both. Distinct vertices may be permuted by an automorphism without being identified.

All subgroups are canonical **as a family of admissible choices**. An arbitrary chosen subgroup is policy data, so its input is \((T,H)\). If a source-only construction selects \(H_T\) itself and records its exact adapters, it must satisfy \(H_{\rho T}=\rho H_T\rho^{-1}\); in particular \(H_T\) must be normal under automorphisms of the same source. If only finder profiles are observed, invariance of the orbit partition is the weaker, sufficient condition. Identity and full-group policies satisfy either requirement.

Here is the delimited independence result. Both endpoint accounts are uniformly constructed from the same theories and satisfy soundness, evidence discipline, independent optional calls, monotonicity of available routines, typed composition through the stated controller, source invariance, and the complete decoding result in II.10. Yet Theorem II.2 gives opposite answers on the same source, library, and specified-candidate task when its support lies in a nontrivial orbit. Therefore these common requirements do not decide internal routine transfer.

This is not a claim that the informal charter has exactly these axioms, or that no stronger requirement could choose an account. It identifies the actual unsupported inference. The charter allows complex work to be composed from heuristics and distinguishes a complete algorithm from its potentially automatic parts; it supplies no additional axiom identifying whole-state covariance with internal transfer. [Charter]

### II.7. Alternative search units and actual partial coverage

The body-only finder language is one complete candidate rule, not the full range of source-derived evidence tasks. I.11 derives every packet finder and proves, with initially supplied references \(J\),

\[
\operatorname{Find}_F\text{ is covered from }\mathcal R
\iff
F\subseteq J\cup
\bigcup\{U\in\mathcal R:U\subseteq F\cup J\}.
\tag{II.d}
\]

With credited reversible adapters replace \(\mathcal R\) by \(H\mathcal R\), using views without publishing their private temporary references. This formula decides every target and every library in the packet-finder language, rather than selecting a few convenient examples. In the single-head comparison of II.4, these finder supports, \(F\), and \(J\) range over the input judgments \(X\).

It also supplies a precise partial-work comparison. At the favorable initial boundary \(K=F\cup J\), the target references obtainable without a new finder are exactly

\[
D_{\mathcal R,J}(F)=
F\cap\left(J\cup
\bigcup\{U\in\mathcal R:U\subseteq F\cup J\}\right).
\]

Successful calls obtain all those references. No unsuccessful call returns another reference, and every other successful call has one of the listed supports, so no further target reference can be obtained in this read-only language. Comparing these sets measures which particular evidence obligations are covered, without assigning scalar costs. Equality \(D_{\mathcal R,J}(F)=F\) is the exact full-preparation test.

Three divisions of the same evidence work now have exact verdicts:

* **Body finders:** only the supports actually demanded by the chosen inference family qualify.
* **All packet finders:** every nonempty addressed evidence packet qualifies.
* **Atomic search:** only singleton finders qualify, and larger packets are composed tasks.

With no initially supplied references and no nontrivial credited adapters, singleton search is the unique minimal packet-finder library implementing every packet task. The general supplied-reference and adapter cases are decided by (II.d). Nevertheless replacing a mastered packet finder by mastery of all its singleton searches strengthens the promised capability when the packet has more than one member. A black-box \(\operatorname{Find}_F\) fails on a store containing only a proper singleton \(\{x\}\subsetneq F\), while \(\operatorname{Find}_{\{x\}}\) succeeds. Thus a conjunction of atomic search abilities and one packet ability are not interchangeable routine states, even though the atomic protocol can implement the packet's external function.

This distinction matters to B1: **generating all tasks from a fully mastered library and preserving every possible partial capability state are different completeness requirements.** Part IV proves a canonical construction for the latter after the routine language is fixed.

### II.8. Parameterized dispatchers, checked tickets, and mergers

There is a further rival even when the theory has no nontrivial automorphism. For any finite typed family \(f_i:D_i\to E_i\), the theory-derived family determines a tagged procedure

\[
\widehat f_B:\coprod_{i\in B}D_i\longrightarrow
\coprod_{i\in B}E_i,\qquad
(i,x)\longmapsto(i,f_i(x)).
\]

Its input includes the member index. It does not choose which inference to try when the task has supplied only a goal.

All finite blocks, and all partitions into such blocks, are enumerable. For a selected partition, every block dispatcher and every member's guard/effect are therefore derived completely. A source isomorphism transports the blocks. A canonical partition must be preserved as a partition by automorphisms; its blocks may be permuted. This is not the stronger requirement that every block be an invariant subset.

Under the additional unit rule “a block dispatcher qualifies, and its mastery supplies each tagged member,” one Boolean block status means precisely that all these member calls are routine. With routine tagged dispatch and fixed-tag invocation,

\[
c(\{\widehat f_B\})=c(\{f_i:i\in B\}).
\tag{II.e}
\]

One direction invokes the dispatcher with a fixed tag; the other dispatches among the supplied member routines. This is equivalence to the **whole collection**. It does not imply \(c(\{f_i\})=c(\{f_j\})\), or that mastery of one member supplies the block.

The construction proves availability, not that arbitrary case analysis is one qualifying heuristic. If a qualification rule admits both every member and every dispatcher, its complete family must retain both unless a proved equality removes a candidate. Selecting only the blocks of one partition would be incomplete for that broader rule. This prevents finite uniformization from silently settling B1.

A generic checked-ticket executor is the same issue at a useful mathematical boundary. If a ticket already gives a checked rule, its soundness certificate, and all required references, one parameterized final constructor can execute it. The distinctions between supports then belong to ticket construction and checking. A graph with one finalizer can preserve them if those services and their routine profiles are retained. It cannot credit ticket construction merely because the finalizer exists.

For exact routine replacement in all prior libraries, Part III proves the criterion

\[
c(\{a\})=c(\{b\})
\iff
\forall M,\quad c(M\cup\{a\})=c(M\cup\{b\}).
\tag{II.f}
\]

This is an actual adjudication rule: a replacement with unequal singleton closures fails the routine-profile requirement; equal closures permit the substitution. It applies to fixed interfaces, so changing from raw functions to a parameterized family must be stated before applying it.

**All-encoding obstruction for Boolean merger states.** Fix a theory and allow every named finder library on its nonempty antichain family. Theorem II.2 with identity credit gives \(2^{|\mathcal S|}\) distinct routine-task profiles. If a proposed merger leaves only \(k<|\mathcal S|\) varying Boolean statuses, and all labels, edges, and dictionaries are fixed by the theory, the entire encoded state has at most \(2^k\) values. Two different required profiles collide. No permitted choice of static labels or edges can recover the missing answer.

This proves loss for every encoding in that stated format. It does not exclude richer formats with member-specific dynamic statuses. It also does not exclude an orbit account: under \(H\)-credit the attainable finder profiles are exactly unions of \(H\)-orbits, so one Boolean per orbit is sufficient and necessary for that profile family. Claiming that a block is one mastered ability is a changed capability commitment, not a compression of all the old independent statuses.

In this obstruction the original unmerged routine library is not additionally
supplied as a query argument. Supplying it would itself retain the missing
dynamic information and would be a different permitted encoding format.

### II.9. Concrete graph and prerequisite decisions

For the antichain class, take the explicit phase qualification rule: recognition \(R_S\) and execution with supplied references \(E_S\) qualify separately. An \(H\)-orbit family is one parameterized phase ability. For each support orbit \(O\), form vertices \(R_O,E_O\) and the edge

\[
R_O\longrightarrow E_O.
\tag{II.g}
\]

The edge means: **for the use task beginning with only the opaque store and no references, this earlier finder supplies the complete recognition/evidence preparation of the executor.** It does not mean that a finder is needed when the executor's ticket has already been supplied. The graph is a DAG because all edges go from the recognition sort to the execution sort.

Each vertex records its phase, complete member supports, head, and exact exports; the graph dictionary records \(X,r,\mathcal S,H\) and member-to-orbit incidence. The support records reconstruct the Horn closure. Mastering \(R_O\) supplies all its member finders with the credited transport. Mastering \(E_O\) supplies all its member executors from already supplied references. These are separate statuses: a finder need not construct \(r\), and an executor supplied no references need not inspect the store.

On the named vertex set, preparation of \(E_S\) requires the finder \(R_S\). Under \(H\)-credit, any \(R_U\) from the same orbit supplies it; the minimal sufficient finder sets are the corresponding singletons. After quotienting to the parameterized orbit abilities, that alternative is exactly the single edge (II.g). These are decisions about preparing the specified move, not about bypassing it to prove \(r\).

The atomic-search rival gives a different concrete graph on the same source: one finder vertex for each \(x\in X\), one addressed executor for each \(S\in\mathcal S\), and edges

\[
R_{\{x\}}\longrightarrow E_S\qquad(x\in S).
\]

For the same opaque-input use task, with identity adapter credit, the unique minimal atomic preparation set is \(\{R_{\{x\}}:x\in S\}\), by (II.d). This graph can recover the complete source and every composed packet task over the input judgments \(X\). To query an arbitrary later opaque store for an unowned reference to \(r\), its finder must additionally be supplied; no such ability is inferred here. The atomic graph does not represent the independently mastered black-box packet state unless its qualification rule or state format is extended. The two graphs agree about mathematical possibility and differ about units and partial routine states.

The comparison can also keep a general \(H\) fixed. Use one atomic finder vertex for each \(H\)-orbit \(B\) of input addresses and one executor for each support orbit \(O\). Put an edge \(R_B\to E_O\) exactly when \(B\cap S\ne\varnothing\) for \(S\in O\). This condition is independent of the representative \(S\), since \(H\) preserves each input-address orbit. The incoming atomic-orbit vertices are exactly the unique minimal preparation: each supplies every singleton in its orbit, and omitting an orbit intersecting \(S\) leaves a target reference unavailable, by (II.d). Thus the body and atomic divisions have explicit graphs under the same transport policy as well as the same theory and task.

These are complete graphs for their stated phase rules. They are not claims that this is the only legitimate phase factorization. A single checked-ticket finalizer, a whole recognition-and-execution service, or an explicitly credited coordinator changes the qualification rule. Equations (II.d)–(II.f) decide the preservation question once that change is specified.

More generally, for a fixed task \(q\), let

\[
\mathcal C_q=\min_{\subseteq}
\{L:\text{the declared routines in }L\text{ implement }q\}.
\]

Finite synthesis computes this complete antichain. The sufficient libraries are exactly those including some \(C\in\mathcal C_q\). A single compulsory-predecessor set \(P\) expresses this exactly iff \(\mathcal C_q=\{P\}\). Proof: an upward family generated by one set has precisely that one minimal member; conversely a unique minimal member generates the family. If \(\mathcal C_q=\varnothing\), the task is infeasible from the available earlier units; if \(\mathcal C_q=\{\varnothing\}\), it needs no additional earlier unit. These cases are not interchangeable.

The intersection of minimal covers gives indispensable units and can lose alternatives; their union gives units that can contribute to some minimal preparation. Neither set alone replaces the whole antichain. Labeling a DAG with the full antichain can preserve the alternatives, but then the edge relation must not be described as an exact conjunction of necessary prerequisites unless the unique-cover condition holds.

### II.10. Sufficient recovery, with a justified task boundary

The primary tasks are grounded in the finite judgment/evidence structure: asking for a particular permitted inference, finding its evidence, returning its result, and choosing a subsequent permitted inference. The phase interface preserves each of those obligations. The optional full opportunity table adds no new primitive distinction: its entries are the individual applicability-and-evidence answers. Theorem II.3 additionally proves agreement of the any-opportunity and all-opportunities coverage criteria on the comparison class.

For **finite positive, proof-irrelevant workflows using the stated evidence-read and certified-application interfaces**, these observations form a complete boundary: evidence reads return finite packets; each novel certified judgment is justified by a support and hence by some essential support; a finite workflow is formed by sequencing these actions and branching on their reports. The admitted class excludes requested proof-term identities, numerical execution costs, unbounded syntax-producing tasks, and independent selection abilities not supplied by its controller. It includes both evaluation and property-based inference when their finite addressed judgments have been generated as in II.3.

This is the needed coverage argument. The task class is characterized by its mathematical input, output, and evidence operations before a graph is chosen. It is not characterized as “whatever this particular graph can decode.” Its limits also remain explicit: the charter does not establish that this class exhausts all mathematics or all notions of mastery.

For a fixed source, task interface, and credit rule, form the finite interaction machine. Its state records \(K,J\), the selected finite phase/ticket data, and the routine statuses. Canonical references and finite tickets make this genuinely finite. An invocation gives a public report, a persistent successor state, and whether the requested work is supplied by the credited routines or remains outstanding. If internal traces are public, include their labels among the reports.

Two states preserve every finite adaptive boundary observation exactly when they are related by the greatest relation matching:

1. valid calls and immediate reports;
2. the required routine/outstanding annotations;
3. successor states under every corresponding call.

For deterministic finite interfaces, partition refinement computes this relation. Induction on client length proves that related states agree on every finite client. Conversely, when refinement separates two states, a distinguishing call followed by the previously obtained distinguishing continuation gives a finite separating client. This proves sufficiency and necessity for the entire declared task class, not just for one necessary test.

The graph in II.9 has a uniform decoder: reconstruct the support family and phase maps from the labels, reconstruct the credited transport from the dictionary, and interpret the calls in this machine. Part III computes exact routine implementations and minimal covers. An analyst may supply a hypothetical \(K,J\) to ask a coverage question; the runtime client still receives only the reports permitted by its opaque-store interface. The static graph does not disclose the actual unknown \(K\).

Every isomorphism in I.9 transports the state data, task addresses, calls, results, and winning strategies. The decoded work profiles therefore commute with the source correspondence. For weaker, directed theory maps the proof establishes only the translated contracts and refinement choices described in I.9, not automatic equality of all work profiles.

The graph's labels and dictionaries are part of its encoding and must be counted in any later optimality comparison. Recovery here is not a claim of minimal description length. A graph with fewer vertices and a complete source dictionary has not proved better compression merely by moving information into that dictionary.

### II.11. The exact project decision

The mathematics now supplies three ways to settle a proposed transfer or merger.

1. **A routine implementation already exists.** Give the actual routine commands and initial information. Part III decides whether they uniformly implement the adapter or replacement. A winning strategy is a concrete certificate; a losing region refutes every such finite strategy.
2. **The skill is explicitly parameterized.** Define its domain and exported family, including the use of the correspondence or dispatcher. Mastery then supplies that entire declared interface. The claim is a unit definition, not a consequence of mastering one closed instance.
3. **The adapter remains separate work.** Preserve its construction, selection, and execution unless existing routines cover them. The graph may use a separate earlier capability when it becomes available.

For an orbit-related pair \(S,U\), the changed decision is concrete: with only \(R_S\) supplied, preparing the specified \(E_U\) is impossible in the named finder/controller language, and possible with the credited conjugation adapter. The source, task, and evidence boundary are identical. Equations (II.b)–(II.c) prove both the disagreement and why presentation invariance does not choose a side.

The charter leaves the relevant choice at **which parameterized procedure qualifies as one heuristic, and which controller and correspondence work its mastery supplies**. It explicitly distinguishes a complete algorithm from the automatic parts of its use. Choosing maximal adapter credit, minimal named credit, or a particular factorization therefore needs an additional project requirement. It cannot be justified by repeating that the corresponding mathematical algorithm exists. [Charter] [Review]

This is a resolved limit with constructive alternatives. It does not leave the applicable supports, candidate bases, admissible transport choices, routine-implementation question, graph decoder, or changed prerequisite verdict unspecified. Those are derived above. What remains for the project lead is the stated requirement, not a hidden mathematical conjecture.

## Part III. A complete test for the disputed implementation claim

### III.1. Exact finite inputs

Let \(W\) be the finite set of permitted machine states. Include every persistent datum that the task observes: stored judgments, owned references, current view, public ticket data, and any other finite public control state. Each available command is a partial deterministic map

\[
a:W\rightharpoonup O_a\times W
\]

with finite reports. If an invalid call returns an observable failure, encode that failure as a report; do not silently treat it as an unobservable undefined call.

The initial uncertainty set is nonempty \(I\subseteq W\). The controller knows \(I\), the task and command descriptions, and the reports it receives, but not the actual \(i\in I\). An empty initial class has vacuous correctness and contributes no operational witness; it is handled separately. A target is a decidable finite relation

\[
Q\subseteq I\times W\times R
\]

for finite final reports \(R\). It specifies the permitted final state and report for each initial state. Use different target relations for exact service substitution and goal satisfaction allowing additional facts. A public-history requirement fits this finite synthesis theorem when a bounded history or finite monitor records the required condition in \(W\). Arbitrary unbounded history records are not automatically finite target relations. The finite interaction-machine theorem in II.10 can still compare all finite public event sequences without storing the whole history as one state.

For an evidence-return task, \(Q\) must require that each returned reference was supplied or obtained through a permitted command. Knowing a judgment's address does not forge its proof reference. For recognition, both successful and unsuccessful initial stores belong to \(I\). For execution from a valid ticket, the promise that the ticket has been supplied restricts \(I\) explicitly.

This formulation is general enough to compare alternative finite controllers and observation policies without identifying them.

### III.2. Beliefs preserve the original obligation

A belief is a nonempty set of pairs

\[
B\subseteq I\times W.
\]

The initial belief is \(B_0=\{(i,i):i\in I\}\). If command \(a\) returns report \(o\), update to

\[
B_{a,o}=
\{(i,w'):(i,w)\in B,\ a(w)=(o,w')\}.
\]

Retain only nonempty responses. A partial command is available at a belief only if it is defined at every possible current state. An observed failure can instead be modeled by a total command as above.

Tracking the initial coordinate is necessary. An irreversible command can make two current states identical while their required final answers still differ because their initial states differed. A set of current states alone would incorrectly forget the task.

Determinism leaves at most one current state for each initial state along a given report history. Hence there are at most
\((|W|+1)^{|I|}-1\) nonempty beliefs. Enumerate the reachable beliefs and their command/report transitions.

### III.3. Winning strategies and complete failure certificates

A belief is terminal if some single report \(r\in R\) satisfies \(Q(i,w,r)\) for every \((i,w)\in B\). Start with all terminal beliefs. Repeatedly add a belief if an available command has every possible report-successor already added. This finite iteration terminates.

**Theorem III.1.** The initial belief is added iff some adaptive program using the supplied command library terminates with a valid target answer on every possible initial state.

**Proof of sufficiency.** Record the command that first adds a belief and the iteration in which it is added. Every command response decreases that iteration. Following those commands reaches a terminal belief and its common valid final report.

**Proof of necessity.** A deterministic uniformly terminating strategy has a finite maximum run length on finite \(I\): each initial state determines a single terminating report sequence, and there are finitely many initial states. Unroll the strategy into its finite decision tree. Leaves are terminal beliefs. Induction upward shows that every tree node is added by the iteration, including the root. ∎

The complement is a checkable obstruction: no losing belief has a common valid final answer, and every available command has a possible losing successor. It excludes all finite adaptive implementations, not just programs below a guessed search depth.

For every fixed finite source/interface, one can therefore enumerate every earlier command library and every target service, decide coverage, extract every minimal sufficient library, and produce a witness strategy for each positive decision. The number of possibilities can be large; no polynomial-time claim is made.

This computation does not establish that its synthesized controller is a new automatic skill. It decides implementation from the credited commands under the declared controller semantics. If selecting or constructing that controller is part of the user's task, it remains a separate obligation unless the supplied interface already covers it.

The method family itself is also explicit. Start with a terminating plan
\(\operatorname{Stop}(r)\) for each permitted final report. If \(a\) is a
source-derived available command and a finite plan \(P_o\) has been specified
for each of its possible reports, form
\(\operatorname{Call}(a,(P_o)_{o\in O_a})\). These constructors generate every
finite adaptive decision tree. Enumerating trees by depth and checking them
on every initial state enumerates every admitted finite plan. The necessity
proof shows that these trees also cover the observable executions of every
uniformly terminating strategy on the finite initial class. The fixed-point
algorithm decides existence without waiting for this enumeration to establish
a negative answer.

### III.4. Exact routine closure and all-context substitution

Fix a finite catalog \(P\) of the source-derived services being compared and a controller language permitting subroutine substitution at the declared boundary. Define

\[
c(M)=\{p\in P:p\text{ has an exact implementation from }M\}.
\]

This is a closure operator:

Here an implementation is uniform over the service's entire declared input
domain and public parameters. A positive answer for just one initial store or
one narrower task instance is not substituted for this requirement.
When a public parameter can take several values, the initial information
distinguishes those values: solve its finite initial uncertainty classes and
combine the resulting strategies by branching on the supplied parameter.

* \(M\subseteq c(M)\), by directly invoking a supplied service.
* \(M\subseteq N\Rightarrow c(M)\subseteq c(N)\), because additional commands do not invalidate a program.
* \(c(c(M))=c(M)\), because substituting finite exact implementations for the calls of another such implementation preserves its contract.

Private reports may be discarded only when the boundary permits that. A public-history target does not inherit an idempotence argument that silently hides the substituted program's events.

**Theorem III.2.** For generators \(a,b\in P\), the following are equivalent:

\[
\begin{aligned}
c(\{a\})&=c(\{b\});\\
a\in c(\{b\})\quad&\text{and}\quad b\in c(\{a\});\\
\forall M\subseteq P,\quad c(M\cup\{a\})&=c(M\cup\{b\}).
\end{aligned}
\]

**Proof.** Equal singleton closures imply mutual implementation by extensivity. Mutual implementation and idempotence imply equality of the singleton closures. If these closures agree, closure absorption gives
\(c(M\cup\{a\})=c(M\cup c(\{a\}))=c(M\cup c(\{b\}))=c(M\cup\{b\})\).
The last condition implies the first at \(M=\varnothing\). ∎

This identifies the further mathematical result requested in A2. For a proposed merger under a fixed routine specification, the question is decidable mutual implementation at the required boundary. Theorem II.2 already disproves it for missing named antichain finders, and proves it with credited transport between orbit members. The remaining choice is which command language the project requires, not an unspecified search for an implementation.

## Part IV. A canonical minimum once exact routine profiles are required

### IV.1. Scope and the requirement being tested

Fix a finite catalog `P` of source-derived services and a credited structural
controller language. Let

\[
c:2^P\longrightarrow2^P
\]

send a library to exactly the catalog services it can implement routinely.
Assume extensivity, monotonicity, and idempotence. Exact finite synthesis can
derive this operator when the service interfaces and controller language meet
the finite hypotheses in Part III.

The present selection theorem is conditional on three requirements:

1. Preserve **every exact routine capability state** `c(M)` admitted by the
   chosen account, not just whether a final goal is solvable.
2. A mastered vertex supplies one fixed capability state. Combining mastered
   vertices takes the closure of the union of their capabilities.
3. Among such generator systems, minimize the number of generator
   capabilities.

These requirements do not follow merely from the existence of a complete
algorithm. They define a precise candidate interpretation and a precise
comparison criterion. The theorem does not establish optimality for arbitrary
graph decoders, arbitrary encodings of mastery states, or costs that count the
descriptions and edges differently.

It also does not select the controller language: named services, credited
theory adapters, and parameterized interpreters can induce different `c`.

The finite catalog \(P\) fixes the admitted generator abilities. The broader
workflow decoder in II.10 additionally retains their command semantics and
the task specifications; the closure table by itself is not a description of
unlisted workflows. With those semantics retained, equal catalog closures of
two libraries let each simulate every generator call of the other, so exact
subroutine substitution also preserves their composed workflow abilities.
An additional primitive ability outside \(P\) requires extending the catalog
and recomputing the construction.

### IV.2. The finite capability lattice

Let

\[
\mathcal L=\{C\subseteq P:c(C)=C\}.
\]

Order its members by inclusion. Its bottom is `B=c(empty)`; meets are
intersections, and finite joins satisfy

\[
 C\vee D=c(C\cup D).
\]

Every `C` is generated by singleton capabilities:

\[
C=\bigvee_{p\in C}c(\{p\}). \tag{1}
\]

Each term is included in `C` by monotonicity. Their union includes every
`p in C` by extensivity, so its closure is exactly `C`.

A nonbottom capability `j` is **join-irreducible** when

\[
j=C\vee D\quad\Longrightarrow\quad j=C\ \text{or}\ j=D.
\]

Let `J` be the set of all such capabilities.

### IV.3. Exact generators and their source-derived realizers

**Theorem IV.1.** Every `j in J` has a unique largest proper capability `j_*`.
Moreover,

\[
\{p\in P:c(\{p\})=j\}=j\setminus j_*\ne\varnothing. \tag{2}
\]

**Proof.** Take the join of all proper members of `L` below `j`. Since the
lattice is finite, join-irreducibility extends from two terms to any finite
nonempty list. That join cannot equal `j`; otherwise one proper term would
equal `j`. The join is therefore a proper capability that includes every other
proper capability below `j`. It is the unique largest such capability, `j_*`.
The bottom guarantees that the list of proper capabilities is nonempty.

Equation (1) and join-irreducibility imply that at least one singleton
capability equals `j`. More explicitly, let `p in j \ j_*`. Its singleton
closure lies below `j`. If it were proper, it would lie below `j_*`, contradicting
extensivity and `p notin j_*`. Thus `c({p})=j`. If `p in j_*`, monotonicity gives
`c({p}) subseteq j_*`, so it cannot equal `j`. No `p outside j` can generate `j`
because of extensivity. This proves (2). □

Consequently the abstract unit always has at least one service realizer from
the source-derived catalog. A natural construction need not select a
particular realizer: label the unit by `j` and retain the whole set (2).
Source symmetries can permute those realizers while preserving the unit.

This equality concerns the capability supplied by mastering a generator.
It does not assert that all realizers have the same literal input/output
operation. A shared skill must export their individual interfaces or the
verified routines implementing them.

### IV.4. Unique minimal generator theorem

**Theorem IV.2.**

1. Every exact capability state is the join of the irreducibles below it:
   \[
   C=\bigvee\{j\in J:j\subseteq C\}. \tag{3}
   \]
2. Any family `G subseteq L` that generates every capability state by joins
   must include every member of `J`.
3. Therefore `J` is the unique inclusion-minimal generating family, and the
   unique family of minimum cardinality. The minimum cardinality is `|J|`.

**Proof.** Prove (3) by induction over the finite inclusion order. The bottom
is the empty join. If a nonbottom `C` is irreducible, it appears among the terms.
Otherwise `C=C1 vee C2` for proper lower capabilities. By induction both are
joins of lower irreducibles, all of which lie below `C`. This proves (3).

Now suppose a generating family expresses `j in J` as a finite join of members
of `G`. Every term lies below `j`. Since `j` is nonbottom, the list is nonempty;
irreducibility forces some term to equal `j`. Hence `j in G`. Every generating
family includes `J`, while (3) shows that `J` itself generates everything.
Both minimality assertions follow. □

This is a genuine preference theorem once the requirements in §IV.1 have been
adopted. It does not use a selected generating basis or choose an arbitrary
representative of a symmetry class.

#### What it says about tagged bundles

If a dispatcher `d_B` exposes every member in `B`, structural branching and
fixed-tag invocation give

\[
c(\{d_B\})=c(B)=\bigvee_{p\in B}c(\{p\}).
\]

If this capability is a join of proper capabilities, adding it as another
generator is unnecessary for preserving all exact capability states. The
minimal-generator rule excludes that redundant vertex while retaining the
dispatcher as a composed callable task.

An opaque composite may have a different result. Its exported capability can
be strictly weaker than the collection of abilities used to implement it,
because its interface hides the individual subprocedures. Such a capability
can remain join-irreducible even though a stronger library implements its
task. Thus join-irreducibility is not “there exists no program factorization.”
The target equality here is equality of complete exported capability sets.

The packet-finder comparison gives an exact distinction between the two
completeness objectives. Let the catalog consist of every nonempty
\(\operatorname{Find}_F\) on \(n\) independent evidence addresses, with private
temporary references and no nontrivial adapters. The criterion in I.11 gives
\(c(\{\operatorname{Find}_F\})=\{\operatorname{Find}_F\}\): one nonempty packet
finder implements no different packet finder uniformly on all stores.
Each such singleton capability is therefore join-irreducible, and every
irreducible is one of them by Theorem IV.1. Preserving every exact capability
state requires **\(2^n-1\) generator capabilities** under the present rule.
Implementing all packet tasks once the generating library is fully mastered
requires only the **\(n\) singleton finders**, by I.11. Both counts are
canonical; they optimize different requirements. The difference is precisely
the independently usable black-box packet states that atomic-only units omit.

### IV.5. The largest proper internal part and its exact limit for B2

For `j in J`, (3) applied to `j_*` gives

\[
j_*=\bigvee\{k\in J:k\subsetneq j\}. \tag{4}
\]

Every lower irreducible lies below a maximal lower irreducible, because `J` is
finite. Therefore the same join can be taken over the cover predecessors of
`j` in the inclusion order on `J`.

This proves that mastering those predecessor capabilities supplies the largest
proper capability state *within the fixed exported ability j*. It is an exact
bookkeeping interpretation for this particular prerequisite proposal.

It does not derive the prerequisites of every application task. A proof
execution service can take premise references as input; a recognizer can help
the larger task that starts only with an opaque evidence store. The recognition
ability need not belong to the execution service's exported capability set.
Such useful prior work is not inferred by inclusion in `j` or by (4).

Likewise, a capability outside `j` may implement useful work for the target.
The theorem only maximizes proper capability states below `j`; it says nothing
about arbitrary stronger or incomparable routine libraries. General B2
preparation must still use the target's actual boundary and the full synthesis
or minimal-cover calculation.

### IV.6. The irreducible order does not recover joint ability

The map

\[
\eta(C)=\{j\in J:j\subseteq C\}
\]

is injective by (3), and every image is downward closed in the irreducible order.
Not every downward-closed subset need be an image. Therefore the order graph
does not in general recover the allowed exact capability states or their joins.

An exact finite obstruction uses the same three service addresses `a,b,c`.

- The identity closure has all eight subsets as capability states.
- The closure that turns any two addresses into all three has exactly the
  five states `empty`, `{a}`, `{b}`, `{c}`, `{a,b,c}`.

Both have exactly three irreducibles, the same singleton capability labels,
and no order edges between them. Yet having `a` and `b` supplies `c` only in
the second account. Their irreducible order graphs, even with those singleton
export labels, agree; the required joint-capability answer differs.

These are not merely arbitrary abstract closure tables. The checker derives
the first from read-only access to three independent hidden bits. It derives
the second from the three measurements `x`, `y`, and `x XOR y` of two hidden
bits. Any two of the latter measurements determine the third, while any single
one leaves a two-world ambiguity. Both use the same finite adaptive controller
semantics, with private intermediate reports and no change to the hidden data.

The source descriptions differ, as they must for a collision proof against a
graph format. A format retaining the full measurement functions can distinguish
them and recover the answer. The obstruction applies to forgetting the joint
composition data, not to every possible label format.

#### Sufficient retained data

For a set `U subseteq J`, define

\[
\widehat c(U)=\left\{j\in J:j\subseteq\bigvee U\right\}. \tag{5}
\]

Retaining this finite closure table, or all its essential implication rules,
recovers exactly the admissible capability states and every joint capability
answer. Its closed sets are precisely the images of `eta`: (3) proves both
directions. The order graph retains the unary inclusion part; (5) additionally
retains joint implications that have no corresponding path from one generator.

The table or implication descriptions must be charged as part of the graph
encoding. The minimum-generator theorem counts generator capabilities only;
it does not minimize their total description length.

### IV.7. Covariance

Suppose a source correspondence induces a bijection `rho:P->P'` with
`c'(rho[M])=rho[c(M)]`. It bijects the closed capability sets, preserves joins
and inclusion, and therefore preserves irreducibility, unique proper maxima,
cover predecessors, and the realizer sets in (2). It also transports (5).

No representative choice is needed for these claims. If a concrete program
must be selected from (2), the selection problem remains separate; the graph
can retain every admissible realizer instead.

### IV.8. Exhaustive checks

The complete `verify_routine_synthesis.py` verifies this theorem against every
closure operator on at most three service addresses: `1, 2, 7, 61` operators by
size, for 71 in total. It independently enumerates every possible family of
closed capability generators and compares its minimum with the irreducible
construction.

The successful run checks 1,026 candidate generator families, 280 exact state
reconstructions, 209 irreducibility characterizations, and 155 realizer/cover
claims. It also uses the belief synthesizer for all 48 library/target decisions
in the two measurement models, deriving their eight-state and five-state
capability lattices and the identical three-vertex order graph.

## Part V. Disposition of the revised questions

### V.1. Complete handoff

| Revised demand | Result and location |
|---|---|
| Derive rival moves from theories, with a justified range | I.2–I.3 derive sound guards, prime supports, minimal bases, and unavoidable generators; I.6 derives all cover protocols; I.11 derives the packet-search alternatives. The axes are demanded evidence, inference decomposition, generating-subfamily choice, and exported intermediate work. |
| Compare the same source rather than unrelated constructions | I.4–I.7 compare all these inference divisions at a fixed closure \(C\). II.4–II.9 compare recognition, execution, search divisions, and transport credit at the same \(T_{\mathcal S}\) and task boundaries. |
| Show independently usable steps beyond minimal premises | Covers on acyclic unary sources and the missing-prime intermediate theorem supply the inference factors. I.7 proves their exact export difference. I.11 and II.7 separately derive evidence-search factors. |
| State full generation or the exact incomplete scope | Every family has a finite exhaustive construction. Unavoidable primes are complete exactly on unique-basis sources. Body-only finders are complete for all packets exactly when their supports include every singleton under the stated named interface. |
| Identify given information, recognition, selection, and execution | I.1, II.1, and II.4 distinguish these boundaries. The opportunity task begins before a support is selected; the specified-candidate task identifies the candidate but supplies no evidence; the execution-only task supplies a ticket. |
| Characterize arbitrary choices and theory relationships | I.5, I.8–I.9 enumerate every basis, permitted consequence map, isomorphism, and path refinement. The invariant-basis obstruction proves when selection requires extra data. II.5–II.6 classify every reversible-adapter policy and its covariance requirements. |
| Compare plausible preservation requirements | II.2 compares consequence-only, open-boundary, routine-coverage, and public-history requirements. Exact applicability and evidence obligations reject consequence-only preservation for the current tasks; history requirements depend on what is actually requested or exported. |
| Prove equivalence where rivals agree | I.4 gives the exact agreement conditions for guarded families and the two issued equalities. I.6 gives the path/endpoint condition. II.3–II.5 establish any-versus-all opportunity agreement and orbit-policy equivalence. III.4 gives all-context routine replacement. |
| Include reasoning with an operation | II.3 derives both value and property judgments from finite algebras and supplies a nontrivial monotonicity inference with a different initial boundary from evaluation. Feasibility restrictions are retained. |
| Give an actual merger and prerequisite verdict | II.8 proves the Boolean-status obstruction and defines what a parameterized merged ability exports. II.9 constructs the body-finder and atomic-finder DAGs and computes their exact preparation under the same transfer policy. |
| Quantify over every permitted encoding in a loss claim | The status-capacity proof fixes the entire varying state and permits arbitrary static labels, edges, and dictionaries. IV.6 separately gives equal labeled order graphs with different joint-capability answers. Neither claims to exclude formats retaining the missing data. |
| Explain why correspondence credit should be routine | II.4 separates the correct conjugation implementation from the credit premise. II.6 proves that covariance cannot establish that premise. III gives a complete implementation test once the actual routine commands are specified. |
| Justify B3 task coverage and prove sufficiency | II.1 grounds the tasks in use obligations; II.10 states the complete finite evidence-work class and proves the finite-client criterion. III handles all finite adaptive implementations at the stated boundary. IV.6 states which additional joint data an order graph needs. |
| Prefer or exclude units under a justified criterion | I.4–I.10 exclude specific false equivalences and incomplete constructions. IV proves a unique minimum under explicit exact-state preservation, join-combination, and generator-count requirements. It does not substitute those requirements for an unstated general optimality objective. |
| Identify what remains a project requirement | II.11 and V.2 locate the exact choice of routine exports, controller, and unit qualification. Complete opposing constructions and changed decisions are given; no unspecified mathematical transfer lemma is deferred. |

### V.2. The choices the charter does not resolve

These choices have different graph consequences, even after all logical facts and finite algorithms have been derived.

| Requirement adopted | Consequence | What changes under its rival |
|---|---|---|
| Mastery includes certified \(H\)-transport of the declared member service | A routine on one support prepares every support in its \(H\)-orbit; one parameterized phase vertex per orbit suffices | With named credit only, a distinct antichain support still needs its own finder or an explicitly credited adapter |
| Every independently admitted black-box packet capability state must remain expressible | Under the join-generator rule, all \(2^n-1\) nonempty packet capabilities remain generators | Requiring only full-task coverage after all basic searches are mastered needs only the \(n\) singleton finders |
| A block dispatcher is one qualifying unit | Its mastery supplies the whole tagged member family | Mastery of one member does not imply the others; retaining all independent member states requires the corresponding state information |
| Intermediate acquisitions and derivations are publicly requested | Their differences must survive, and some private-boundary substitutions fail | At a private boundary those records may be discarded, provided returned references and persistent effects remain exact |
| The target is use from an opaque store | Finder work can be a preparation predecessor | If a checked ticket is initially supplied, that recognition work is already done |

The final row is an input distinction, not an unresolved policy once the task is specified. The first four concern the project's requested capability or observation scope. The current charter requires those definitions to be justified, distinguishes complete algorithms from their automatic parts, and leaves the definition of an individual skill and of optimal compression as research questions. It therefore supplies no additional premise choosing one row's account over its stated rival. The positive constructions and independence proofs identify exactly what a new requirement would have to say. [Charter] [B1] [B3]

The response carries forward both kinds of result: unconditional mathematical distinctions within the stated source/interface classes, and complete conditional graph families where the project requirement remains a choice. It does not turn acquisition of automaticity into another research obligation; that process remains outside the model.

### V.3. Executable verification

All three programs are complete, standalone Python implementations using only the standard library. Run each file directly; each prints structured results and terminates unsuccessfully if an assertion fails.

| Program | Verified finite scope |
|---|---|
| [verify_move_rivals.py](https://chatgpt.com/library?file_id=libfile_fde3_f-2e0d1e8285688191834f60cb1d9512d9_0229381dbd588191a49f76569cbe5ff1&account_id=personal) | All 4,115 sets of nonidentity definite Horn clauses on at most three judgments; 71 distinct closures; 81 minimal prime bases; 383 relabelings; all 243 labeled partial orders on at most four judgments; 16,658 packet-finding target/initial-reference profiles |
| [verify_routine_transfer.py](https://chatgpt.com/library?file_id=libfile_fde3_f-cb28d51009ac81918f25d92f9784c69a_0229381dbd588191a49f76569cbe5ff1&account_id=personal) | All 199 antichains on at most four inputs, including constant cases; 879 source/subgroup policies; 8,598 routine libraries; 34,438 individual task decisions; 8,598 checks each of any-opportunity coverage, all-opportunities coverage, and minimal-library transversals; 201,688 naturality equations |
| [verify_routine_synthesis.py](https://chatgpt.com/library?file_id=libfile_fde3_f-c2028737715481918cd3a1ee0355b654_0229381dbd588191a49f76569cbe5ff1&account_id=personal) | Complete finite belief synthesis with winning strategies and losing obstructions; 1,061 finder decisions; all 32 subsets of a five-adapter palette; 2,368 exact one-bit service decisions; all 71 closure operators on at most three service addresses; 1,026 generator-family comparisons; 280 capability-state reconstructions; 48 measurement-model decisions |

The programs check the definitions and independently reproduce the stated finite separations. The universal theorems are established by the proofs above, not by extrapolating from the finite counts. In particular, no check treats a correct adapter as routine unless that adapter belongs to the credited library.

### V.4. Sources in force

The following source links are pinned to the same commit as the attached revisions:

* [A1 — structure determining mathematical moves][A1].
* [A2 — distinctions required of skills and prerequisites][A2].
* [Research charter][Charter].
* [B1 — qualification and equality of skills][B1].
* [B2 — work covered by prerequisites][B2].
* [B3 — recovery from the complete graph][B3].
* [Review of the fourth A1–A2 response][Review].
* [B1 coverage analysis][Coverage].

[A1]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/open/A1-source-equivalence.md
[A2]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/open/A2-required-distinctions.md
[Charter]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/charter.md
[B1]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/open/B1-skills.md
[B2]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/open/B2-prerequisites.md
[B3]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/open/B3-graph-recovery.md
[Review]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/responses/A1-A2-theory-derived-work-review.md
[Coverage]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/9e941147950f2eb7131f69dc29e712f479464787/docs/research/responses/B1-skill-coverage.md
