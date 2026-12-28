# A1–A2: derived uses, native preparation, and residual mathematical work

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Status and source baseline

This response establishes a complete range of **finite structural use contracts**, with all finite starting-information boundaries, and an exact account of **which work a stated preparation supplies** in a finite method model. It corrects the earlier inference from implementability to routine coordination. It does **not** establish a complete characterization of heuristics whose applications can become effortless. Consequently it does not mark the two research questions completely resolved.

The unresolved claim is specified in §15. It remains a mathematical research obligation; it is not assigned to the project lead as a choice of purpose. In particular, two proposed accounts satisfying soundness and covariance have not thereby both satisfied the charter.

The two supplied revisions agree, after whitespace normalization, with A1 and A2 at commit `ed896e775f31cf5a2046de928e9a5d144a653eaf` of `AHartNtkn/Mastery-DAG-Theory`. All project references below are pinned to that commit:

| Reference | Document |
|---|---|
| S1 | [Research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/charter.md) |
| S2 | [A1 revision](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/open/A1-source-equivalence.md) |
| S3 | [A2 revision](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/open/A2-required-distinctions.md) |
| S4 | [Fifth-response review](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/responses/A1-A2-comparative-review.md) |
| S5 | [B1: skills](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/open/B1-skills.md) |
| S6 | [B2: prerequisites](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/open/B2-prerequisites.md) |
| S7 | [B3: recovery](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/ed896e775f31cf5a2046de928e9a5d144a653eaf/docs/research/open/B3-graph-recovery.md) |

S4 accepts the earlier finite Horn inference/basis theorems and conditional implementation results. The new work addresses the two missing premises it identifies: justification of the use range, and justification of the work credited to prior preparation.

## 1. Separate three mathematical claims

For the same theory and task, distinguish:

1. **Contract:** which outputs are correct, under which conditions.
2. **Method:** one procedure that recognizes those conditions and produces such outputs from the information actually supplied.
3. **Preparation:** which applications of which procedures, including their declared control, are already routine.

These claims have different witnesses. A relation witnesses the first; a program with a correctness proof witnesses the second; an independently described already-routine application is a premise for the third. No implication from a correct program to its effortless application is used below.

A graph may encode the source so completely that an analyst can reconstruct every correct answer. That proves source recovery. It does not establish that a person with its indicated mastery state already has a routine method for each recovered answer. The decoder's calculations and the mathematical work being represented have different roles.

# Part I. Derive the range before choosing skills

## 2. Sources and finite data

The basic source is a finite many-sorted structure $M$ in a finite signature, with explicit operation and relation tables. Permitted presentation changes are sort-preserving isomorphisms. Element addresses are transported; they are not treated as distinguished constants unless the source declares them.

This scope includes finite definite Horn theories. For a judgment set $A$ and theory $T$, enumerate all subsets satisfying its clauses and construct

\[
M_T=(A,\operatorname{Mod}(T),\operatorname{Holds}),
\qquad \operatorname{Holds}(m,a)\iff a\in m.
\]

For $S\subseteq A$, the consequence $S\vdash_T a$ holds exactly when every model incident with every member of $S$ is incident with $a$. Thus the model-incidence structure recovers the consequence relation. Conversely, a set is a model exactly when it is closed under that relation. A bijection preserving Horn consequence therefore induces an isomorphism of these structures.

For a finite algebra, retain its operation tables and any predicate tables. Values may be returned as typed data even when the original algebraic signature has no constant naming each value. For a finite first-order signature, a finite supplied axiom list, and supplied finite cardinality bounds, enumerate all candidate tables and retain those satisfying the axioms. An explicit effective model-satisfaction procedure can replace the finite axiom-list premise. Bounds alone do not decide satisfaction of an arbitrary infinite theory.

Generate data types by

\[
D ::= 1\mid A_s\mid D\times D\mid D+D\mid\mathcal P(D).
\tag{1}
\]

Products express jointly supplied arguments; sums express alternative reports; powersets express premise sets, possible cases, and candidate sets. Function tables are functional subsets of products. Every specified type is finite. The full grammar is countable, so this is not a claim that one finite list covers arbitrarily iterated powersets or unbounded proof syntax.

An isomorphism acts recursively on every type in (1). Constructors and their incidence relations belong to the mathematical description. Their execution is **not** credited as routine merely because they are available in the description language.

## 3. A complete finite use range

A contract with public parameter type $P$, input type $D$, and output type $E$ is a relation

\[
R\subseteq P\times D\times E.
\tag{2}
\]

Write $R(p,x)=\{y:(p,x,y)\in R\}$. A proper domain permits partial applicability; multiple outputs permit choices; an output can be an intermediate certificate, a reduced task, or a set of candidates. None has to finish an ultimate problem.

Retain every contract invariant under source isomorphisms when public parameters are transported: \(R(gp,gx,gy)\) iff \(R(p,x,y)\). A fixed supplied-parameter slice is then invariant under \(G_p\leq\operatorname{Aut}(M)\), the subgroup fixing \(p\). Independently choosing a stabilizer-invariant slice for every \(p\) is not enough to obtain a coherent common family. Either apply the theorem to the whole triple \((p,x,y)\), or choose one slice per parameter orbit and transport it consistently.

### Theorem 1. Fixed-source completeness and effective definability

For a fixed finite $M$, every invariant relation on specified derived finite types is first-order definable in the finite structure expanded by those types and their canonical incidence tables. With parameters $p$, use invariance under $G_p$. Every such relation and a defining formula can be constructed effectively.

**Proof.** First consider tuples of the original sorts. For each sort introduce variables $z_{s,1},\ldots,z_{s,n_s}$. Assert their pairwise distinctness, exhaustion of the sort, and the complete positive and negative relation tables of $M$. Functions may be replaced by their graph relations. For a fixed tuple $a$, also assert that free variables $x$ equal the enumeration positions corresponding to $a$. Existentially quantify all $z$'s.

The resulting formula holds at $b$ exactly when the enumeration assignment defines an automorphism carrying $a$ to $b$. Adding equations that fix $p$ gives its stabilizer orbit. Every invariant relation is a union of finitely many such orbits, hence is defined by their finite disjunction. Conversely, induction on formulas proves preservation by automorphisms.

For derived types, the product projections, sum injections, and membership relations uniquely determine how a base automorphism acts. Apply the same complete-diagram construction to this finite expansion. Enumerate all sort-preserving permutations, test the tables, compute orbits, and enumerate all unions of orbits. This gives exactly the required relations. ∎

Writing a formula uses a temporary enumeration. All enumerations can be generated; retain the selected enumeration with its formula witness, or retain all witnesses. Their denotations agree. The proof does not make one spelling or one evaluation order source-canonical.

**Why this is not eligibility by list membership.** Let a rival definition propose any heuristic whose correctness depends on finite typed source data and declared parameters and respects source isomorphisms. Its admissible input/output triples necessarily satisfy (2) and the invariance condition. Theorem 1 therefore includes its contract, regardless of the rival's skill qualification or equality rule. This quantifies over rival definitions; it does not define a skill to be a member of the list. Programs and routine status remain separate questions.

The range is intentionally broad. Even an empty nonlogical signature, together with (1), permits arbitrary finite data problems. The construction supplies an upper range for comparison, not a relevance weighting, one vertex per relation, or an assertion that every relation admits an effortless method. It prevents exclusions caused solely by starting with a positive-inference list.

### Theorem 1a. Generate the range from source relations and mathematical operations

The range also has a generating construction, so B1 need not begin with an unexplained list of relation tables.

Let \(\mathcal F\) be a finite family of finite structures in one finite relational signature, with functions encoded by graphs. A single source is allowed. For each sort \(s\), let \(N_s\) bound its size, and let \(k_s\) be the largest requested number of free variables, including supplied parameters. Reserve

\[
b_s=N_s+k_s+1
\tag{2a}
\]

variable slots of that sort. For each permitted typed context \(\Gamma\), form the finite set

\[
\Omega_\Gamma=\coprod_{M\in\mathcal F}\{M\}\times M^\Gamma.
\]

The source index identifies interpretation cases; it is not an atomic predicate available to distinguish isomorphic sources. Start from truth sets of source relation atoms, operation-graph atoms, equality, truth, and falsity. Close under complement and intersection within a context, typed variable substitution by inverse image, and existential projection deleting a quantified variable.

The least closed families are exactly the truth sets of the corresponding typed first-order expressions. In the requested contexts they give **every isomorphism-invariant relation family on \(\mathcal F\)**.

**Proof.** Induction on generated expressions turns the four constructions into atoms, Boolean connectives, capture-avoiding substitution, and existential quantification. Conversely structural induction on well-scoped formulas places each interpretation in the generated family. Contexts record exactly which arguments are supplied.

For completeness, an invariant family is a union of pointed isomorphism classes \((M,a)\). The complete diagram in Theorem 1 uses at most \(N_s\) enumeration variables, \(k_s\) free variables, and one exhaustion variable per sort. It fits (2a). A finite disjunction of those diagrams defines every required union throughout \(\mathcal F\). ∎

For derived types and collection relationships, use the size bounds of the **expanded** structures. There are finitely many contexts and relations, so saturation terminates. Store an expression for each relation obtained. This is one expression evaluated across the cases, not a separately selected program for every case. To preserve alternative methods, retain their derivations or the finite grammar of operation transitions, rather than identifying methods with their first semantic witness.

The operations generate the relevant roles directly. From \(R(x,y)\), existential projection gives applicability \(\exists y\,R(x,y)\); supplying \(y\) instead gives verification; a powerset output with \(\forall y\,[y\in S\leftrightarrow R(x,y)]\) gives candidate production. Negation gives counterexample conditions. Relational composition \(\exists y\,[R(x,y)\land Q(y,z)]\) records a usable intermediate \(y\) before it is projected away. Quantifying over compatible assignments gives reasoning from assumptions. These are changes in what is supplied, requested, or quantified in the theory's own semantics. Their mathematical execution and control remain work.

### Theorem 1b. Decide omission by generated coverage

For a rival calculus \(\mathcal D\), retain its actual atoms, operations, and replacement macros and calculate its generated families \(\mathcal A^\mathcal D_\Gamma\) on the same sources, parameters, and input contexts. It has the same semantic use coverage as the full calculus exactly when

\[
\mathcal A^\mathcal D_\Gamma=\mathcal A_\Gamma
\tag{2b}
\]

in every requested context.

**Proof.** Induction puts every rival expression in its generated family; each added relation has a generating expression. Equality therefore gives expression-level coverage in both directions. If \(\mathcal A^\mathcal D_\Gamma\subsetneq\mathcal A_\Gamma\), a full-calculus expression witnesses a missing query, while the induction excludes every rival expression, including alternate implementations. Covariant reducts over the same expanded source satisfy the required inclusion. A rival given extra data instead requires a comparison of the changed boundary. ∎

Deleting an operation name is therefore not a loss proof. Another source relation or macro may implement it. Conversely, adding a derived table can repair semantic coverage only with its actual construction or supplied status retained in the work account.

On the single comparison family of all 18 binary-relation structures of sizes one and two, the verifier constructs the query algebras jointly and independently checks their pointed-isomorphism classes. Removing existential projection loses coverage on four individual sources and preserves it on fourteen; removing equality loses coverage on two and preserves it on sixteen. The strict witnesses are an applicability query \(\exists y\,R(x,y)\) and an identity query \(x=y\). When the supplied relation itself is equality, deleting the equality symbol loses no query. These are one finite comparison, illustrating (2b), not a universal assertion that any named generator is indispensable.

### Source dependence is a separate, decidable filter

Across a finite family of sources with aligned data types, let $e$ forget the nonlogical theory tables while retaining independently supplied inputs. A contract family is independent of those tables exactly when it factors as

\[
R(M,p,x,y)=R_0(e(M,p,x),y).
\tag{3}
\]

Such $R_0$ exists iff equal erased inputs have identical admissible-output sets. Necessity follows by substitution; sufficiency assigns their common set to each erasure fiber. A finite failed test returns two sources and a changed admissibility answer.

This filter cannot be inferred from a single fixed source: its entire result table can be hard-coded. Nor does source independence justify erasing work. A source-dependent method can need a source-independent input conversion or controller. Those uses must remain explicit unless preparation supplies them.

A supplied relation or program is task data, not an established theorem. Its validation, acquisition, or use as a hypothesis must be declared. Moving a source-specific answer table into a parameter does not derive that parameter for free.

## 4. Derive all starting-information boundaries

For a finite actual-case type $X$, a noninteractive observation is a typed map

\[
o:X\to B.
\]

The method receives $b=o(x)$, not hidden $x$. Enumerate all such finite maps, retaining their payload types, evidence exports, and any decoding operations. Their fibers describe information, but equal fibers alone do not establish equal application work.

The family of all partitions is invariant under source renaming. A particular map or partition can be public parameter data. This treats hidden and supplied evidence as alternative derived boundaries of the same source; it does not appoint either as the sole intended use.

### Theorem 2. What the supplied information permits

For freely returnable output values, define on each nonempty observation fiber

\[
\operatorname{Safe}_R(b)=\bigcap_{x:o(x)=b}R(x).
\tag{4}
\]

A deterministic correct output depending only on $b$, on a specified application domain \(U\subseteq o(X)\), exists iff \(\operatorname{Safe}_R(b)\ne\varnothing\) for every \(b\in U\). The method need not be applicable on every observation.

**Proof.** A function of $b$ returns the same value for every case in that fiber. Correctness requires membership in every $R(x)$. Conversely, select an element of each finite nonempty intersection. ∎

This proves information feasibility, not effortless selection. For evidence references, replace (4) by

\[
\operatorname{Safe}_R(b)\cap A(b),
\tag{5}
\]

where $A(b)$ consists of outputs constructible from actually supplied references using permitted non-forging constructors. A semantic address is not an owned reference. If acquisition requires a query, that query and its control remain part of the method.

Let $D_R=\{x:R(x)\ne\varnothing\}$. The use is definitely applicable when $o^{-1}(b)\subseteq D_R$, definitely inapplicable when their intersection is empty, and otherwise not classified by the supplied information. **Definite applicability can coexist with an empty safe set:** every compatible case can have a solution while requiring different, incompatible witnesses. The evaluator must not confuse this with actual unsatisfiability.

If a service must succeed on every semantically applicable case and report failure exactly otherwise, \(D_R\) must additionally be a union of observation fibers. A mixed fiber would demand different applicability reports for the same input \(b\). Conversely, a union of fibers permits exact applicability recognition; the safe-output condition is then the additional requirement for returning a witness on each applicable fiber. A partial heuristic with a smaller declared domain remains useful even when this total service is impossible.

### Exact losses caused by identifying boundaries

If partition $P$ does not refine partition $Q$, two cases in one $P$-block belong to different $Q$-blocks. Returning the $Q$-block is a finite parameterized contract. It is determined from $Q$ and not from $P$. Thus the missing distinction has an explicit use witness.

Equal information can still require an adapter. Given a nonidentity bijection \(\sigma:X\to X\), observations $x$ and \(\sigma(x)\) both distinguish every case. For the task of returning $x$, literal return works at the first boundary and fails at a nonfixed point at the second. The latter needs \(\sigma^{-1}\). The inverse's existence proves recoverability; its selection and application still require work or preparation.

Interactive boundaries use finite query/response/state tables. Those tables are themselves relations on (1). Their existence is derived; a task still specifies which access it supplies. No source table lookup is silently granted to a runtime method whose interface withholds it.

## 5. Choices and a common method

### Theorem 3. All equivariant deterministic choices

Let a finite group $G$ act on the source, observations, and outputs, with equivariant $o,R$. Let $G_b=\{g:gb=b\}$. A correct equivariant selector exists iff, for every observation orbit representative $b$,

\[
\operatorname{Safe}_R(b)\cap\operatorname{Fix}(G_b)\ne\varnothing.
\tag{6}
\]

For reference-sensitive immediate outputs, intersect also with the equivariant $A(b)$.

**Proof.** If $f$ is equivariant, $g\in G_b$ gives $gf(b)=f(gb)=f(b)$; correctness gives safety. Conversely choose $y_b$ from each set in (6) and define $f(gb)=gy_b$. If $gb=hb$, then $h^{-1}g\in G_b$, so $gy_b=hy_b$. The definition is well defined, equivariant, and correct. Every selector is obtained this way. ∎

For an equivariant partial selector, apply the theorem on an invariant observation domain \(U\). Its maximal immediate-application domain is

\[
U_{\max}=\{b:\operatorname{Safe}_R(b)\cap A(b)\cap\operatorname{Fix}(G_b)\ne\varnothing\},
\]

with \(A(b)=E\) for freely returnable values. This set is invariant, and choosing once per orbit constructs a selector on it. Failure of a selector on all observations does not exclude partial uses on this domain.

This derives all admissible choices on the original source. The set-valued answer $b\mapsto\operatorname{Safe}_R(b)$ remains equivariant even if no single-output selector exists. An additional order, representative, or selected adapter reduces the stabilizer; it is retained as additional input rather than attributed to the original theory.

### One evaluator across source sizes and formula families

The complete programs accompanying this response implement a typed many-sorted term and first-order formula evaluator and an all-solutions method. Its defining clauses are

\[
\begin{aligned}
\operatorname{term}(\eta,x)&=\eta(x),\\
\operatorname{term}(\eta,f(t_1,\ldots,t_k))
 &=f^M(\operatorname{term}(\eta,t_1),\ldots,\operatorname{term}(\eta,t_k)),\\
\operatorname{eval}(\eta,t=u)&=[\operatorname{term}(\eta,t)=\operatorname{term}(\eta,u)],\\
\operatorname{eval}(\eta,P(\vec t))&=P^M(\operatorname{term}(\eta,\vec t)),\\
\operatorname{eval}(\eta,\neg\phi)&=\neg\operatorname{eval}(\eta,\phi),\\
\operatorname{eval}(\eta,\phi\land\psi)&=\operatorname{eval}(\eta,\phi)\land\operatorname{eval}(\eta,\psi),\\
\operatorname{eval}(\eta,\exists x:s\,\phi)&=\bigvee_{a\in M_s}\operatorname{eval}(\eta[x\mapsto a],\phi).
\end{aligned}
\tag{7}
\]

Other connectives are defined from these. The solution method returns every output assignment satisfying the formula. Induction on term and formula syntax proves correctness: atomic cases use the supplied tables; recursive Boolean cases use smaller formulas; a quantifier makes finitely many calls on a smaller formula. The same induction proves termination. This is one method with one proof, uniform in model size, formula, variable context, and supplied parameters.

At a hidden-input boundary it evaluates

\[
\forall x\,[o(x)=b\Rightarrow R(x,y)]
\tag{8}
\]

using supplied $b$; it does not receive the actual hidden $x$. Executing the evaluator requires the formula and the necessary table descriptions to be supplied or obtained through the declared interface. It cannot consult a withheld source or oracle table merely because the analyst used that table to verify the contract. For live references it computes admissible descriptions, subject to (5), rather than manufacturing references. Domain traversal is retained as control, and a particular traversal order is retained when observed. Full solution-set construction and choosing one solution are distinct methods.

Theorem 1 plus (7) gives every finite invariant contract a uniform verification and solution-set method from the stated formula-and-table interface. At a more restrictive boundary, the necessary access or an alternative method must be established separately. The construction does not make the exhaustive evaluator one skill. Its constructor recognition, table calls, Boolean combination, iteration, and output selection remain identifiable work.

## 6. Evaluation, reasoning, and independently useful intermediate work

The following are derived relations on the same data types, before B1 chooses units:

| Kind of use | Initially supplied | Result and correctness condition | Work that a final-value list alone omits |
|---|---|---|---|
| Evaluation | Operation and actual argument values | Value from its graph | Term decomposition, argument evaluation, table application |
| Recognition | Task, current information, proposed move | Whether its applicability condition is established | Checking the condition and distinguishing unknown from false |
| Selection assistance | Goal and admissibility constraints | All or a certified subset of admissible moves | Candidate generation and filtering; no forced single choice |
| Reasoning with properties | Hypotheses and an operation/property description | Consequence valid in every compatible assignment/model | Instantiation, proof/certificate construction; actual argument values need not be supplied |
| Intermediate certification | Hypotheses and a proposed judgment | Judgment plus reusable certificate | Materializing and exporting the certificate |
| Task transformation | Current contract and transformation data | New contract $R'$, adapter $h$, and proof $R'(x,y')\Rightarrow R(x,h(x,y'))$ | Construction, validation, and later application of the adapter |
| Relationship use | Theory indices and supplied or sought map | Map evaluation, transfer, coherence test, or admissible-map set | Discovering, choosing, and executing the map |

Every stated condition is a finite relation test. Theorem 1 covers its contract; (7) supplies a common verification method; other methods remain eligible for comparison. A heuristic that returns a candidate set has completed its own declared use even if a later choice is still open. Optional invocation is outside its application boundary.

Logical information and obtained evidence must remain distinct. Producing a certificate for a consequence already valid in all compatible models need not shrink the possible-model set. It changes which certificate is actually available for a later use. Likewise, two queries can be individually inconclusive and jointly decisive. Immediate improvement of the final-answer set is therefore not a necessary condition for an independently useful intermediate step.

## 7. Preserve methods in addition to contracts

Equal input/output relations do not determine equal control or public intermediate results. Recovering every contract is insufficient for a claim about which uniform methods B1 can examine.

Generate typed finite-state program descriptions using variables and parameters, source table applications, derived data constructors, tests, branches, finite iteration with retained traversal choice, explicit calls, certificate construction/checking, and explicit return or decline. A derived table is either initially supplied or constructed by the program. Argument binding, data conversion, and next-action selection are represented as operations.

For a fixed finite register/type inventory, finite control, and a bounded call stack or acyclic expanded calls, include the actual finite environment state in each verifier configuration. This preserves correlations among successive observations and makes the whole configuration set finite. Enumerate descriptions; for each, explore the finite reachable configurations from every admitted input, detect nontermination, and check returned results against its contract. Under finite nondeterministic interfaces, explore every feasible report branch and reject reachable cycles when claiming termination for every permitted execution. Recursive unbounded schemas such as (7) use their separate structural correctness and termination proof.

This gives a complete enumeration of verified methods **within this finite-state language and access interface**. The verifier may inspect the underlying case to test correctness; the simulated method only receives its declared observations. No hidden input is added to its interface.

A uniform family is stored as one program with a parameter type and its control definition. Separately storing successful case programs does not recover such a common method. In a finite domain those programs can be assembled into a dispatcher, but its selection, binding, and execution are additional work. The evaluator in (7) is a proved positive uniform result; correctness of a separate table for each case is not its substitute.

For finite primitive interfaces and a bound on expanded protocol size, or a supplied finite acyclic method library, there is also an exact method-coverage test. Expand certified macros at the same public boundaries and search for **one** protocol agreeing with the selected method on every admitted case and report history. The quantifier is \(\exists p\,\forall x\), not \(\forall x\,\exists p_x\). Finite enumeration and finite protocol equivalence decide this bounded question. If two histories have the same entire retained state but require different next requests or argument bindings, no deterministic controller on that state implements the selected method. A richer state or another proved uniform protocol may repair the loss; mere endpoint equality does not.

An intermediate use receives native routine credit from an end-to-end method only if a public interface exports the intermediate result at the required invocation boundary. An analyst may extract a new prefix program from its text, but that does not make the prefix an independently callable routine. Its eligibility and preparation still require an argument.

## 8. Collections, correspondences, and limits

For finitely many finite structures, form the many-sorted structure of their domains and indices. For compatible signatures enumerate every sorted map and test the declared preservation law. Homomorphisms commute with operation tables and preserve relation tables; embeddings and isomorphisms require their stronger laws. Retain the passing maps, evaluation tables, identities, and composition. When the law is closed under composition these form a finite category of available maps.

For differing signatures, enumerate finite derived domain types, definable domain subsets, definable equivalence relations, and interpreted symbol tables. Check totality, functionality modulo the equivalence relation, congruence, and the source axioms using (7). For any bounded choice of these types this is finite exhaustive enumeration; enumerating the type grammar gives all such finite typed alternatives, not one finite catalog.

For Horn sources an exact relation-preservation law is

\[
f[C_T(S)]\subseteq C_{T'}(f[S])\quad(S\subseteq A).
\tag{9}
\]

It is equivalent to $f^{-1}(N)\in\operatorname{Mod}(T)$ for every target model $N$. If (9) holds, closure of $N$ makes its preimage closed. Conversely, if $f(a)\notin C_{T'}(f[S])$, choose a target model including $f[S]$ but excluding $f(a)$; its preimage contradicts $a\in C_T(S)$. Composition preserves (9) by two applications of the inclusion.

Adding map evaluation and composition relations makes relationship-dependent contracts subject to Theorem 1. For supplied maps $f_e$, collection isomorphisms must satisfy

\[
\rho_j\circ f_e=f'_e\circ\rho_i.
\tag{10}
\]

Isomorphism of each theory separately is insufficient: distinct parallel maps have different evaluation answers somewhere. If no map is selected, retain all admissible maps; Theorem 3 decides when a natural single selection exists.

Isomorphisms preserve the whole stated use range. A homomorphism of the actual relational structures in which a formula is interpreted preserves its positive-existential fragment forward, by induction on atomic formulas, conjunction, disjunction, and existential witnesses. It need not preserve negation or universal properties. A base-theory homomorphism need not extend to every derived interface: under a noninjective map the image of a function graph need not remain functional. Each weaker correspondence therefore needs an explicitly transported fragment and its own simulation or refinement; it does not establish equality of every work profile.

### Effective scope

| Input/scope | What is obtained |
|---|---|
| One finite source, specified finite types | Exactly all invariant contracts, boundaries, domains, safe-output sets, and selectors |
| A finite bounded family of sources | Uniform defining formulas by finite pointed isomorphism diagrams |
| Fixed finite-state methods and access interface | Effective correctness, domain, termination, and finite interaction analysis |
| Every finite structure and finite first-order formula | The single verified evaluator and solution-set method (7) |
| Arbitrary unbounded invariant use families | No general effective-coverage claim |
| Arbitrary total uniform programs | No complete decidable eligibility or correctness test |

The last two limits have direct proofs. Over pure finite sets, a sentence of quantifier rank $q$ cannot distinguish cardinalities at least $q$. More precisely, partial assignments with the same equality pattern satisfy the same formulas of rank at most $r$ whenever both domains have at least $r$ unused elements. Atomic equality starts the induction; an existential witness either repeats a named element or uses one unused element, leaving $r-1$ available. Boolean cases preserve the assertion. Thus parity of cardinality is invariant but not definable by one first-order sentence over all finite sizes.

For effective uniformity, enumerate programs $P_0,P_1,\ldots$. Let $b(n)$ be the opposite bit to $P_n(n)$ when it halts with a bit, and zero otherwise. No total program computes $b$: its own index gives a contradiction. Membership of finite cardinality in \(\{n:b(n)=1\}\) is consequently invariant and noncomputable, although every individual finite input has a correct constant answer. Similarly, an effective enumeration consisting exactly of all total computable functions would permit the total diagonal function $g(n)=f_n(n)+1$, missing from that enumeration. These arguments do not apply to explicitly supplied finite tables, which the construction does evaluate uniformly.

For background on the finite-model definability distinction, see Leonid Libkin, [*Elements of Finite Model Theory*, Chapter 3](https://www.cs.toronto.edu/~libkin/fmt/fmt.pdf). The proofs needed here have been given explicitly.

# Part II. Determine what preparation supplies

## 9. Give preparation a meaning before constructing a graph

A native routine-use record specifies a uniform mathematical application: its argument types and domain, required initial data and references, reports and persistent effects, the recognition/selection/control performed by that application, and any further requests it exposes. Its meaning does not refer to a skill vertex.

Precisely, let \(e\) identify a complete native procedure interface and let \(\Theta_e\) be its admissible complete supplied argument frames. A descriptor \((e,D)\), \(D\subseteq\Theta_e\), promises that the current frame belongs to \(D\). That promise is not a request to decide membership in \(D\). A mode tag, callback binding, or prior case classification required for invocation is part of the frame. Equal final mathematical results do not make two procedure interfaces identical.

Preparation \(\Pi\) states which such applications are already routine. This is permitted prior-preparation input in S3. It does not model how the person acquired them. A record for a fixed case, a record for a uniform family, and a record for a dispatcher can have different promised applications. A method's private subprocedure need not be an independently exported routine.

Use a complete inventory for definite negative conclusions. With an incomplete list, absence means “not justified by this preparation,” not “no other routine ability exists.” The graph must preserve that distinction too if incomplete reports are admitted.

### Theorem 4. Native application and specialization

Suppose \(\Pi\) supplies a uniform native use \(U\), and a requested application is that same procedure at arguments already supplied in its native format and promised domain. The application receives the routine credit of \(U\). A restriction to a supplied parameter value or a promised subdomain receives the same credit **without introducing another recognition, conversion, or control operation**.

**Proof.** The existing routine-use record quantifies over every input in its promised domain. The supplied input satisfies that premise, and the requested report is the same native report. Specializing the universally stated application introduces no procedure. ∎

This is genuine transfer within one fixed preparation. It does not rely on carrying the entire preparation to an isomorphic source.

The restrictions matter. If the family index must be selected, an argument converted, a proof of the subdomain promise found, or a tagged report projected to a different output interface, that additional use needs its own credit. Supplying a pair is different from asking the method to construct the pair. Theorem 4 does not infer

\[
\text{every fixed case is separately routine}
\quad\Longrightarrow\quad
\text{the uniform dispatcher is routine}.
\tag{11}
\]

In this notation,

\[
(e,D)\preceq_N(e',D')
\iff e=e'\ \text{as complete native interfaces and }D\subseteq D'.
\tag{11a}
\]

Identity and composition of restrictions make this a preorder. Every admissible routine inventory must be downward closed under it. Mutual native specialization gives the same routine-status answer at the corresponding native boundaries. It does not equate other exports that two larger proposed skills might supply.

### Theorem 4a. Gluing guarantees for the same actual method

Fix one preparation \(\Pi\) and one complete native entry \(e\). If that same entry is already routine throughout each \(D_i\), then it is already routine under a supplied union promise \(\theta\in\bigcup_iD_i\), provided no index \(i\), mode change, or domain-classification input is additionally required.

**Proof.** Invoke \(e\) on the same supplied frame \(\theta\). It belongs to some \(D_i\), where this very invocation, with identical recognition, control, and reports, is already guaranteed routine. The invoked procedure does not select a separate case implementation or receive \(i\). Thus the same application guarantee holds on the union. ∎

This cannot combine separately prepared entries, different preparation states, or case-specific activation modes. The positive result requires an actual common method, which is why Part I retains method identity and uniform code.

For supplied positive guarantees \(L\), let

\[
C_L(e)=\bigcup\{D:(e,D)\in L\}.
\tag{11b}
\]

Specialization and same-entry gluing justify exactly the domains \(D\subseteq C_L(e)\). This is the least closure under those two rules; unions make it monotone and idempotent. On finite frames it is effective. For logical sharpness, a frame outside the union can be assigned false by an otherwise unrestricted readiness predicate without falsifying any guarantee in \(L\). That is failure of entailment from the supplied records, not proof that the countervaluation is a realizable human preparation.

This supplies derived constraints on preparations. It does not prove that every closed inventory is a possible mastery state. Nor does the individual possibility of mastering two methods prove that either one can be routine without the other. The family consisting only of the empty and the fully prepared profile satisfies both individual existential possibility claims and has no separating state; a family adding separating states satisfies the same individual claims. These are countermodels to the logical implication, not two accounts already proved to meet the charter. An actual realization theorem remains necessary.

## 10. The control distinction justified by automatic application

The charter distinguishes optional **use** from automatic **application** (S1). Once a heuristic is invoked with its declared inputs, a still-required endogenous mathematical instruction is work not supplied by that application's routine status. Such instructions include selecting the next mathematical operation, binding its arguments, constructing an adapter, and determining a continuation from an observed result.

The distinction is who determines the instruction. It is not the number of internal calls. A prepared scanner can coordinate arbitrarily many tests within its promised input domain. A user being asked only to press “continue” when the next mathematical instruction is already determined is not supplying that instruction.

A source-independent controller can be required within source-dependent work. Suppose a report \(i\in I\) permits exactly the completion calls in a nonempty \(V_i\), calls outside \(V_i\) are invalid, the result is not already supplied, and completion must use such a call. If \(\bigcap_iV_i=\varnothing\), no report-independent next-call rule is uniformly valid: its fixed call would have to belong to every \(V_i\). A correct method must select a valid call from the report, or use an enclosing native method that already supplies that selection. This proves an identified control requirement at the stated interface even if the case-selection map is independent of all nonlogical theory tables. It neither assigns the controller a compulsory vertex nor proves that its application is difficult.

Also exclude genuine external inputs declared by the task interface, preferences that the method is supposed to request, and optional choices after the heuristic has returned its promised intermediate result. Returning a candidate set can be a complete application even when the user later chooses from it.

For a fixed source-certified method \(m\), initial data \(d\), and preparation \(\Pi\), retain:

- every application discharged by an exact native prepared use;
- every remaining mathematical execution, recognition, selection, binding, and continuation request;
- the conditions under which each request is reached;
- public reports, evidence references, and persistent effects.

Call this the **residual-work protocol** for the selected realization and native reuse of prepared methods. Its construction is analysis, not a routine runtime procedure credited to the person. Computing several possible residual protocols does not make selecting among them routine. An optional cover that declines an available prepared method does not prove its work necessarily remains unprepared; unavoidable residual work is judged from maximal licensed coverage or the full required protocol observations.

Absence of a residual request certifies that no unprepared mathematical obligation remains **in the stated model**. This is a necessary account of autonomous application and a complete operational test for the model below. It is not, by itself, a universal characterization of human effortlessness.

## 11. Exact residual coverage in a finite method class

### 11.1 Methods, contexts, and supplied bindings

A method is a finite acyclic typed interaction graph. Each work node has a mathematical request, argument requirements, finite reports, and a report-indexed continuation. Recognition and continuation decisions are work nodes when their outputs determine mathematical instructions not otherwise supplied. A finite unfolding gives a tree of invocation addresses; different calls to the same stored method body have different addresses.

A prepared schema is a native method context with linear typed callback holes. Its own execution and control are routine. Its callback applications are routine only to the extent separately prepared. A supplied callable binding is required for every callback. A program description in a static dictionary does not satisfy that requirement by itself. Data produced by an earlier request become available only after that request's corresponding report.

The method and schema descriptions are source-certified: their request meanings, reports, effects, and guards have been checked against Part I's contracts. Matching a schema proves identity of a native application. It is not an invented runtime pattern recognizer. A supplied implementation and its callback wiring are held fixed; if their selection or construction is part of the target, the tree also records that work.

Let \(I_m\) be the finite work-node addresses. A valid schema instance at address \(p\) covers a set \(A\subseteq I_m\) of its non-hole positions. Type equality, operation identity, repeated-parameter equality, data availability, and actual callback bindings must all hold. Different instances in a cover have disjoint covered positions. Public boundaries are retained.

### Theorem 5. Exact native coverage

For the stated finite tree and interface, every licensed covered-position set and a certificate for it are computable by this recursion:

1. A return boundary gives \(\{\varnothing\}\).
2. Leaving the root work node exposed permits every union of covers of its immediate child subtrees.
3. For every valid prepared schema instance rooted there, take its covered set together with one recursively computed cover of each callback subtree.

**Proof.** Every constructed set is a union of disjoint valid schema instances: child subtrees are disjoint, and callback subtrees are disjoint from the context's non-hole positions. Conversely, a valid cover either leaves the root uncovered or has a unique instance covering it. In the first case every other instance lies in an immediate child subtree. In the second every other instance lies in a callback subtree of that instance. Induction gives precisely the recursive alternatives. ∎

The algorithm returns one certificate per covered-position set. That suffices for positional coverage questions; it does not identify distinct native implementations or exported interfaces merely because they cover equal sets. For questions observing those differences, retain the full schema-instance certificates and public boundaries as part of the residual protocols.

On a source-admissible trace \(\tau\), coverage \(A\) leaves the ordered, labeled, guarded work \(\tau\setminus A\). No numeric effort weight is assigned. A prepared enclosing application can cover its entire controller even when its private subprocedures are not independent exports. A prepared context can cover its control while leaving an unprepared callback request exposed.

### Monotonicity and a preparation comparison

Adding prepared native applications preserves every previously valid cover and can add new ones. For a fixed target, define

\[
\Pi\preceq_m\Pi'
\iff
\forall A\in\mathcal C_\Pi(m,d)\;
\exists A'\in\mathcal C_{\Pi'}(m,d):A\subseteq A'.
\tag{12}
\]

This is a preorder on how much of that fixed method's mathematical work is covered. Reflexivity uses $A'=A$. Transitivity composes the inclusions. It gives a Pareto comparison without asserting that two different requests take equal effort.

For a finite native-schema family, enumerate preparation subsets, apply the mandatory native-specialization closure, and compute (12). This enumerates minimal sets achieving a specified coverage requirement. Its conclusion is conditional on which closed preparation states have been justified as admissible. Moreover, existential availability of a cover is not routine selection of that cover. If a question asks for a runtime choice of realization, its selector and binding operations remain in the target.

More explicitly, fix candidate prior skills \(V\) with already justified native export meanings. For every valid tile \(t\), let \(O_t\subseteq V\) be the skills exporting its native schema. For required work positions \(A\), enumerate all tilings covering \(A\), choose an exporter from each \(O_t\), take the union of those choices, and retain the inclusion-minimal unions. Write the resulting antichain as \(\mathcal M_q(A)\). Then

\[
\operatorname{Supplies}_q(M,A)
\iff \bigvee_{B\in\mathcal M_q(A)} B\subseteq M.
\tag{12a}
\]

**Proof.** A generated union exports every tile in its certificate. Conversely, a cover licensed by \(M\) has an exporter in \(M\) for each of its tiles, so enumeration generates a subset of \(M\). Removing nonminimal supersets preserves precisely this upward-closed predicate. ∎

This calculates all alternative preparation sets when their abilities are jointly supplied; it does not prove every such combination attainable. The empty antichain means infeasible coverage; \(\{\varnothing\}\) means no additional prior export is required. A single conjunction of compulsory predecessors expresses this predicate exactly when there is one minimal set: the conjunction has a unique minimal satisfying set, and conversely that set gives the conjunction.

Do not derive \(\mathcal M_q(A)\) from the algorithm's single representative certificate at the full palette. Different certificates for the same covered set may use different prior skills. Either retain all minimal exporter sets during recursion or enumerate all prior subsets and minimize afterward.

For full operational autonomy require one uniform native cover of every reachable obligation, including missing selection or binding. Separate covers chosen by an analyst for different hidden cases do not supply a uniform selector. For partial preparation retain maximal coverage sets or the predicates (12a) for the required sub-obligations. They describe contribution even when no prior set yet covers the entire target.

Replacement of \(a\) by \(b\) must be tested with every admitted additional preparation \(M\), not only with no preparation:

\[
\operatorname{Max}\mathcal C_{M\cup\{a\}}(q,d)
=\operatorname{Max}\mathcal C_{M\cup\{b\}}(q,d).
\tag{12b}
\]

Require the richer residual-protocol equality too when native ports and control are observed. Equality at one isolated target does not imply equality in a prepared context that uses a different export.

If the target is already a prepared native application, its public protocol remains but its internal work is contracted to that application. Adding preparation can perform more such contractions. Structural induction on the acyclic invocation tree proves that each contraction preserves reports and effects. It applies to invocation instances, preserving other calls to the same stored method and every required public export.

## 12. A concrete B1/B2 decision on the review's full source family

This section addresses the general family in S4's coordination objection. Every rival receives the same source, target, starting information, and prior preparation.

Let \(X\) be finite, \(r\notin X\), and let \(\mathcal S\) be an antichain of at least two nonempty subsets of \(X\). Set

\[
T_{\mathcal S}=\{S\Rightarrow r:S\in\mathcal S\}.
\tag{13}
\]

Its minimal premise sets for a new $r$ are exactly \(\mathcal S\): those rules suffice, and with no rules deriving members of $X$, a set derives $r$ only by including one such premise set. Antichain minimality excludes smaller listed alternatives.

Fix this boundary: a store \(K\subseteq X\) is supplied by a handle; no premise references are initially supplied; the available evidence queries are \(F_S\), which return the actual references for $S$ when $S\subseteq K$, and otherwise failure without a partial packet. This is one boundary from Part I's derived range. The source does not uniquely privilege it; it is now held fixed in every comparison.

The target task returns one applicable support with its references, or a correct report that none applies. Its output is useful before the inference is executed. All linear orders \(\prec\) of \(\mathcal S\) are admissible traversal data. A uniform method \(C_\prec\) inspects supports in that order, returns at first success, and returns none after all failures. Its correctness follows directly from the query contracts. No one order is claimed canonical.

The controller's mathematical outputs are explicit: selecting the next support from the supplied traversal and current cursor produces a callable binding; processing a failure produces the next cursor and continuation; processing success selects the return. If an apparatus already supplies those outputs, it has supplied the controller. A pacing action is not charged for them again.

### Theorem 6. Every correct body-only strategy coordinates every support on empty evidence

On the all-failure run with $K=\varnothing$, a correct strategy must inspect every \(S\in\mathcal S\).

**Proof.** Suppose it skips $S$. Replace the store by $K=S$. Every other support $S'\ne S$ is not a subset of $S$, by antichainness, so all queries made on the first run still fail. Inductively the strategy follows the same observations and returns none. That answer is incorrect for $K=S$, where $F_S$ would succeed. ∎

This establishes a coordination requirement, not a lower bound on mental effort. A prepared uniform scanner can meet it routinely, regardless of the number of internal inspections.

### 12.1 One prior preparation, four rival verdicts

Let \(\Pi_0\) say that every individual \(F_S\) application is routine, including its own retrieval, while the target's next-call selection and continuation are not supplied by an already-routine controller or interpreter. For a definite negative comparison, this is a complete preparation statement about the relevant uses. With an incomplete inventory the remaining controller is unestablished rather than disproved.

| Proposed criterion | Verdict for \(C_\prec\) with exactly \(\Pi_0\) | What follows |
|---|---|---|
| Eventual correct result | A terminating scan exists | Mathematical feasibility only |
| Arbitrary finite composition of routine leaves | Credits the entire scan | Adds unsupplied control and is not justified by this preparation |
| Native applications with explicit residual control | Credits the inspections; retains next-call selection and continuation | Exact preparation-relative contribution |
| Every internal implementation step remains a separate skill even after the whole scan is prepared | Retains private steps as independent mastery requirements | Needs an additional export requirement; routine use of the whole does not establish those independent exports |

The excluded inference is (11), not a generous policy compared with a different stingy preparation. Both graphs are interpreting the same routine-use inventory.

### 12.2 What mastering the target adds

The same target \(C_\prec\), from the same store-handle boundary, performs all inspections and their coordination. Under \(\Pi_0\), prior finder mastery covers the actual checks once selected. Mastery of the uniform scan, **if it qualifies as a skill**, adds its organized application, including its control. Its contribution is not another proof that a scan program exists.

For this prescribed method and body-only access, let a B2 realization be a uniform correct implementation over **all** admitted stores, and let its use-set record calls across its possible runs. Theorem 6 then makes every \(F_S\) a member of every realization's use-set, so a necessary-use prerequisite rule can give \(F_S\to C_\prec\) for every support. This does not say that every finder is invoked on each successful execution. A contribution rule credits exactly the corresponding inspection and retrieval work. Neither rule is entitled to say that mastering all finders has already made the whole scan routine. The remaining controller must be recoverable.

By contrast, a separate executor \(E_S\) beginning with an already supplied $S$-ticket does not perform that finding work. The edge \(F_S\to E_S\) does not follow from the finding theorem. A “find and then execute” target has a different initial boundary and body; it must be named and analyzed as that target in both B1 and B2.

These edges are acyclic on the displayed skill class: finder uses are below the scan and no reverse edge is prescribed. More generally, subcall edges are acyclic if the **final skill classes** admit a rank strictly increasing from called skill to caller. A finite unfolded invocation tree alone does not prove this: identifying two invocation addresses as the same uniform skill can create a self-loop. Thus a rank on an acyclic definition graph must survive the chosen skill equality. No acyclicity claim is made for arbitrary alternative-realization or co-mastery rules.

### 12.3 A merger obstruction that includes every permitted static label

Let \(\Pi_1\) be the same preparation plus a routine native \(C_\prec\). That closed native scan supplies its own internal bindings. A prepared open scan controller is a different positive case: its callback handles must already be supplied, or its binding work must be represented. The verifier checks that latter boundary explicitly; neither case supplies missing arguments for free.

Consider a graph whose only preparation-dependent fields are the individual finder mastery bits. Allow arbitrary static vertices, edges, source dictionaries, and scan program descriptions.

**Theorem 7.** If the proposed preparation class admits both \(\Pi_0\) and \(\Pi_1\), no such encoding answers the target's residual-control question for both.

**Proof.** Every finder bit has the same value in the two preparations. All other permitted data are static on the fixed source. The entire graph state, target address, and independently supplied task data are therefore equal. Any decoder gives the same answer. But \(\Pi_0\) leaves the target's controller unprepared, while \(\Pi_1\) supplies that native application. Their required residual-work answers differ. ∎

A dynamic controller-status field can repair this collision; it must be counted as preparation data. Thus the theorem excludes **all encodings with the stated dynamic restriction**, not every graph with a particular number of visually drawn vertices. Arbitrary varying labels could encode the missing status. Giving the decoder \(\Pi\) again also repairs the collision by changing its inputs; it is not a recovery proof from the proposed graph.

The admissibility premise cannot be dropped. Correctness of \(C_\prec\) does not prove its potential automaticity or prove both inventories realizable. If a candidate defines scan mastery as an independent possible state, it incurs this preservation obligation. If it denies that state, it owes the corresponding qualification argument. Theorem 7 is not evidence that every subset of method names is a realizable mastery state.

### 12.4 A grouped vertex that can pass

A vertex may mean one native parameterized method whose mastered application already supplies each promised case at its native boundary. Theorem 4 then justifies case coverage. Its mastery bit means that uniform application is routine; it cannot mean merely the conjunction of unrelated fixed-case bits.

If the required preparation class admits some cases routine without the whole uniform method, the complete encoding must additionally recover those partial profiles. A uniform-method record and fixed-case records are not duplicates solely because their final value tables agree on those cases: their promised native input domains and control commitments differ.

For B1's substitution proposal, contexts must observe the native use boundary and the residual control relevant to the preparation question, not just final values. For its derivation-support proposal, the rule alphabet must record actual controller uses when they are independent work. On native rule types admitting one-call protocols, those protocols separate any two distinct types. A family already specified as one native schema is one rule type in this statement; the theorem does not split its parameter instances. Neither equality proposal by itself proves that a qualifying heuristic or an independent preparation exists.

# Part III. Recovery, comparisons, and exact remaining obligations

## 13. Recover answers from the whole encoded state

Let \(\mathcal P_T\) be a justified preparation class, specified independently of a proposed graph, and let \(\mathcal Q_T\) be the declared Part I uses, native method interfaces, and initial boundaries. Let

\[
W_T(\Pi,q,d)
\]

be the required answer: its applicability and public results, its native routine credits, and the residual-work observations required for the particular decision. Keep data $d$ supplied independently of mastery fixed. Define

\[
\Pi\approx_T\Pi'
\iff
\forall(q,d)\in\mathcal Q_T,
\quad W_T(\Pi,q,d)=W_T(\Pi',q,d).
\tag{14}
\]

For coverage-only questions this can use Theorem 5's covered sets; for interface and control questions it retains the richer protocols. These observation choices are justified by the task and preparation contribution, not by the proposed graph's ports.

A graph construction supplies an encoding

\[
e_T:\mathcal P_T\to\operatorname{State}(G_T).
\]

Every varying vertex field, edge field, label, or dictionary field is part of that state. Static source data do not encode the current preparation. The decoder receives \((G_T,e_T(\Pi),q,d)\), not \(\Pi\) as another argument.

### Theorem 8. Exact recovery

A decoder exists set-theoretically iff

\[
e_T(\Pi)=e_T(\Pi')\quad\Longrightarrow\quad\Pi\approx_T\Pi'.
\tag{15}
\]

**Proof.** Necessity follows from equality of all decoder inputs. For sufficiency, assign to an attainable encoded state the answer of any preparation in its fiber. Equation (15) makes that value independent of the chosen preparation. ∎

For finite effectively presented preparation and query classes, enumeration constructs this decoder and returns an explicit collision when (15) fails. For an infinite class, set-theoretic factorization alone does not prove computability. Across different sources, apply the same theorem to the entire input \((T,\Pi)\), with pointed graph isomorphisms carrying the query and its arguments. The use-to-source interpretation is part of the permitted data, not an unrecorded lookup.

This proves the connection with earlier proposition-recovery tests: the observations are now actual applicability, reports, routine contributions, and residual controller requests, each derived before graph encoding.

### A constructive sufficient data format

For a finite source and native-schema family, store the source tables, each schema's argument and callback types, its promised domain, request/report/effect contracts, control definition, and public exports. Store the complete preparation statuses for the required schemas and restrictions. A decoder selects the prepared records from those statuses and runs Theorem 5 or the protocol construction. The standalone preparation verifier implements this decoding without receiving the original preparation.

If definitions form an acyclic call hierarchy, its subcall edges give an acyclic annotated format. This proves recovery on the stated family. It does not prove that each raw schema is a skill, that those edges are the charter's correct prerequisites, or that this uncompressed format is optimal. Those claims require B1, B2, and a justified compression criterion.

### Theorem 9. A finite complete interaction test

Suppose each encoded work state is a deterministic finite input/output machine. For every state retain its terminal observation, valid calls, the output/effect of each call, and its unique successor. Residual mathematical requests are among the observations.

Start by separating states with different terminal observations or valid-call sets. Repeatedly separate states if a common call has a different output/effect or successors in different current classes. At stabilization, two states are equivalent iff every finite adaptive client over these interfaces obtains corresponding observations.

**Proof.** Equivalent states have equal immediate observations; every chosen call has equal reports and equivalent successors. Induction on a finite client's remaining calls proves sufficiency, including clients whose next call depends on earlier reports. Conversely, a separation at the initial stage is immediately observable. A later separation has a witnessing call with different immediate reports or successors separated earlier. Prepend that call to the previously constructed distinguishing continuation. Finiteness guarantees stabilization. ∎

This theorem uses deterministic call/report/successor semantics. It is not the false general claim that nondeterministic trace equality and bisimulation coincide. If a system admits unresolved nondeterminism, specify the tested may/must or branching observations and prove the corresponding result. See R. J. van Glabbeek's [course notes on linear-time and branching-time equivalences](https://cgi.cse.unsw.edu.au/~rvg/6752/notes.html) for the distinction; the deterministic proof needed here is above.

The client is an observer in the preservation proof. Its existence does not add its controller to the person's routine preparation. Likewise, finite-state verification can use all actual states while the runtime method sees only its declared boundary reports.

## 14. What the rival accounts now establish

| Rival division or equality | What it preserves on the same source | Exact verdict |
|---|---|---|
| All sound positive rules, prime rules, or a generating basis | The earlier specified inference roles; with an interpretation, Horn consequence | Accepted prior results. To cover the present range it must also recover typed queries, intermediate interfaces, and control. Static recovery of closure does not itself supply those routine uses. |
| All invariant finite contracts | Domains and admissible outputs of every finite structural use in the scope | Complete for contracts by Theorem 1; insufficient by itself for method or preparation equality. |
| Verified uniform method descriptions | Common code, calls, intermediate exports, and coordination | Complete within the stated finite-state language; eligibility as effortless applications remains separate. |
| Endpoint contextual equality | Whatever the declared result-only contexts observe | Too coarse for a decision whose required answer includes outstanding control; viable for the explicitly narrower result-only question. |
| Exact private program spelling | More distinctions than public work protocols may observe | No independent reason to preserve private spelling once full native interfaces, admissible preparation answers, and all required protocols agree. |
| Native application and explicit residual work | The contribution of the same independently stated preparation | Exact for the finite method model; does not infer potential automaticity. |
| Closure under arbitrary implementation from routine leaves | Eventual mathematical computability | Cannot certify routine coordination under \(\Pi_0\). It becomes a sound operational credit only when the required native interpreter/controller, program choice, bindings, and calls are actually supplied. |
| Transport under a source isomorphism | Correct corresponding uses with the whole preparation transported | Covariance, not extra routine abilities within a fixed preparation. |

There are exact agreement conditions. If a prepared native interpreter already accepts the selected program and its bindings, and its promise covers the target's calls and control, execution is an application of that same prepared method. An implementation proof can then establish that its output satisfies the target contract. The credit comes from the stated preparation plus Theorem 4; it does not come from the bare program's existence.

Likewise, two native method presentations can be identified for the required work questions if all admitted preparations and initial boundaries produce equal protocols, with effective interpretation. Theorem 8 then permits the identification. If their equality requires a conversion, the conversion's construction, choice, and application must be included in those same preparations or left residual. An isomorphism proof alone supplies no such internal conversion credit.

Source isomorphisms transport all of Part I's data, native schemas, and preparation records. Induction on matching and protocol construction gives

\[
W_{T'}(\rho\Pi,\rho q,\rho d)=\rho W_T(\Pi,q,d).
\tag{16}
\]

A directed correspondence warrants only its proved simulation. Equation (16) makes no claim that \(\Pi\) already supplies an adapter implementing \(\rho\).

For B2, contribution, compulsory use, and co-mastery implication are different relations. Theorem 5 supplies contribution witnesses within a fixed target. Theorem 6 supplies compulsory use for the specified access class. A co-mastery rule additionally needs a justified family of jointly possible states. An internal subcall does not by itself prove a separate exported skill is mastered whenever the whole method is mastered. If edges encode only co-mastery implication, the graph must preserve preparation contributions elsewhere before claiming to serve the charter's preparation purpose.

## 15. The question still not resolved

The constructions do not prove the following required result:

> **Qualification and preparation theorem.** From the stated mathematical source, derive which common methods can become automatic, the exact native input/output/control promises of each such method, and a justified family of mastery preparations. Prove that those promises warrant the ease credited to native applications and compositions, that the preparation family respects native specialization and the relevant joint constraints, and that the resulting equality and prerequisite rules preserve all required work answers.

This is sharper than asking for an unspecified transfer policy. It identifies the data that are missing and the tests they must meet. It also separates two assertions that cannot substitute for one another:

1. A method is mathematically correct and can be executed uniformly.
2. That method's application can become effortless, with the proposed promises about selection, recognition, memory, and coordination.

For the first assertion, finite-state verification and the uniform evaluator provide proofs. For the second, the present response proves necessary control distinctions and positive native-application credits **given** already-routine uses. It does not derive every such routine-use promise from the unannotated source.

In particular, none of these arguments closes the gap:

- **Finite lookup:** every finite relation has a table, but a table and its interpreter are not a proof of effortless use.
- **Determinism:** a program determines every next step, but preparation may not supply its execution and control.
- **Few calls:** call count is not the adopted measure of effort.
- **Invariance:** two credit policies can both respect source renaming while disagreeing about an unproved routine ability.
- **Independent skill possibility:** separate possibility of mastering $a$ and $b$ does not prove a preparation where one is routine and the other is not.
- **Downward closure:** native-specialization coherence is necessary; it does not prove every coherent inventory is realizable.
- **A decoder:** computing the work answer from graph labels is not evidence that the represented person already has the decoder as a routine method.

These failures prevent a declaration that A2, or the complete mastery-DAG project, has been solved. They also prevent a source-only impossibility claim: no theorem here proves that the qualification result cannot exist. The correct status is an unresolved research result, with the finite coverage and preservation results available for it to use.

### Coverage of the revised asks

| Requested result | Established here | Remaining condition |
|---|---|---|
| Grounds for a use range before skill selection | Finite typed, source-invariant contracts; exact orbit definability; all typed boundaries | No claimed coverage of arbitrary unbounded mathematical semantics |
| Optional, selection-helping, and incomplete moves | Partial/multivalued contracts, certificates, transformations, candidate outputs, public returns | Their qualification as skills is not inferred from their correctness |
| One common method across cases | Uniform evaluator with a syntax-induction proof; retained uniform finite-state programs | Complete discovery of every correct unbounded schema is not claimed |
| All added choices on the original source | Enumerated parameters/maps/orders; stabilizer criterion for natural selectors | A chosen value and its selection work remain explicit |
| Collections and correspondences | Finite relationship structure, map and interpretation enumeration, composition/coherence | Weaker maps preserve only proved fragments |
| Same prior preparation across rivals | Graph-independent native routine records; fixed target and boundary | The full required preparation family is not derived from potential automaticity |
| Recognition, selection, coordination, execution | Exact native covers and residual protocols | Operational autonomy is not proved a complete criterion for effortlessness |
| Actual B1/B2 decision | Uniform control differs from constituent checks; correct fixed-target contribution; no unsupported finder-to-given-ticket edge | The uniform method must independently qualify before receiving a skill vertex |
| Whole-graph preservation/exclusion | Factorization criterion; constructive decoder; collision for every encoding under its stated dynamic restriction | No unrestricted claim that all labels or every merger lose information |
| Faithfulness over every permitted finite adaptive use | Deterministic finite protocol refinement, with justified interfaces | Complete B3 certification also needs B1 eligibility and B2 semantics |
| Remaining rivals or purpose choice | Explicit agreement conditions, exclusions, and the qualification theorem above | No proof that the charter leaves a purpose choice open |

## 16. Complete runnable verification

The following standalone programs use only the Python standard library. Each completed with exit code zero. Their tests check the finite constructions and explicit counterexamples; the general mathematical claims are supported by the proofs above.

| Program | Principal checks |
|---|---|
| [verify_use_envelope.py](sandbox:/workspace/scratch/2ff2d772460c/verify_use_envelope.py) | 530 relational structures; 6,274 orbit formulas; 222,820 invariant relation tables; 13,890 algebra/property inputs; 22,284 contract/boundary pairs; 7,666 natural-selector instances; 252 Horn atom maps and 2,255 compositions |
| [verify_query_calculus.py](sandbox:/workspace/scratch/2ff2d772460c/verify_query_calculus.py) | Exact generated query algebras on 18 sources and 54 requested contexts; 64 common formula certificates evaluated across the family in 3,072 checks; strict omission witnesses and alternate implementations; typed substitution and quantification |
| [verify_preparation_residuals.py](sandbox:/workspace/scratch/2ff2d772460c/verify_preparation_residuals.py) | 352 dynamic-program/exhaustive-enumeration comparisons; 6,662 certificates; 352 graph decodes without the original preparation; 32 controller-status collisions; 128 minimal-preparation checks; 2,048 source/preparation covariance checks |
| [verify_native_readiness.py](sandbox:/workspace/scratch/2ff2d772460c/verify_native_readiness.py) | 2,122 guarantee-entailment queries across 278 guarantee families; 585 specialization triples; 1,574 renaming checks; explicit rejection of free adapters, case dispatch, and cross-preparation gluing |

Run from the directory holding the four programs:

```bash
python verify_use_envelope.py
python verify_query_calculus.py
python verify_preparation_residuals.py
python verify_native_readiness.py
```

The [verification record](sandbox:/workspace/scratch/2ff2d772460c/A1-A2-revision6-verification.json) records the full results, program hashes, source pin, and normalized attachment comparisons. No test result is used as evidence that every generated method can become automatic.



