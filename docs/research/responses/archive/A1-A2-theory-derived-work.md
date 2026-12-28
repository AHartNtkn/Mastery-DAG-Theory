# A1–A2: deriving moves and accounting for the work before selection

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## 1. Results and the revised scope

This response uses the attached fourth versions of A1 and A2 and the current charter, B1, B2, B3, and third-response review at commit 017f2a6ddf1c49223521f23d94370f90496c4f98. The attached texts were checked against that commit and match it.

The positive results are:

1. From a finite Horn theory, derive **every sound, essential-premise, one-conclusion inference schema**. No method graph or selected proof inventory is an input. The construction also applies to feasible evidence contexts obtained from finite algebras.
2. Derive the opportunities available before a move is selected, the evidence references each requires, its possible preparation routes, and its execution effect.
3. Prove invariance under equivalences of the relevant consequence and evidence structure. Directed translations produce a computable family of admissible target realizations.
4. Give actual, different prerequisite verdicts for two explicit accounts of routine recognition. One uses named recognizers; the other also permits routine transport by theory automorphisms. Both accounts and their difference are derived and checked.
5. Derive all minimal sufficient sets of earlier routines for materializing and locating a selected move's evidence. Their intersection gives indispensable routines; their union gives routines that can contribute. A predecessor conjunction captures the complete sufficiency relation exactly when there is one minimal sufficient set.
6. Give a labeled graph construction and a uniform decoder for the entire stated interaction model, with a completeness criterion covering all finite adaptive uses of the methods.

The eligibility and routine-work account is provisional, as the revised A2 permits. It treats a fixed local inference schema as a candidate heuristic and specifies precisely which callable abilities its mastery supplies. It does not model learning acquisition. The earlier residual-cost countermodels do not settle the present decision and are not used as a general impossibility argument.

The scope of “every move” below is exact: every schema meeting the stated local criterion, not every proof-search algorithm, notation procedure, or possible human heuristic.

## 2. A theory determines the candidate family

### 2.1 Source data

Let \(A\) be a finite set of addressed judgments. Its members are evidence types, not skills. Let \(T\) be a finite definite Horn theory over \(A\). A clause \(S\Rightarrow a\) has a finite premise set \(S\subseteq A\) and one conclusion \(a\in A\).

Write \(C_T(K)\) for the least set including \(K\) and closed under the clauses of \(T\). Compute it by repeatedly adding the head of a clause whose premises are present. There are at most \(|A|\) strict additions. This gives a terminating algorithm for every \(K\subseteq A\).

This closure also characterizes semantic consequence: it is itself a model of the Horn clauses, and induction on the construction shows it is included in every model including \(K\). In particular, when \(a\notin C_T(K)\), that closure is a concrete countermodel to \(K\Rightarrow a\).

The input is the theory. Displayed clauses are not assumed to be the heuristic units. Adding a redundant clause will not change the construction below.

A task's materialized evidence store is a finite map with domain \(K\subseteq A\), giving an assumption or certificate reference for each recorded judgment. The caller may initially receive only an opaque store handle and explicit references \(J_0\subseteq K\). Membership in \(K\) is then a fact about the store, not a membership test whose answer has already been supplied to the caller. Locating other references is work. The distinction between \(K\) and \(C_T(K)\) is also essential:

- membership in \(K\) means that evidence is already materialized in the store; its reference need not yet be supplied to the caller;
- membership in \(C_T(K)\) means that evidence can be justified from the store's contents.

If these are identified, every sound inference \(K\mapsto K\cup\{a\}\) becomes the identity after closure. That quotient erases the work of finding and constructing the evidence for \(a\).

### 2.2 The local-move criterion

A candidate local move has a fixed finite input pattern \(S\), contributes a specified judgment \(a\notin S\), and meets:

\[
a\in C_T(S),
\qquad
\forall s\in S,\quad a\notin C_T(S\setminus\{s\}).
\tag{1}
\]

The first condition is soundness. The second says that every demanded evidence item is essential to the claimed inference. It has a semantic witness: after deleting that item there is a model satisfying the remaining premises and falsifying the conclusion.

This is a mathematical reason to consider the pattern as a candidate heuristic. It recognizes a fixed relevant evidence configuration and contributes a justified step, without requiring a final task goal. Its use may remain optional. The criterion does not assert that every such pattern must be a distinct skill under every future B1 definition.

Define

\[
\mathcal M_T
=\{(S,a):a\notin S,\ (1)\text{ holds}\}.
\tag{2}
\]

Enumerate all \(S\subseteq A\), all \(a\notin S\), and the indicated closures. This obtains the complete family.

**Theorem 1 — completeness and recovery.**

1. The construction yields exactly all schemata satisfying the local criterion.
2. Every sound new one-judgment inference is covered:
   \[
   a\in C_T(K)\setminus K
   \Longleftrightarrow
   \bigl[a\notin K\ \land\
   \exists(S,a)\in\mathcal M_T,\ S\subseteq K\bigr].
   \tag{3}
   \]
3. Closing evidence stores under \(\mathcal M_T\) recovers \(C_T\).

**Proof.** The enumeration directly decides the conditions in (2). For the nontrivial direction of (3), choose an inclusion-minimal subset \(S\subseteq K\) from which \(a\) follows. It exists because \(K\) is finite. It satisfies (1). Conversely, monotonicity gives \(a\in C_T(K)\) from \(S\subseteq K\). Every generated schema is sound, and (3) supplies every missing consequence, proving recovery. \(\square\)

No canonical minimal support is selected. Every admissible minimal support is generated.

Support minimality is not compositional indecomposability. A generated schema may also be implementable through other intermediate conclusions. Its direct local application and an expanded procedure with visible intermediates are different operational descriptions; neither is silently substituted for the other.

### 2.3 The method graph is now derived, rather than assumed

For \(m=(S,a)\), an application is valid when \(S\subseteq K\). Execution consumes a matching evidence ticket and returns a reference for \(a\), a receipt, and an updated store handle, whose mathematical state changes by

\[
K\longmapsto K\cup\{a\}.
\tag{4}
\]

The application can be valid even when \(a\in K\). It makes new visible progress exactly when \(a\notin K\).

The updated handle does not disclose every other entry of the store. This prevents an unrelated successful application from silently becoming a routine read of all evidence.

Generate a state graph with vertices \(K\subseteq A\) and a labeled edge for each valid application. It can have loops. Restricting to progress applications gives a finite acyclic graph: every such edge increases \(|K|\). Its paths are precisely the progress executions of the generated local methods.

This supplies the missing direction of inference in the previous response:

\[
\text{theory}\ \longrightarrow\
\text{essential inference schemata}\ \longrightarrow\
\text{application states and composition}.
\]

The earlier free-path factorization theorem can now be applied to this derived progress graph. Its state-specific edges must still be distinguished from the reusable schema labels \((S,a)\).

## 3. Evaluation and reasoning arise from the same generator

The construction is not restricted to arbitrary propositional examples.

Take an algebra \(M\) with a finite signature and finitely many nonempty finite sorts, all given by explicit tables, and a finite typed variable context \(X\). Element names are parameters of its supplied finite tables. Generate all parameterized term functions by closing projections and constant functions under the algebra's operations.

There are only finitely many functions of each required type on the finite assignment set. Thus closure terminates. Structural induction on terms proves that every parameterized term function is generated, and each generated function has a term construction. No inference-method inventory was supplied.

Use addressed equality judgments

\[
\operatorname{Eq}(f,g)
\]

for same-sort generated functions \(f,g\). A value assertion is \(\operatorname{Eq}(f,\operatorname{const}_v)\), with the value \(v\) recoverable from its address. Evaluate these judgments at every assignment \(X\to M\). This finite truth table gives:

- which evidence stores are feasible;
- which addressed judgments follow from a store;
- all essential one-conclusion schemata by (2), restricted to feasible premise sets.

Theorem 1 applies to feasible stores: every subset of a feasible store is feasible, so its minimal-support proof remains valid. Infeasible premise sets are excluded rather than promoted into useful rules by vacuous entailment.

The address \((f,g)\) is retained even when two equality predicates have the same truth set. A task asks for evidence of a specified equality; a proof of another equivalent equality is an input from which that requested evidence may need to be constructed. Quotienting the addresses by truth-set equality would erase that action.

For a nontrivial finite cancellative additive monoid and independent variables \(u,x,y\), the general generator yields the reasoning pattern

\[
\operatorname{Eq}(u+x,u+y)
\Rightarrow
\operatorname{Eq}(x,y).
\tag{5}
\]

It also yields evaluation patterns such as

\[
\operatorname{Eq}(x,\operatorname{const}_v),\
\operatorname{Eq}(y,\operatorname{const}_w)
\Rightarrow
\operatorname{Eq}(x+y,\operatorname{const}_{v+w}),
\tag{6}
\]

whenever both premises are essential; if a smaller support suffices, the generator returns that smaller support instead.

In (5), the initial evidence is the addressed sum equality. Its recognition task is to locate that evidence, and execution constructs evidence of the target equality. No individual operand values are supplied or required. In (6), the initial evidence identifies the operand values. The common generation rule distinguishes the input patterns and outputs without a manually supplied “cancellation skill” or “addition skill” list.

The companion verifier constructs this interface from the addition table of the two-element group. It exhaustively checks a one-variable context and separately checks the reasoning and evaluation patterns in a three-variable context. It does not claim to exhaust the much larger latter interface.

This semantic class does not represent raw notation or distinctions between different term spellings denoting the same function. Such tasks require a syntax interface. That is a stated scope limit, not a conclusion that their work is unimportant.

## 4. Opportunities, evidence, and choices before execution

The following services are derived uniformly from \(\mathcal M_T\).

| Service | Input supplied before the call | Result |
| --- | --- | --- |
| Inspect one pattern | \(m=(S,a)\), store handle | Whether all \(S\)-evidence is present; the references when it is |
| Inspect a target | Address \(a\), store handle | Every minimal support for \(a\) whose evidence is present |
| Inspect the theory | Store handle | Every currently supported schema, with its evidence references |
| Report progress opportunities | Any preceding report and store | Which supported applications would add a currently unrecorded judgment |
| Prepare a chosen pattern | \(m=(S,a)\), initial store | A route to obtain missing \(S\)-evidence, or a report that none is possible |
| Apply a chosen ticket | A schema and its matching evidence references | A certificate for its head and the update (4) |

The theory-wide inspection starts with no suitable move selected. A target inspection starts with a requested judgment, but no support or derivation selected. A selected-ticket application starts after those choices and searches have already been completed. They are different tasks.

For any schema, its initially missing evidence is exactly \(S\setminus K\). Its preparation alternatives are all valid finite progress executions ending in a store that includes \(S\). Every such execution is generated from the theory-derived methods. A failure to find a route is decidable in this finite class.

Absence of a record is not a proof that its judgment is false. Also, an exact missing-set report is a separate task from a finder that returns only failure. Its implementation must perform the necessary inspections; those are not automatically credited to a mastered finder with the weaker output interface. Locating the final support references is accounted for separately in §8.5.

No strategy is privileged. The opportunity report returns every admissible choice. Different choices may add different facts, expose different subsequent opportunities, and use different evidence. What holds for every choice is obtained by universally quantifying over this finite family, not by pretending one selected route was necessary.

A compiled local rule includes a checked entailment certificate. The theory determines the family of valid certificates; no particular proof is part of its identity here. If an implementation chooses a proof, that choice is additional implementation data. The observations studied below include its interface, evidence references, and visible execution receipts, but not the internal identity of that proof certificate.

## 5. Which correspondences preserve this structure?

### 5.1 Equality of the relevant mathematical structure

For finite Horn sources, a bijection \(\rho:A\to A'\) preserves the relevant structure when

\[
\rho[C_T(S)]=C_{T'}(\rho[S])
\quad\text{for every }S\subseteq A.
\tag{7}
\]

This isomorphism condition is stated independently of skills: it preserves exactly which addressed judgments follow from supplied judgments. For finite model/attribute sources, also require preservation of feasibility of evidence stores.

**Theorem 2 — transport.** Such an isomorphism bijectively carries

\[
(S,a)\longmapsto(\rho[S],\rho(a))
\]

between the generated candidate families. It preserves inspection reports, missing-evidence sets, evidence references, valid applications, progress, and all sequential executions.

**Proof.** Equation (7) preserves soundness. Its inverse preserves failure of entailment after deleting any premise, hence essentiality. Bijections preserve inclusion and set difference. Substitution into the definitions of each service gives the stated transport equations. Induction on a sequence of calls proves the execution statement. \(\square\)

Same-interface Horn presentations with the same closure therefore yield the same family, even if their displayed clauses differ. They are connected by adding entailed clauses and deleting redundant ones: add the second presentation, then delete the first presentation's unneeded clauses.

An acyclic transparent name for an operational program must preserve its full expanded interface and visible events. A name for a composite exposing intermediate evidence is not identified merely with the end-to-end sequent that omits those visible intermediates.

For finite algebras, algebra isomorphisms transport assignments, generated term functions, addressed judgments, and the construction. Adding an operation explicitly defined by an existing term does not enlarge the generated term-function family. A conservative addition of a genuinely new evidence-address format requires an evidence translation; conservativity alone does not say whether its evidence is already supplied, must be unpacked, or must be constructed.

### 5.2 Directed relationships and admissible target methods

A map \(f:A\to B\) preserving consequences satisfies

\[
f[C_T(S)]\subseteq C_U(f[S]).
\tag{8}
\]

It carries \((S,a)\) to the sound contract \(f[S]\Rightarrow f(a)\). That contract can cease to be essential, or become a reuse of already supplied evidence.

For finite model/attribute sources, additionally require that images of feasible evidence sets are feasible. Without this condition the relationship is usable only on the inputs with feasible images; consequence preservation alone can map a feasible task to an impossible target boundary.

Its admissible minimal target supports are exactly

\[
\{V\subseteq f[S]:(V,f(a))\in\mathcal M_U\},
\tag{9}
\]

unless \(f(a)\in f[S]\), when reuse is also available. They are computable by finite enumeration. Different supports can demand different evidence; all are retained.

Composition of relationships acts on the full translated boundary. Selecting a minimal support and discarding other supplied premises before the next translation can discard an alternative that the later theory makes useful. Therefore such selections are not asserted to compose canonically. For a diagram of theories, selected realizations must satisfy the diagram's method-level compatibility equations. Under isomorphisms, the support transport is bijective and no minimization choice arises.

## 6. A provisional B1 account with an explicit meaning of mastery

### 6.1 Local inference services

For this decision, count each generated local schema \(m=(S,a)\) as a candidate routine service with two exported operations:

- **Inspect:** recognize its premise pattern and retrieve its evidence references, without applying the inference;
- **Apply:** given a matching ticket, construct its conclusion certificate.

Mastering this candidate means that both operations can be invoked as routines. It does not mean that its conclusion is already true in the current evidence store, that every application is useful, or that a move has already been selected.

This is the provisional mathematical meaning of the capability, not a model of how a learner acquires it. A routine library \(L\subseteq\mathcal M_T\) supplies those ports for its members. An invocation outside that library remains an explicitly identified task. We preserve the identity, phase, and evidence demands of such tasks instead of assigning them an arbitrary scalar cost.

Work traces expand transparent program names before recording capability calls and outstanding tasks. Naming an existing composite creates no additional event or capability. Treating a new parameterized program as a separately mastered service is an explicit change to the capability account.

Common control can enumerate a supplied finite list, branch on returned reports, forward already obtained references, and apply the specified store update. It cannot inspect an opaque evidence store through an unlisted routine, synthesize a new theorem application as a free action, or silently invoke a theory-translation adapter. Such operations can be added, but their availability changes the capability account and must be recorded.

The mathematical reason for considering these services is their fixed finite essential evidence pattern and their certified one-conclusion contribution. This is a stated local criterion. It does not assert that an arbitrary complete decision algorithm is one automatic skill.

### 6.2 The issued equality candidates on this generated family

Admit all nonempty progress derivations, with a local schema as a rule type. Each \(m=(S,a)\) has a one-step derivation at store \(K=S\), so different schemata have different occurrence supports.

For substitution, compare their partial store transformations

\[
F_{S,a}(K)=K\cup\{a\}\quad\text{defined exactly when }S\subseteq K.
\tag{10}
\]

Observe applicability and the returned judgment/store. If two partial transformations are equal, their domains have the same unique inclusion-minimum, so their supports are equal. Evaluating at that support then identifies their heads, because neither head belongs to the support.

Thus both issued equivalences are discrete on this complete local family. This is a positive agreement result, not an assumed rule inventory. Optional omission of a move in a derivation establishes that the move was not used there; it does not establish that its opportunity was absent or that the ability to apply it was unavailable.

### 6.3 An actual shared heuristic: the evidence finder

Every local service derives a read-only evidence finder

\[
\operatorname{Find}_S(K)=
\begin{cases}
\text{the references for all }s\in S,&S\subseteq K,\\
\text{failure},&\text{otherwise}.
\end{cases}
\tag{11}
\]

It depends on the support, not on the conclusion. The family of such finders is generated by projecting the support field of \(\mathcal M_T\), with duplicates removed.

Two finders are contextually equal exactly when their supports are equal: the domain again has unique minimum \(S\), and the returned references agree. This gives a justified merger of duplicate finder uses. Mastering the shared finder makes recognition and evidence retrieval routine for every move using that support. The different proof-producing effects remain distinct.

A factor graph can therefore give one finder vertex per nonempty distinct support and one local-move vertex per \((S,a)\), with an edge from its finder to the local move. Its labels state that the edge covers the recognition/evidence phase; the conclusion-building phase remains the target's contribution. A decoder uses the finder label to retrieve the exact references and the move label to perform (4). Empty-support finders require no evidence search.

This is a graph of that specific work factorization. It is not a proof that all helpful predecessors, all indispensable predecessors, and all learning orders coincide. In particular, a full move with exported inspection can help another move with the same support. Adding every such helpfulness relation as a directed prerequisite would introduce reciprocal relations; factoring the common finder describes the common work without identifying their different effects.

If a different B1 definition exports only a final conclusion and hides its inspection/evidence interface, that partial-work credit does not follow. The unsupported inference would be that mastery automatically exports the hidden subprocedure. The present definition supplies that export explicitly.

## 7. A B2 decision that begins before a move is selected

### 7.1 The source class and the task

Let \(X\) be a finite set of independent input judgments, let \(r\notin X\), and let \(\mathcal S\subseteq2^X\) be an antichain. The theory has precisely the essential clauses

\[
S\Rightarrow r,\qquad S\in\mathcal S.
\tag{12}
\]

Equivalently, start with any finite single-head Horn presentation and derive its minimal supports by Theorem 1. The complete nonidentity local family is exactly the family in (12).

Before selection, the task supplies the theory and an evidence-store handle for \(K\subseteq X\), with \(J_0=\varnothing\). It supplies neither a matching support nor separate membership answers or evidence references. The required report is

\[
\operatorname{Opp}_r(K)
=\{(S,\text{its evidence references}):S\in\mathcal S,\ S\subseteq K\}.
\tag{13}
\]

No inference is committed merely to discover its availability. Selecting one reported ticket and applying it is a later operation. This task accounts for an optional next move: it need not compute a final value or choose a complete proof strategy.

### 7.2 Named recognizers: the exact prerequisite answer

First admit as prior routine observations only the finders \(\operatorname{Find}_S\) for the named supports in \(\mathcal S\). A nonroutine evidence inspection is still possible, but is remaining work, not work already covered by those routines.

**Theorem 3 — recognition coverage.** When the supports are nonempty, the complete report (13) can be obtained uniformly using only these routine finders and the stated common control exactly when every support finder is available.

**Proof of sufficiency.** Inspect every support in the finite list and return every successful report. The output already includes its evidence references. No move selection, theorem search, or evidence invention is hidden in this construction.

**Proof of necessity.** Suppose the finder for \(S\in\mathcal S\) is missing. Compare the stores \(K=S\) and \(K=\varnothing\). Every other support \(U\in\mathcal S\setminus\{S\}\) is not a subset of \(S\), by the antichain property, and is nonempty. Thus every available finder returns failure in both stores. Any adaptive program using only those reports has the same transcript on both. Yet the required opportunity sets differ: \(S\) is available only in the first. Some additional nonroutine inspection or other routine capability is necessary. \(\square\)

If \(\mathcal S=\varnothing\), the report is constantly empty. If \(\mathcal S=\{\varnothing\}\), its empty evidence packet is constantly available. These cases require no evidence inspection and are not charged a nonempty-support prerequisite.

For a candidate heuristic that finds an available justification for \(r\), this is a definite B2 verdict on its recognition/evidence work. Every nonempty support finder contributes, and all are required for uniform complete coverage in this account. A selected successful proof can use only one branch. Intersecting those successful execution traces gives the wrong answer to the before-selection task because those traces assume the support choice and evidence search have already succeeded.

If B2's “realizations” instead mean total implementations of (13), every such implementation must account for the missing-support distinctions in the proof. If it allows nonroutine raw inspections, a realization need not call every named finder; omitting the finder does not mean its work has been made routine. Necessary whole-call occurrence alone must therefore be supplemented by a coverage account.

### 7.3 A competing theory-derived account changes the answer

The theory also determines its automorphism group:

\[
\Gamma_T
=\{\sigma\in\operatorname{Sym}(X):
\{\sigma S:S\in\mathcal S\}=\mathcal S\}.
\tag{14}
\]

It is effectively computable by checking the finitely many permutations. For each automorphism,

\[
\operatorname{Find}_{\sigma S}(K)
=
\sigma\!\left(
\operatorname{Find}_S(\sigma^{-1}K)
\right).
\tag{15}
\]

The inverse-renamed store can be implemented as a view forwarding an address to the corresponding original address; it need not first discover all the unknown membership bits.

Suppose these certified view and reference-transport adapters are also routine. Then a finder supplies its entire support orbit. The exact coverage criterion becomes:

\[
\text{the routine finders meet every nonempty support orbit.}
\tag{16}
\]

Sufficiency follows by (15) and the same finite scan. For necessity, a missing orbit gives a support \(S\) for which every available transported finder still fails on both \(S\) and the empty store. The previous indistinguishability proof applies. Every minimal sufficient set is a transversal choosing one finder from each orbit; no particular transversal is selected.

For the theory \(p\Rightarrow r,\ q\Rightarrow r\), the two named finders are both required in the first account. In the second, the theory automorphism exchanging \(p,q\) makes either finder sufficient. These are different conclusions about actual evidence-discovery work, with explicit procedures and lower bounds. They are not arbitrary cost assignments.

The precise conditional premise is whether discovering, checking, and applying these correspondence adapters is already routine. A1's transport theorem proves their correctness and provides all admissible adapters. It does not by itself place them in the prior routine library.

Likewise, adding a routine general membership reader, a parameterized support finder, or an entire theory interpreter changes the available capabilities. A complete algorithm using such an interface does not establish that the same work is already routine in the named-service account. Conversely, the named-service lower bound does not exclude those competing accounts.

### 7.4 Meaning of a proposed shared vertex

Under the symmetry account, a shared finder vertex can mean the parameterized service

\[
(S'\text{ in the orbit},K)
\longmapsto\operatorname{Find}_{S'}(K),
\]

implemented using (15). Mastering it means that identification of the requested orbit member, its certified adapter, and the returned evidence transport are routine. It is more than storing several finder descriptions at one vertex.

Under the named-service account, a vertex grouping two finders can instead promise that both are routine. That conjunctive mastery bit cannot by itself encode the two distinct partial capability states in which exactly one finder is routine. For incomparable supports \(S,U\), at store \(S\) the library supplying \(\operatorname{Find}_S\) can retrieve the requested \(S\)-references. A library supplying only \(\operatorname{Find}_U\) receives failure on both \(S\) and the empty store, so it cannot complete that task routinely. Both partial states map to an unmastered conjunctive vertex. Static labels and edges cannot recover this missing dynamic distinction when the only status input is that one bit. The distinction is which requested work remains, not a claimed difference between arbitrary scalar costs.

A representation can preserve the partial states by retaining separate routine-status ports, or the stronger symmetry account can justify treating them as the same capability. These are explicit alternatives. There is no claim that every representation with a shared vertex loses the work distinction.

## 8. All preparation alternatives, and what prerequisites actually cover

This section uses the individual local-service account of §6.1. The units are individual generated moves, not automorphism orbits or arbitrary bundles. The initial evidence store remains an argument.

### 8.1 Materialization coverage without a scalar work convention

Fix \(f=(F,b)\in\mathcal M_T\), initial evidence \(K\), and a prior routine library \(L\subseteq\mathcal M_T\setminus\{f\}\). Let \(C_L(K)\) be closure under the moves whose application ports are routine.

Define

\[
\operatorname{Prep}_f(K,L)
\quad\Longleftrightarrow\quad
F\subseteq C_L(K).
\tag{17}
\]

It says that the required evidence records for this particular application can be made present using earlier routines. It does not substitute another route to \(b\) for carrying out \(f\). It is a materialization profile: records already in the opaque store may still need to be located. Section 8.5 gives the stronger profile that also requires obtaining their references.

The condition accounts for recognition and evidence finding: repeatedly inspect the routine services, choose any productive reported application, and apply it. Every maximal such sequence ends at \(C_L(K)\).

**Proof of that claim.** Each productive application adds a fact, so there are at most \(|A|-|K|\) of them. Every intermediate store is included in \(C_L(K)\), by induction. A terminal store is closed under \(L\); otherwise another productive application would remain. Leastness of closure gives the reverse inclusion. \(\square\)

An implementation does not need a free test of which heads are already known. It can make \(|A|\) full passes over the routine services, calling Inspect and then Apply whenever the premises are available, including valid applications whose head was already present. Each nonclosed pass adds at least one judgment, so these passes materialize \(C_L(K)\). A final pass collects the references exposed by all now-ready services. This is a fixed finite controller; it assumes no favorable hidden choice of strategy. It neither forces the user to saturate the store nor identifies saturation with every optional shorter interaction.

Let

\[
\mathcal C_f(K)
=\min_{\subseteq}
\{L\subseteq\mathcal M_T\setminus\{f\}:
\operatorname{Prep}_f(K,L)\}.
\tag{18}
\]

This is an effectively computable antichain of all minimal sufficient libraries. Enumerate libraries, compute their closures, and remove nonminimal sufficient ones. This may be expensive; no polynomial-time bound is claimed.

There are three distinct cases:

\[
\begin{array}{ll}
\mathcal C_f(K)=\{\varnothing\}
&\text{exactly when the required records are already materialized},\\
\mathcal C_f(K)=\varnothing
&\text{exactly when }F\nsubseteq C_T(K),\\
\mathcal C_f(K)\text{ has nonempty members}
&\text{otherwise}.
\end{array}
\tag{19}
\]

For the middle equivalence, if \(F\subseteq C_T(K)\), every missing \(a\in F\) has a canonical rule \(U_a\Rightarrow a\) with \(U_a\subseteq K\), by Theorem 1. Its head belongs to \(F\), whereas \(b\notin F\), so it is not the forbidden target \(f\). Those immediately applicable routines materialize \(F\). The converse follows from soundness. The first case of (19) asserts that no record needs construction; it does not assert that locating its reference is free.

### 8.2 Indispensable, helpful, and sufficient are different relations

For every library \(L\),

\[
\operatorname{Prep}_f(K,L)
\iff
\exists C\in\mathcal C_f(K),\ C\subseteq L.
\tag{20}
\]

For a feasible profile:

- \(g\in\bigcap\mathcal C_f(K)\) exactly when \(g\) is indispensable.
- \(g\in\bigcup\mathcal C_f(K)\) exactly when \(g\) can make a genuine marginal contribution in some prior library.

For the second assertion, if \(g\in C\) for a minimal cover, \(C\setminus\{g\}\) fails while \(C\) succeeds. Conversely, if adding \(g\) changes failure into success, a minimal sufficient subset of the enlarged library must include \(g\). This proves the criterion.

Thus two sufficient libraries can be compared by their complete preparation answers, and optional contributions can be identified, without introducing a scalar cost or inferring necessity from one chosen proof.

### 8.3 What an ordinary predecessor conjunction loses

Suppose a proposed predecessor set \(P\) is intended to mean

\[
\operatorname{Prep}_f(K,L)\iff P\subseteq L.
\tag{21}
\]

**Theorem 4 — exact AND criterion.** For a feasible profile, such a \(P\) exists exactly when \(\mathcal C_f(K)\) has one member. That member is the unique possible \(P\).

**Proof.** The right side of (21) has exactly one inclusion-minimal satisfying set, \(P\). Equation (20) says the left side has exactly the members of \(\mathcal C_f(K)\) as its minimal satisfying sets. Equality is equivalent to those families agreeing. \(\square\)

With several incomparable sufficient libraries, their intersection need not prepare the target. Recording all possibly helpful predecessors as compulsory instead requires the union and can demand strictly more than any sufficient alternative.

This rules out the AND interpretation of an edge set as a complete preparation-coverage account in the nonprincipal cases. It does not rule out DAGs whose labels retain the antichain, nor arbitrary decoders using additional method data.

An infeasible profile needs a feasibility flag. Taking an intersection over an empty realization family would create vacuous prerequisites and give the wrong answer.

### 8.4 A stronger consequence for the materialization-only necessary graph

For feasible targets define \(E_f(K)=\bigcap\mathcal C_f(K)\). Give infeasible targets no asserted necessary edges and mark their infeasibility separately.

**Theorem 5 — every indispensable preparer is initially applicable.**

\[
g\in E_f(K)\Longrightarrow S_g\subseteq K.
\tag{22}
\]

**Proof.** The assertion is vacuous when \(F\subseteq K\). Otherwise, suppose \(g=(S_g,c)\) is indispensable and \(S_g\nsubseteq K\). Its conclusion cannot already belong to \(K\): applications adding only already materialized records can be omitted from a successful materialization.

A successful preparation derives \(c\), so \(c\in C_T(K)\). Choose a minimal \(U\subseteq K\) deriving \(c\). The canonical rule \(h=(U,c)\) is initially applicable. It differs from \(g\), because \(S_g\nsubseteq K\). It also differs from \(f\): equality would imply \(U=F\subseteq K\), contrary to the nontrivial case.

Apply \(h\) first and replay a successful preparation, omitting all applications of \(g\). Its conclusion is already present; additional positive evidence cannot disable the other applications. This prepares \(F\) without \(g\), a contradiction. \(\square\)

It follows that \(\mathcal C_g(K)=\{\varnothing\}\) whenever \(g\in E_f(K)\). Therefore the graph \(g\to f\) of necessary preparation routines has **no directed paths of length two**. It is a DAG, and its edges already are its cover relation.

This shallow result is significant. Including every derived essential support provides direct alternatives to intermediate routines, so necessary-only predecessors discard much of the possible preparatory work. The complete antichains still record that work. The theorem does not automatically extend to orbit or bundle vertices: the direct replacement can belong to the same bundled capability being removed.

The edge relation also depends on \(K\). If all required records are present initially, materialization is empty. A boundary with missing records can have nonempty covers. These are conditional work profiles, not unconditional predecessor claims for every task.

### 8.5 Complete evidence preparation: locating the references too

The corrected full state distinguishes the store \(K\) from the references \(J_0\subseteq K\) already supplied to the caller. For a routine local-service library \(L\), put

\[
V=C_L(K),\qquad
J_L=J_0\ \cup\
\bigcup_{\substack{g=(S_g,a_g)\in L\\S_g\subseteq V}}
(S_g\cup\{a_g\}).
\tag{24}
\]

**Theorem 5a — exact reference coverage.** \(J_L\) is exactly the set of judgment references that can be obtained using those routine services and the stated controller. Thus complete ticket preparation for \(f=(F,b)\) is

\[
\operatorname{Ticket}_f(K,J_0,L)
\iff F\subseteq J_L.
\tag{25}
\]

**Proof.** A successful Inspect returns only its support references; a successful Apply returns its head reference. Every reachable record belongs to \(V\), by soundness of closure under \(L\). Therefore every obtained reference is in (24). Conversely, the fixed-pass saturation algorithm materializes \(V\). One final pass over every now-ready service returns all the references in its support and its head. Together with \(J_0\), these are exactly (24). \(\square\)

If independent finder routines are also available, add each successfully retrieved finder support to (24). This extension is again a finite, effective construction.

Enumerating prior libraries using (25) gives a second antichain \(\mathcal C_f^{\mathrm{ticket}}(K,J_0)\). Equations (20), the union/intersection contribution criteria, and Theorem 4 apply to this monotone sufficiency relation too. The directness and shallow-graph Theorem 5 does not.

To apply B2's necessary-use proposal to these covers, its realizations mean complete preparations using prior routine services and common control, with no outstanding evidence-construction or evidence-location task. If “realization” instead includes a correct implementation with nonroutine raw lookups, that implementation can omit the helpful whole services. Its omission then establishes executability without them, not that their work has already been made routine. The two interpretations answer different questions and are not interchanged.

Here is a complete counterexample to transferring that shallow result. Let \(S\ne\varnothing\) consist of independent input judgments, and let the theory have just \(S\Rightarrow a\) and \(S\Rightarrow b\), with distinct new heads. Its complete essential local family consists of these two services, \(f\) and \(g\).

At the boundary \(K=S,\ J_0=\varnothing\), both materialization profiles have empty covers: the records are present. But the only other whole service able to return their references for \(f\) is \(g\), and conversely. Therefore

\[
\mathcal C_f^{\mathrm{ticket}}=\{\{g\}\},
\qquad
\mathcal C_g^{\mathrm{ticket}}=\{\{f\}\}.
\tag{26}
\]

The necessary-use edge rule for these routine-preparation realizations on the prescribed vertices forces \(f\leftrightarrow g\). No vertex labels can make that directed relation acyclic. The difference from the materialization-only answer is exactly the previously uncounted evidence-location work. Allowing an uncredited raw lookup removes the whole-service necessity but leaves that lookup as new work.

The common finder \(\operatorname{Find}_S\) from §6.3 supplies that work directly. Adding it as a candidate gives sufficient factor edges from the finder to each local move, leaving each conclusion-building step as new work. This is a valid acyclic **factorization account**. It is a different B2 rule from intersecting all possible whole-service realizations: with the finder added, another full service remains an alternative sufficient provider.

Thus the findings are decisions, not a blanket impossibility:

- the named whole-service necessary-use rule fails to yield a DAG on the class in (26);
- the common-finder factorization gives a concrete acyclic alternative;
- a symmetry-aware or bundled skill account requires recomputing the exports and cover families, and can give another verdict.

For a uniform finder-composition test with no initial references or transport adapters, if prior exported finder supports are \(\mathcal R\), then

\[
\operatorname{Find}_F\text{ is uniformly routine}
\iff
\bigcup\{S\in\mathcal R:S\subseteq F\}=F.
\tag{27}
\]

For sufficiency, call the listed subset finders and assemble their references; any failure means a demanded reference is missing. For necessity, if \(x\in F\) is uncovered, all prior finders have the same response on \(F\) and \(F\setminus\{x\}\): supports outside \(F\) fail in both, and those inside it omit \(x\). The required finder distinguishes the two. This proves the full reference-location criterion without a chosen scalar cost.

## 9. A sufficient B3 criterion and a complete decoder

### 9.1 Required observations, fixed independently of the graph

For the declared local-method model, the observations are:

1. available and missing evidence for every candidate pattern;
2. every currently supported move and every progress opportunity, before selection;
3. the evidence ticket and visible result of any selected valid application;
4. the phase-specific routine capabilities supplied by a mastery state;
5. the resulting sequence of routine calls and outstanding nonroutine tasks;
6. preparation feasibility, minimal sufficient libraries, indispensable routines, and possible marginal contributions.

These observations are justified by the work in §§4–8. They include proof advancement and intermediate opportunities even when no final value or goal is requested.

The record of addresses \(A\) is part of the interface. It cannot be recovered from an empty move graph, or from move labels that never mention an unused judgment. Any graph claiming this coverage must retain that record or use a genuinely fixed public address interface.

### 9.2 A concrete labeled graph construction

For a finite Horn theory, construct the phase-factor graph \(G_T\):

- Public boundary data: the judgment-address set \(A\).
- One finder vertex for every distinct nonempty support in \(\mathcal M_T\), labeled by that support.
- One local-service vertex for every \(m=(S,a)\in\mathcal M_T\), labeled by \(S,a\).
- An edge from the finder for \(S\) to each local service with that support.
- A fixed export interpretation: mastery of a finder exports (11); mastery of a local service exports its finder and its application operation.

This graph is acyclic because all edges go from finder vertices to local-service vertices. Its edges designate a sufficient factorization of recognition/evidence work, not universal whole-service necessity. The different necessary-use proposals are computed and compared as observations, including their failures in §8.

The labels are actual specifications of the generated methods, not an unrelated archive. Their cost includes the entire address dictionary and every support and head entry; no compression-optimality claim is being made. The graph does not encode the current unknown runtime store. Publishing that store would change the before-selection task in §7.

A single decoder performs every required query:

1. Read all labeled rules to reconstruct \(\mathcal M_T\).
2. Implement each inspection call against the supplied store handle, returning precisely its allowed report and evidence references.
3. Check that a selected ticket uses references already supplied or retrieved, then return its head reference, receipt, and the updated handle.
4. Interpret the supplied mastery set through the declared exported-port rule; identical finder interfaces can be reused.
5. Simulate any finite sequence of calls, retaining its routine/nonroutine phase record.
6. For an analysis query specifying a hypothetical boundary \((K,J_0)\), compute materialization, the reference set (24), or either family of minimal covers. Equivalently, enumerate these finite profile tables as functions of the boundary.

The analyst's specification of a hypothetical hidden state is not supplied as a free observation to the runtime recognizer. Its routine implementations retain the access restrictions of §§6–7. The decoder marks any additional raw evidence lookup as nonroutine unless an available capability implements it.

Theorem 1 proves that the labeled local rules recover \(C_T\), so no original displayed clause list is needed. To compute reference coverage with finder vertices present, let \(\mathcal R_L\) be the supports of all exported finders and let \(\mathcal A_L\) be the exported application schemata. Put \(V=C_{\mathcal A_L}(K)\) and return

\[
J_0\ \cup\
\bigcup_{\substack{S\in\mathcal R_L\\S\subseteq V}}S
\ \cup\
\{a_m:m\in\mathcal A_L,\ S_m\subseteq V\}.
\]

The same scan proof establishes this decoder. If the graph uses orbit or bundle vertices, its labels must additionally provide the member-reference map and the capabilities exported by mastery of each vertex. Their cover families must be recomputed from those exports; Theorem 5 cannot simply be reused.

### 9.3 Why the criterion covers the entire stated work model

Treat the phase interface as a finite deterministic interaction machine. Its state records \((K,J)\), with \(J\subseteq K\) the references actually supplied or obtained. Inspection exposes its specified references and adds them to \(J\); application requires the matching references in \(J\), then updates both sets. Public fact addresses alone cannot be forged into evidence tickets.

Inspection returns all tickets requested by its interface; choosing a ticket is an explicit input. Thus the mathematics does not secretly choose a branch for the user. The initial public information does not include the hidden membership bits of \(K\). For a fixed source and mastery library, the states \((K,J)\), method/phase addresses, reports, and receipts are finite. Internal proof-term identity and arbitrary memory addresses are outside this model.

Two such interpreted machines are equivalent when, at corresponding states:

- their immediate reports agree;
- every corresponding call is valid in both or neither;
- each valid call returns corresponding answers and routine-status information;
- the successor states are again equivalent.

This is the greatest relation satisfying those conditions.

**Theorem 6 — complete contextual criterion.** On this finite deterministic interface, the relation just defined is equivalent to agreement under every finite adaptive client program built from the declared calls and reports.

**Proof.** Preservation of every finite client follows by induction on its next call and returned report. For the converse, start by separating states with different immediate observations, then repeatedly separate pairs whose corresponding call outputs differ or whose successors were previously separated. There are finitely many state pairs, so refinement terminates. A separation at round zero has an immediate observation witness. A separation at a later round has a witness consisting of the distinguishing first call followed by a previously obtained finite witness. The final relation satisfies the displayed conditions. Hence any inequivalent pair has a finite client that distinguishes it. \(\square\)

The construction in §9.2 preserves the machine exactly, so it satisfies this sufficient criterion. It therefore preserves all six classes of observations, every finite optional interaction, and every work comparison defined from their phase traces.

This is stronger than checking one necessary legality distinction. It is a sufficiency theorem for the declared method/work class. It does not establish faithfulness for unmodeled proof identities, unbounded search procedures, syntax-sensitive tasks, or another account of routine capabilities.

### 9.4 Covariance of the work profiles

The isomorphism \(\rho\) of Theorem 2 also transports mastery libraries and located references. Induction on routine applications gives

\[
\rho[C_L(K)]=C_{\rho L}(\rho K).
\]

Substitution in (24) gives the same equality for obtained-reference sets, with \(J_0\) carried to \(\rho J_0\). Consequently \(\rho\) carries every sufficient library and every minimal cover bijectively to its counterpart. Indispensability, marginal contribution, the cycle obstruction, and the finder-factor graph all transport.

The automorphism groups are conjugate under \(\rho\), so the orbit-coverage account transports as well. Every call and report of a client program is translated at its typed address. Thus the distinctions used for B2 and the sufficient B3 criterion respect the same mathematical correspondences as the theory-derived moves.

## 10. Competing constructions and the exact handoff

### 10.1 Other bases are mathematically available

The complete minimal-support family supplies direct derived rules. A different account can use a smaller generating basis. The theory determines all admissible inclusion-minimal bases:

\[
\mathcal B_T
=\min_{\subseteq}
\{B\subseteq\mathcal M_T:C_B(K)=C_T(K)
\text{ for all }K\subseteq A\}.
\tag{23}
\]

They are finite, nonempty as a family, and effectively enumerable. Every basis generates the same consequences. Their direct rule inventories and their expanded application protocols can differ. An isomorphism (7) carries the entire family bijectively; it need not distinguish one member.

Thus the complete-family account and a basis account are competing theory-derived constructions. The shallow-graph theorem applies to the former's individual-move mastery units. It is not a proof that a basis account cannot produce longer dependency chains.

To prefer a selected basis as skill units, B1 needs a criterion connecting those units to the work its mastery makes routine. A proof that all bases generate the same consequences does not supply equality of their recognition, execution, or routine-coverage profiles.

### 10.2 A complete algorithm and a routine submethod answer different questions

The construction produces terminating algorithms for the finite class. Computational completeness is proved. The eligibility criterion and the exported routine interfaces are separately stated.

In particular:

- Generating a theorem certificate in preprocessing does not assert that every larger runtime search is a single skill.
- A fixed local schema can advance a proof without selecting the eventual strategy.
- A target opportunity coordinator is a precisely defined composed task. Once its required recognizers and controller are routine, its covered work is routine; that fact does not require a new vertex for an unaccounted act of coordination.
- Giving the coordinator, a generic rule interpreter, or a parameterized evidence finder its own vertex is a different proposed unit. Its mastery must explicitly supply that procedure, including the relevant recognition and adaptation work.

The current analysis decides the coverage consequences of those alternatives. It does not use a generic theorem-only impossibility claim to exclude them.

### 10.3 Decisions for the revised A1 and A2

| Requirement | Result |
| --- | --- |
| Derive candidate moves from theories | Theorem 1 supplies the complete essential one-conclusion family; §3 derives the same input structure from finite algebras. |
| Explain what is supplied before selection | §4 specifies store handles, support reports, missing evidence, preparation, and ticket execution. |
| Handle choices and theory relationships | All supports, preparation routes, bases, and translation realizations are retained; invariants and choice-dependent data are stated. |
| Compare the issued B1 equalities | Both are discrete on the complete local family; common finder stages have a proved contextual identification. |
| Explain a shared vertex's mastery meaning | §§6.3 and 7.4 specify the callable routine and distinguish conjunctive mastery from a justified parameterized orbit service. |
| Decide work covered by prerequisites | Theorem 3 decides before-selection discovery; (16) computes the competing symmetry-aware answer; (18)–(22) decide preparation coverage. |
| Explain the insufficiency of a necessary-only DAG | Theorem 4 gives the exact AND condition; Theorem 5 concerns materialization only; (26) exhibits a cycle when reference-location work is included. |
| Establish complete-graph recovery | §9 gives the graph data, one decoder, and a complete finite adaptive-context criterion. |
| Locate conditional premises | The local eligibility criterion, exported phases, allowed routine control/adapters, and task boundary are explicit. No empirical learning model is invoked. |

The finite constructions resolve A1 on their stated classes. A2 now has concrete B1/B2 decisions about recognition, evidence finding, execution, optional choices, and prerequisite coverage, together with a sufficient faithfulness theorem for that model.

The remaining extension to other mathematical subjects is a scope obligation, not supplied by this finite theorem. The current results do not claim to finish the charter's global skill-selection or optimality problem.


## 11. Reproducible verification and current sources

### Executable checks

The three complete programs use only the Python standard library and run independently under Python 3.10 or newer:

- [verify_theory_moves.py](https://chatgpt.com/library?file_id=libfile_fde3_f-ac24169d4c9c8191b75f99d875ddc7c5_0229381dbd588191a49f76569cbe5ff1&account_id=personal) generates the candidate family from theories and checks its completeness, recovery, and invariance. It also implements the finite-algebra construction.
- [verify_work_coverage.py](https://chatgpt.com/library?file_id=libfile_fde3_f-005accc804308191bfc526c8a1ac93b3_0229381dbd588191a49f76569cbe5ff1&account_id=personal) checks discovery before selection, common finder interfaces, and both the named-port and automorphism-adapter accounts.
- [verify_preparation_profiles.py](https://chatgpt.com/library?file_id=libfile_fde3_f-043a62df313c81919153397215141fd8_0229381dbd588191a49f76569cbe5ff1&account_id=personal) checks materialization, actual reference retrieval, all minimal covers, contribution criteria, and the contrasting necessary-use graphs.

Each completed successfully. Selected reproducible counts are:

| Verification | Count |
| --- | ---: |
| Horn presentations on zero through three judgments | 4,115 |
| Distinct closure operators, independently cross-checked by closed-set families | 71 |
| Generated canonical local schemata across those operators | 147 |
| Redundant-clause additions checked | 18,444 |
| Redundant-clause deletions checked | 18,444 |
| Evidence sets in the exhaustive one-variable finite-algebra case | 65,536 |
| Single-head support antichains on zero through four inputs | 199 |
| Named and symmetry-aware routine-library subsets checked | 1,511 each |
| Verified source automorphisms | 795 |
| Finder-transport equations checked | 31,917 |
| Materialization target/boundary profiles | 1,138 |
| Located-reference target/boundary profiles | 3,801 |
| Joint inspection/application confluence checks | 11,098 |
| Cases with materialization success but missing references | 2,453 |
| Directed incidences of two-cycles in reference necessity | 374 |

The finite checks corroborate the proofs; they do not replace them. In particular, the three-variable algebra check verifies the stated cancellation and evaluation cases without claiming to enumerate all evidence subsets of its 256-address interface.

### Sources in force for this assignment

All the following were read at commit 017f2a6ddf1c49223521f23d94370f90496c4f98:

- [A1: mathematical moves supplied by a theory](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/open/A1-source-equivalence.md).
- [A2: distinctions required for skills and prerequisites](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/open/A2-required-distinctions.md).
- [B1: skills and their equality](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/open/B1-skills.md).
- [B2: prerequisite work](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/open/B2-prerequisites.md).
- [B3: complete-graph recovery](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/open/B3-graph-recovery.md).
- [Research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/charter.md).
- [Review of the third response](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/017f2a6ddf1c49223521f23d94370f90496c4f98/docs/research/responses/A1-A2-heuristic-review.md).

The earlier coverage analysis supplied task motivation. The mathematical claims here are proved from the stated sources and definitions; no curriculum label is treated as a prerequisite axiom.


