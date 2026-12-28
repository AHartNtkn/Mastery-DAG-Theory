# Resolution of A1 and A2

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Result and scope

The two requests admit a complete mathematical resolution, but they do not imply a unique choice of mathematical input equality or a unique family of observations.

The resolution consists of four results:

1. **Source equality is relative to a specified recovery requirement and specified translations.** Equality of theorem sets, equality of consequence relations, and isomorphism of primitive calculi answer different recovery requirements. Explicit examples separate them.
2. **Required contextual distinctions have an exact characterization.** Once the operations that an encoding must support and the outputs that it must recover are stated, two expressions must be distinguished by every adequate compositional encoding exactly when a permitted context followed by a required output separates them.
3. **The remaining freedom is classified.** For a fixed partial algebra, the possible contextual equivalences are precisely its strong congruences; invariance further requires these congruences to transport along the permitted renamings. Mandatory visibility of undefined substitution gives a precise strongest guarantee common to all additional observation choices.
4. **Preservation and computation are different requirements.** There is an exact factorization test for a proposed graph and decoder. Finite instances with suitable effective access are solvable by a terminating algorithm. General effective calculi do not admit a total theorem decoder or a general procedure deciding their observational equality.

No mathematical subject is selected here. The constructions apply to the supplied subject through its stated syntax, operations, judgments, and translations. Choices not forced by A1–A2 are characterized rather than silently fixed.

The proofs below are self-contained. References [1]–[3] identify the background on change of logical language, contextual observation, and undecidability; they are not substitutes for the proofs.

## 1. Source data and access

### 1.1 A class of sources that does not select a mathematical subject

Let \(\mathfrak L\) be any specified class of logical frameworks. Each framework supplies:

- Signatures \(\Sigma\), and sentences \(\operatorname{Sen}(\Sigma)\).
- A consequence relation, or an extensive, monotone, idempotent closure operation \(\operatorname{Cn}_\Sigma\).
- The permitted signature translations and their action on sentences.
- When calculus structure is supplied: primitive-rule records, premise lists, conclusions, proof records, and proof-checking relations.
- When contextual questions are supplied: sorts \(s\), sets \(A_s\) of typed expressions or specified semantic values, and their permitted operations.

The distinction between expressions and semantic values must be explicit. For expressions, equality can mean literal syntax, syntax modulo bound-variable renaming, or a supplied proof equation. For semantic values, equality is the stated equality in the specified interpretation. These equalities cannot be exchanged without changing the source.

A single presentation \(P\) specifies its framework, signature, axioms or rules, and any further data actually supplied. For a theory supplied by a deductive closure operation, set

\[
\operatorname{Th}(P)=\operatorname{Cn}_{\Sigma_P}(\operatorname{Ax}_P).
\]

For a calculus supplied by a proof relation, set

\[
\operatorname{Th}(P)=
\{\varphi:\exists d\ \operatorname{Prf}_P(d,\varphi)\}.
\]

If both descriptions are supplied, require their agreement or retain them as two different judgments. The proof-based definition means existence of a derivation. Neither definition means truth in an unspecified intended model.

The general source class used here consists of all set-sized such presentations and all set-sized diagrams of them. The contextual algebra theorem in Section 5 assumes finitary operations. Its more general context-stability statement needs only an explicitly supplied family of contexts with identity and composition. Sources requiring another syntax or another kind of operation can use that statement without being silently replaced by a finitary calculus.

Every set or quotient construction below is applied to an arbitrary set-sized family of admitted sources. The overall result is a schema uniform in that family; it does not assert that the class of all set-sized presentations is itself a set.

This is an interface specification, not a choice of arithmetic, geometry, topology, or another subject. Working with signatures and coherent sentence translations independently of a particular logic is also the purpose of the institution framework [1].

### 1.2 Related theories are supplied as a diagram

A collection of related theories is specified by

\[
F:I\longrightarrow\mathcal C.
\]

Here \(I\) specifies theory positions, directed relationships, and any prescribed equations between paths. The category \(\mathcal C\) specifies the theory presentations and the admitted translations. For each position \(i\), the input supplies \(F(i)\); for each generating arrow \(a:i\to j\), it supplies \(F(a)\). Marked positions, arrows, and interfaces belong to the source when their roles must be retained.

For a finite input, \(I\) can be given by a finite directed graph and a list of path equations. The category it presents can still have infinitely many paths. Checking a displayed finite record is different from deciding every equality in that presented category.

No acyclicity assumption is imposed on \(I\). The requested output is called a DAG; the input relationships need not form a DAG.

### 1.3 Effective input is a further hypothesis

Define the effective subclass by the following access conditions:

1. The presentation has a finite description.
2. Questions, expressions, and proof candidates have effective addresses.
3. The syntactic checks claimed to be decidable have terminating algorithms.
4. Finite derivation certificates can be checked by a terminating algorithm.

A recursively enumerable derivation relation can be placed in this form by using a finite accepting computation as part of the certificate. Each finite computation trace can be checked step by step. This does not provide a decision procedure for whether any accepting certificate exists.

A finite program describing a relation is not an explicit finite table of that relation. If an input gives a program, its access guarantees must say whether it enumerates successes, decides membership, or returns an explicit undefined result. These provide different information.

For a source outside the effective subclass, the mathematical results below still apply, but access must be stated as explicit data, mathematical functions, or specified oracles. No algorithm is inferred from the existence of a set.

There cannot be finite descriptions for every arbitrary theory. For independent sentence names \(p_0,p_1,\ldots\), every subset \(X\subseteq\mathbb N\) determines the axiom set \(\{p_n:n\in X\}\), whereas the set of finite strings is countable. Thus admitting arbitrary axiom sets and requiring a finite effective input are different scope choices.

## 2. Permitted translations and input equalities

### 2.1 Directional preservation is not input equality

A theorem-preserving translation \(\tau:P\to P'\) satisfies

\[
P\vdash\varphi\ \Longrightarrow\ P'\vdash\tau\varphi.
\]

It need not reflect theoremhood. Consequently it need not preserve Boolean answers to theorem queries: an unprovable sentence can translate to a provable sentence.

A translation used to identify inputs must have the inverse or reflection properties required by the selected recovery requirement. Three relevant cases are:

| Translation policy | Required data |
|---|---|
| Literal change of notation | Bijections of sorts and symbols, with the induced maps on syntax; for primitive-calculus recovery, a bijection of primitive-rule records as well |
| Change of definition | Compositional translations, possibly sending one symbol to an expression, with inverse laws modulo an explicitly stated equality |
| Directional relationship between theories | A specified interpretation, embedding, inclusion, or other map, with its stated preservation properties; this need not identify the two sources |

The equality used in inverse laws can be literal syntax, provable equivalence of formulas, an explicitly specified equality of proofs, or another declared equality. Merely having translations in both directions does not establish that their composites act as identities at any of these levels.

For example, adjoining a new predicate \(q\) with the explicit definition \(q\leftrightarrow p\) can be erased by translating \(q\) back to \(p\). This is not a bijective renaming of the enlarged signature. Whether it counts as the same input depends on whether these definitional translations and their provable inverse laws are admitted.

### 2.2 Theorem equality is forced by exactly the theorem-query requirement

In a common logic over a fixed, addressed signature, define

\[
P\equiv_{\rm th}P'
\quad\Longleftrightarrow\quad
\operatorname{Th}(P)=\operatorname{Th}(P').
\]

**Proposition 1.** If the required data are exactly the answers to every closed theorem query, then \(\equiv_{\rm th}\) is the unique coarsest equality that preserves those data.

**Proof.** If the theorem sets agree, every membership answer agrees. If they differ, some sentence belongs to exactly one of them, and its theorem query separates the sources. Therefore any equality preserving all these answers refines \(\equiv_{\rm th}\). ∎

With a permitted signature renaming \(\rho\), the comparison is instead

\[
P\vdash\varphi
\quad\Longleftrightarrow\quad
P'\vdash\rho\varphi.
\]

The actual map \(\rho\) must be retained as the witness for transporting question addresses. The assertion that some renaming exists does not specify the translation of a particular question.

### 2.3 Primitive-calculus equality answers a different requirement

If primitive proof methods are part of the data to be recovered, use isomorphism of the supplied primitive calculus. Such an isomorphism preserves sorts, symbol arities, variable binding, rule names when marked, primitive-rule records, axiom status, side conditions, the admissibility of rule instances, and the specified incidence between each rule and its premises and conclusion. If premise order or multiplicity is relevant, preserve it.

**Proposition 2.** Primitive-calculus isomorphism preserves theoremhood after sentence translation. Its converse fails.

**Proof.** Translate each derivation recursively, using the transported primitive rule at each step.

For failure of the converse, take judgments \(p,q,r\) and rules

\[
\frac{}{p},
\qquad
\frac p q,
\qquad
\frac q r.
\]

Adjoin a fourth primitive rule \(p/r\). Each use of the new rule expands to two old rule applications. Both calculi prove exactly \(p,q,r\). They have respectively three and four primitive-rule records, so no bijection of those records exists. ∎

This also separates theoremhood from primitive-rule count and shortest proof length. The shortest derivation of \(r\) from assumption \(p\) uses two rule applications before the extension and one afterward.

If proof records themselves must be retained, the new macro creates additional proof trees. Identifying a macro proof with its expansion requires an explicit proof equation. Equal theorem sets do not supply that equation.

### 2.4 Closed theorems and inference from assumptions

There are two cases.

**Proposition 3.** In one fixed logic with closure operation \(\operatorname{Cn}\),

\[
\operatorname{Cn}(T)=\operatorname{Cn}(U)
\Longrightarrow
\operatorname{Cn}(T\cup\Gamma)
=\operatorname{Cn}(U\cup\Gamma)
\]

for every set of additional assumptions \(\Gamma\).

**Proof.** Both \(T\) and \(\Gamma\) are subsets of \(\operatorname{Cn}(U\cup\Gamma)\). Monotonicity and idempotence give the first inclusion between the displayed closures. Exchange \(T\) and \(U\) for the other. ∎

For calculi with different inference rules, equality of closed theorem sets need not imply equality of consequence from assumptions. A calculus on \(p,q\) with no axioms and no inference rules, and the calculus obtained by adjoining \(p/q\), both have no closed theorems. Only the latter derives \(q\) from assumption \(p\).

Therefore, when assumption-dependent inference is required independently of a fixed closure operation, the questions must be

\[
(\Gamma,\varphi)\longmapsto[\Gamma\vdash_P\varphi].
\]

The corresponding source equality is equality of this consequence relation after the permitted translation. A rule derived uniformly from its premises preserves this stronger relation when adjoined. Preservation of closed theorems alone does not establish that fact.

### 2.5 Equality of related collections

For strict diagrams \(F:I\to\mathcal C\) and \(F':I'\to\mathcal C\), an equality witness consists of an allowed index isomorphism \(u:I\cong I'\) and theory isomorphisms \(\eta_i\) such that

\[
\eta_j\circ F(a)=F'(u(a))\circ\eta_i
\]

for every generating arrow \(a:i\to j\).

If index positions are externally fixed, require \(u\) to fix them. If theory translations are compared modulo a declared equivalence, impose this equation in that specified quotient, or supply the corresponding coherent equality witnesses. The level of equality cannot be left implicit.

**Proposition 4.** Nodewise equality of theories does not determine equality of their supplied relationships.

**Proof.** Use two positions with the same primitive calculus on \(p,q\), both judgments axioms. Let \(\sigma\) interchange \(p,q\). Give the two positions two parallel arrows. Compare the arrow pair \((\mathrm{id},\mathrm{id})\) with \((\mathrm{id},\sigma)\).

Naturality for the first arrow would require \(\eta_1=\eta_0\), while naturality for the second would require \(\eta_1=\sigma\eta_0\). Since \(\eta_0\) is surjective, this would force \(\sigma=\mathrm{id}\), which is false. ∎

This example uses equality of the sentence translations themselves. If a different policy identifies those arrows, it has explicitly discarded that relationship distinction.

Consequently, local theorem queries are incomplete for a recovery requirement that also retains the translated sentences or the diagram's incidence and path equations. Those require addressed queries about the supplied arrows and equations, or direct recovery of those records.

Taking a union of the axiom sets is also an additional operation, not an equality of collections. For example, in classical logic the union of the theories with axioms \(p\) and \(\neg p\) proves every sentence, while their separate theorem sets do not.

### 2.6 Exact statement of the freedom in A1

The preceding equalities are determined by different recovery requirements:

| Required mathematical data | Equality justified by those data |
|---|---|
| All closed theorem answers | Equality of theorem sets after question transport |
| All consequence answers | Equality of the consequence relation after transport |
| Primitive syntax and rule incidence | Isomorphism of that supplied structure |
| Proof records modulo specified equations | Isomorphism/equivalence of the specified proof structure |
| A collection together with its maps | Equality of the corresponding diagram, at the chosen level |

For an arbitrary further requirement, let \(H(P)\) denote exactly the mathematical data to be recovered. Its corresponding equality is \(H(P)\cong H(P')\), where the allowed isomorphisms and their address transport are specified. This is a classification schema, not an assertion that every such requirement was requested.

Renaming invariance alone cannot select one row: Propositions 1–2 provide two renaming-invariant choices that disagree on a concrete finite pair. Section 7 states exactly how a proposed input equality must be compatible with the observation requirement.

## 3. Deriving observations from independent recovery requirements

### 3.1 What must be declared independently

For the contextual candidate, the necessary independent requirements are:

1. **Supported constructions.** Which typed source operations must be executable on encoded expressions?
2. **Available arguments.** Which expressions or parameter values may be supplied to those operations, and how are they addressed?
3. **Required outputs.** Which specified judgments or values must the decoder return on a completed expression?
4. **Partiality.** Does undefined substitution have to be distinguishable from every defined result? A2 explicitly requires this.
5. **Minimality, if intended.** Must every distinction retained by the interpretation be necessary for these constructions and outputs?

These statements do not mention a desired equivalence relation. For example, “return the truth value of every theorem query” or “return the result of each named Boolean judgment after every supported construction” states a task independently of which expressions should be merged.

The source operations alone do not imply that their results must be read in any particular way. Likewise, merely supplying operations does not require the graph to implement them. Contextual closure follows when compositional execution of those operations is demanded.

### 3.2 Typed contexts and parameters

For each sort \(s\), let \(A_s\) be the specified set of expressions or values. An operation has finite arity

\[
f:A_{s_1}\times\cdots\times A_{s_n}\rightharpoonup A_t.
\]

A basic context fixes all but one of its arguments:

\[
x\longmapsto f(a_1,\ldots,a_{i-1},x,a_{i+1},\ldots,a_n).
\]

The fixed arguments must be permitted, addressed expressions or values of permitted closed terms. The identity context is \(x\mapsto x\). General one-hole contexts are generated by well-typed composition of basic contexts.

For binding syntax, include the variable environment in the sort and use the supplied capture-avoiding substitution. This prevents a free variable from being silently captured when the hole is filled.

When every expression can be supplied as a fixed argument, the construction yields the algebra congruence theorem below. When arguments are restricted, it yields exactly stability under the permitted contexts. It need not yield congruence for every tuple of arbitrary semantic values.

For example, if no values are nameable and the only nonidentity operation is binary, there may be no closed one-hole context applying that operation. One cannot infer arbitrary-argument substitutability from tests that cannot construct those arguments.

### 3.3 Strict treatment of undefined substitution

Adjoin a distinct tag \(\bot_s\) to each sort:

\[
A_s^\bot=A_s\sqcup\{\bot_s\}.
\]

Lift every partial operation to a total operation on these extended sets. It returns \(\bot_t\) if any required argument is \(\bot\), or if the original operation is undefined on the given defined arguments. Otherwise it returns the original result.

The tag denotes failure of the specified partial operation. It does not mean “false,” “unprovable,” or “not yet known.”

This does not assume that every programming language evaluates arguments strictly. For a language with nonstrict evaluation, its syntactic construction operations act on syntax; a divergent program still has defined syntax. Evaluation behavior belongs in the specified semantic operations or readouts. Use the actual source operations rather than replacing their behavior by an assumed evaluation discipline.

For every sort include the definedness readout

\[
\operatorname{def}_s(\bot_s)=0,\qquad
\operatorname{def}_s(a)=1\quad(a\in A_s).
\]

A required judgment or readout \(j:A_t\to B_j\) lifts to

\[
j^\bot(\bot_t)=\mathsf{undefined},\qquad
j^\bot(a)=\mathsf{value}(j(a)).
\]

The two answer forms are distinct, including when \(B_j\) is a singleton. A sort with no other required readout still has definedness. This is needed for domain preservation.

### 3.4 The generated observations

At each sort \(t\), let

\[
\mathcal R_t=\{\operatorname{def}_t\}
\ \cup\
\{j^\bot:j:A_t\to B_j\text{ is a required ordinary readout}\}.
\]

Every \(r\in\mathcal R_t\) is already a function on \(A_t^\bot\); definedness is not lifted a second time. For a context \(C:s\to t\), define

\[
o_{C,r}(a)=r(C^\bot(a)).
\]

Definedness readouts are included. Let \(\mathcal O_s\) be exactly these observations, with the specified parameters.

This family is generated from the independent requirements:

- the identity context reads the required outputs directly;
- support for one more construction allows its basic context to precede a readout;
- repeated composition generates every permitted finite construction sequence.

Any task family that supports those constructions and outputs must preserve every \(o_{C,r}\). Conversely, every \(o_{C,r}\) is the answer to such a supported task. An arbitrary extra predicate is not admitted merely because it is invariant under renaming.

Pure postprocessing of finitely many obtained answers introduces no new distinctions. If all individual answers agree on two expressions, every function of those answers agrees as well. The same applies to a terminating adaptive procedure whose next context is determined by previous answers: equal histories force equal next questions and equal final outputs.

## 4. Contextual equivalence: exact necessity and sufficiency

Define, for \(a,b\in A_s\),

\[
a\approx_s b
\quad\Longleftrightarrow\quad
\forall C:s\to t\ \forall r\in\mathcal R_t,\quad
o_{C,r}(a)=o_{C,r}(b).
\tag{1}
\]

This equality is between expressions or values in one specified source. It is not yet equality of two theory presentations. Sections 6–7 connect the two.

### 4.1 Stability under contexts

**Theorem 5.** Equation (1) defines the greatest equivalence that is stable under the permitted contexts and preserves the required readouts, including undefined substitution.

**Proof.**

Each observation has an equality kernel; their intersection is an equivalence.

Suppose \(a\approx b\), and apply a permitted context \(D\). The observation \(\operatorname{def}\circ D^\bot\) shows that \(D(a)\) and \(D(b)\) are either both defined or both undefined. If both are defined, then for every further context \(C\) and lifted readout \(r\),

\[
r(C^\bot(D(a)))
=r((C\circ D)^\bot(a))
=r((C\circ D)^\bot(b))
=r(C^\bot(D(b))).
\]

Thus their results are equivalent.

Now let \(R\) be any context-stable equivalence preserving the readouts and undefined outcomes. If \(aRb\), stability gives equivalent results after every context, or undefined results on both sides. Readout preservation then gives equality of every \(o_{C,r}\), so \(R\subseteq\approx\). ∎

When every required fixed argument is available, replacing the arguments of an \(n\)-ary operation one at a time proves the stronger algebraic statement:

\[
a_i\approx b_i\ \text{for all }i
\Longrightarrow
\begin{cases}
f(\vec a)\downarrow\iff f(\vec b)\downarrow,\\
f(\vec a)\approx f(\vec b)\quad\text{when defined}.
\end{cases}
\tag{2}
\]

An equivalence satisfying (2) is called a **strong congruence** here. The word “strong” records reflection as well as preservation of definedness. Ordinary preservation of defined results is insufficient.

### 4.2 What “adequate” means without assuming the answer

An adequate compositional encoding has maps

\[
h_s:A_s\longrightarrow B_s
\]

and corresponding operations on the encoded values such that:

- the encoded operation is defined exactly when the source operation is defined;
- whenever defined,
  \[
  h_t(f(\vec a))=\bar f(h_{s_1}(a_1),\ldots,h_{s_n}(a_n));
  \]
- each required readout is recovered:
  \[
  \bar j(h_t(a))=j(a).
  \]

These requirements concern the operations and outputs, not a preselected equivalence. Restrict to the image of \(h\), since unused encoded values do not affect recovery.

Here the encoded values may range over arbitrary mathematical sets. The theorem below characterizes required distinctions for that class of encodings. Restricting to finite DAGs or effective encodings requires separately establishing realizability in that restricted class; a universal statement over a class with no adequate encoding would otherwise be vacuous.

**Theorem 6 — exact required distinctions.** Under the all-arguments hypothesis, the following are equivalent for \(a,b\) of one sort:

1. Some permitted context and required readout give different answers on \(a,b\).
2. Every adequate compositional encoding assigns different encoded values to \(a,b\).

**Proof of 1 implies 2.** If \(h(a)=h(b)\), compositionality makes their encoded results equal after every context. Exact output recovery then makes every readout equal, contradicting the separating task.

**Proof of 2 implies 1.** Form the quotient sets \(A_s/{\approx_s}\). Equation (2) defines their partial operations without dependence on representatives. Identity contexts imply that every primitive readout is constant on each equivalence class, so the readouts descend as well. The quotient map is therefore adequate. If no task separates \(a,b\), it maps them to the same class, contradicting 2. ∎

For restricted context families, use a quotient with the permitted unary context actions; the same proof establishes the corresponding statement. It does not assert extra operations on arbitrary tuples.

This proves both directions requested in A2: every unavoidable distinction has a separating observation, and every admitted separation is necessary for an independently demanded task.

### 4.3 The exact role of minimality

Correctness alone does not force an encoding to merge every observationally equivalent pair. An injective encoding can retain extra distinctions.

**Theorem 7 — minimality by factorization.** Under the all-arguments hypothesis, every adequate encoding \(h\) has a unique surjective map

\[
\pi:\operatorname{im}(h)\longrightarrow A/{\approx},
\qquad
\pi(h(a))=[a]_\approx,
\]

preserving the specified operations and readouts.

**Proof.** Theorem 6 implies that \(h(a)=h(b)\) entails \(a\approx b\), so the map is well-defined. It is surjective because every class has a representative. The operation and readout laws follow from those of \(h\) and the quotient. Its value on every element of \(\operatorname{im}(h)\) is forced by the displayed formula. ∎

Thus the independent requirement “discard every distinction unnecessary for the required tasks” selects the quotient uniquely up to an isomorphism commuting with the source map. Its equivalence is \(\approx\).

Without minimality, and still under the all-arguments hypothesis, the possible kernels of adequate compositional quotient maps are exactly the strong congruences \(R\subseteq\approx\). Each such quotient is adequate, and every adequate map has such a kernel. For restricted contexts, the corresponding statements concern preservation of the permitted unary context actions instead of all multiargument operations.

Different indexed families of tests can induce the same equivalence. Reindexing tests or adjoining redundant tests leaves the quotient unchanged. The minimality result determines the equivalence and quotient, not a unique syntactic list of observations.

This is minimality of mathematical information under factorization. It is not a claim about minimum DAG vertex count, minimum label length, or computational efficiency.

## 5. What operations and invariance leave free

### 5.1 The exact common guarantee

With no required outputs beyond definedness, write

\[
a\approx_{\rm def}b
\quad\Longleftrightarrow\quad
\forall C,\quad C(a)\downarrow\iff C(b)\downarrow.
\tag{3}
\]

**Theorem 8.** If undefined substitution must be observable, then the distinctions in (3) are exactly the distinctions common to every permissible choice of additional readouts.

**Proof.** Every such readout family includes definedness, so its contextual equivalence refines \(\approx_{\rm def}\). Conversely, definedness alone is an admissible choice and, by definition, distinguishes no additional pairs. ∎

If all operations are total, every permitted context is total. Consequently \(\approx_{\rm def}\) identifies every pair of expressions of the same sort. Types remain distinguished because comparison is sort-indexed.

For a partial example, take \(A=\{0,1,2\}\) and

\[
f(0)=0,\qquad f(1)=0,\qquad f(2)\text{ undefined}.
\]

Definedness after \(f\) separates \(2\) from \(0,1\). No composition of \(f\) separates \(0\) from \(1\). Thus the classes are exactly \(\{0,1\}\) and \(\{2\}\).

### 5.2 All possible contextual equalities

**Theorem 9.** For a fixed partial algebra with all arguments available and with mandatory visibility of undefinedness, the contextual equivalences obtainable by varying the mathematical readouts are exactly the strong congruences.

**Proof.** Theorem 5 gives a strong congruence from each readout family.

Conversely, let \(R\) be any strong congruence. For every \(R\)-class \(K\subseteq A_s\), take the Boolean readout

\[
j_K(a)=[a\in K].
\]

If \(aRb\), all contexts preserve \(R\) and definedness, so none of these readouts separates them. If \(a\) and \(b\) are not \(R\)-equivalent, the identity context and \(j_{[a]_R}\) separate them. The resulting contextual equivalence is exactly \(R\). ∎

These are mathematical observers; they need not be computable or expressible in an independently restricted observation language. If observers must belong to a fixed language, only the congruences realized by that language qualify. This restriction is another explicit source/recovery condition.

Every strong congruence satisfies

\[
\Delta\subseteq R\subseteq\approx_{\rm def},
\]

where \(\Delta\) is equality in the specified set \(A_s\). This is literal syntax equality only when \(A_s\) was defined using literal syntax. Not every equivalence between these bounds is a strong congruence.

Renaming invariance restricts this classification to families \(R_P\) satisfying

\[
a\,R_P\,b
\quad\Longleftrightarrow\quad
\rho(a)\,R_{P'}\,\rho(b)
\]

for each permitted renaming \(\rho:P\cong P'\). In particular, a choice made from an unmarked source must be preserved by all of its permitted automorphisms. An arbitrary congruence of one presentation need not satisfy that condition.

For a compatible family, the construction with class-membership readouts is invariant: transport \(j_K\) to \(j_{\rho(K)}\). The indexed family of tests is invariant; individual parameterized tests need not be fixed pointwise.

### 5.3 A concrete proof that uniqueness fails

Take a sort \(A=\{a,b\}\), a sort \(\mathsf{Bool}=\{0,1\}\), identities, and the total operation

\[
\mathsf{eq}:A\times A\longrightarrow\mathsf{Bool},
\qquad
\mathsf{eq}(x,y)=[x=y].
\]

Permit both elements of \(A\) as parameters.

- With definedness as the only readout, every operation and context is total, so \(a\approx b\).
- If Boolean values must be read exactly, the context \(\mathsf{eq}(-,a)\) returns \(1\) on \(a\) and \(0\) on \(b\), so they are distinguished.

Both policies are compositional and invariant under renaming: a permutation sends the parameter \(a\) to its image and preserves equality. They operate on the same supplied algebra.

A total equality operation therefore does not by itself force separation. Its true and false results must be observably distinct. Alternatively, a partial assertion operation defined exactly when its argument equals the supplied parameter gives the distinction through definedness.

The two policies satisfy different additional recovery requirements. Once exact Boolean output is required, the first policy ceases to be adequate. This identifies the formal choice that changes the answer.

### 5.4 Acyclicity does not select observations

A finite presentation can be stored as the finite label of a one-vertex DAG. With a fixed finite label alphabet, its bits can instead be stored along a finite directed path. Thus acyclicity alone does not force an answer to any theorem, proof, equality, or definedness question.

The interpretation of labels and edges and the decoder requirements must do that work. No particular educational interpretation of “mastery” is asserted by these two files.

## 6. Question addresses and change of language

### 6.1 An addressed observation interface

For each source \(P\), specify a question set \(Q_P\), answer sets \(B_{P,q}\), and mathematical answers

\[
\operatorname{ans}_P(q)\in B_{P,q}.
\]

Examples are:

| Requirement | Address | Answer |
|---|---|---|
| Closed theoremhood | Theory position \(i\), sentence code \(\varphi\) | \([P_i\vdash\varphi]\) |
| Consequence | \(i\), assumption codes \(\Gamma\), sentence code \(\varphi\) | \([\Gamma\vdash_{P_i}\varphi]\) |
| Contextual judgment | \(i\), expression code or reference \(e\), context code \(C\), readout key \(j\), parameter references | \(j^\bot(C^\bot(e))\) |
| Primitive calculus | A rule/symbol address, a requested field or incidence test | The supplied field value or truth value |
| Theory relationship | A generating-arrow/path address and a sentence address | The translated sentence at the declared equality level, or a specified comparison result |

Recovering a whole primitive structure also requires recovering its address domains, types, and incidence schema. It is not enough to answer questions only about records that a decoder is already given for free.

Let \(G(P)\) be the encoded data and \(\alpha_P(q)\) the corresponding graph query address. Exact recovery requires

\[
D(G(P),\alpha_P(q))=\operatorname{ans}_P(q),
\tag{4}
\]

with answer conversion included when encoded answers use different names.

Every source-dependent dictionary, parameter interpretation, or auxiliary program consulted by \(D\) or \(\alpha_P\) must be included in the encoded data or explicitly declared external access. A constant graph plus a free source-dependent theorem oracle does not meet a graph-only recovery requirement.

The expression reference in a contextual query selects the expression; it cannot covertly supply the entire source's answers. For comparing encodings of individual expressions, use the encoded expression reference and the context/readout address, without supplying the original expression as an alternative decoding channel.

### 6.2 Transport of questions and answers

A permitted equality witness \(\rho:P\to P'\) supplies question and answer transports

\[
\rho_Q:Q_P\longrightarrow Q_{P'},
\qquad
\rho_{B,q}:B_{P,q}\longrightarrow B_{P',\rho_Qq},
\]

with the applicable inverse laws and with identity/composition laws. It must satisfy

\[
\operatorname{ans}_{P'}(\rho_Qq)
=\rho_{B,q}(\operatorname{ans}_P(q)).
\tag{5}
\]

For literal renamings these transports are bijections. For translations inverse only modulo an explicitly specified equality, impose the corresponding laws on those specified quotients. Do not assume a bijection of raw syntax in that case.

For theorem questions, (5) is theorem preservation and reflection. The Boolean answer transport is the identity.

For contextual questions, the translation must act on sorts, operations, expressions, fixed arguments, contexts, and readout keys. In particular, if undefinedness is observable, it must satisfy

\[
f_P(\vec a)\downarrow
\iff
f_{P'}(\rho\vec a)\downarrow,
\]

and, when defined,

\[
\rho(f_P(\vec a))=f_{P'}(\rho\vec a).
\]

Readout answers must transport as in (5). Induction on context construction then proves

\[
\rho(C_P(a))=(\rho C)_{P'}(\rho a)
\]

with matching definedness, and hence proves (5) for every generated observation.

A one-way theorem translation or a map preserving only defined results does not establish these laws. If a translation creates extra target contexts, preservation of source tests alone also does not establish contextual equivalence in both directions. To use it as an equivalence, require the inverse/coverage laws for all tests at the declared level.

On the graph side, a corresponding interpretation isomorphism \(\gamma_\rho\) must transport query references so that

\[
\alpha_{P'}(\rho_Qq)=\gamma_{\rho,Q}(\alpha_P(q)).
\]

Decoding must commute with these query and answer transports. These laws express invariance of the interpretation; they do not require identical graph serializations.

### 6.3 Why identical raw question names are insufficient

In propositional logic, let \(P\) have axiom \(p\) and \(P'\) have axiom \(q\), with the renaming \(\rho\) interchanging \(p,q\). The sources agree after this renaming, but

\[
\operatorname{ans}_{P}(p)=1,
\qquad
\operatorname{ans}_{P'}(p)=0,
\qquad
\operatorname{ans}_{P'}(\rho p)=1.
\]

Comparing the same raw name across these sources would falsely report a preservation failure.

Nor can all names always be chosen invariantly. If a two-element source admits a transposition \(\sigma\), a labeling \(\ell\) into a label set fixed pointwise by the transposition would have to satisfy \(\ell(a)=\ell(\sigma a)=\ell(b)\). Such a labeling cannot be injective.

Use transported references and graph isomorphisms. Do not require a natural injective naming that is fixed pointwise under every source automorphism.

## 7. The common preservation test for rival graphs

### 7.1 Fixed addresses

First suppose every source uses the same question set \(Q\) and answer sets, and that the proposed input equality \(E\) fixes these addresses. This last hypothesis is essential.

Define

\[
P\,K\,P'
\quad\Longleftrightarrow\quad
\forall q\in Q,\ 
\operatorname{ans}_P(q)=\operatorname{ans}_{P'}(q).
\]

Let \(g(P)\) denote the graph's interpretation, with an explicitly stipulated equality. It can be an isomorphism class of addressed graphs or another explicitly declared semantic equality; it need not be literal equality of graph files. The theorem below determines when decoding is well-defined for that equality.

**Theorem 10 — preservation criterion.** An exact decoder on the image of \(g\) exists precisely when

\[
\ker(g)\subseteq K.
\]

Input invariance additionally requires

\[
E\subseteq\ker(g).
\]

Thus the combined criterion is

\[
\boxed{E\subseteq\ker(g)\subseteq K.}
\tag{6}
\]

**Proof.** If \(g(P)=g(P')\), a deterministic exact decoder must give the same answer to every common question, so \(P K P'\). Conversely, if this implication holds, define the answer at \(g(P)\) to be the answer at \(P\). It is independent of the chosen preimage. The first inclusion in (6) is exactly invariance under \(E\). ∎

At the unrestricted set-theoretic level, such an interpretation exists if and only if \(E\subseteq K\): when the inclusion holds, take \(g(P)=[P]_K\).

If every distinction retained by the interpretation must serve a required answer, require \(\ker(g)=K\). If the interpretation must also distinguish exactly the unequal inputs under \(E\), require \(\ker(g)=E\). Requiring both gives \(E=K\).

This proves existence of a mathematical quotient and decoder. It does not prove finite encodability or computability.

### 7.2 Varying addresses: the fully general factorization test

One must not apply (6) to raw source names when permitted renamings permute questions.

For a fixed answer set such as Boolean values, form the set of source–question pairs

\[
X^\bullet=\{(P,q):q\in Q_P\},
\qquad
b(P,q)=\operatorname{ans}_P(q).
\]

Let \(z(P,q)\) be the graph together with the encoded query address, compared modulo the stipulated equivalence of addressed graphs.

**Theorem 11.** An exact decoder on \(\operatorname{im}(z)\) exists if and only if

\[
\ker(z)\subseteq\ker(b).
\tag{7}
\]

If \(R^\bullet\) is the equivalence generated by
\((P,q)\mathrel{R^\bullet}(P',\rho_Qq)\) for permitted source equivalences, the addressed invariance requirement adds

\[
R^\bullet\subseteq\ker(z).
\]

**Proof.** The same well-definedness argument as in Theorem 10, now applied to source–question pairs. Equation (5) ensures that transported questions have the same Boolean answer. ∎

When answers have source-dependent names, apply the test after the specified answer transport, or use the corresponding equation in the indexed answer sets. The graph and address naturality laws of Section 6 remain required.

This formulation permits nontrivial automorphisms of the question set. It does not assume that every language can be naturally identified with a single rigid set of names.

### 7.3 Consequences for the candidate equalities

- If input equality identifies adjoining a derived rule, but a required query asks for primitive-rule count, invariance and exact recovery are incompatible. Proposition 2 supplies the contradiction.
- If input equality retains a theory diagram but the questions ask only for node-local theoremhood, those questions can fail to separate unequal inputs. Proposition 4 supplies the witness. Such queries can support exact theorem recovery, but cannot certify full diagram recovery.
- If all sentence-membership questions are required and the input equality is theorem equality with fixed addresses, then \(E=K\).
- If the required operations and outputs are those of Section 3, then the corresponding equality on marked expressions is exactly the contextual equality of Section 4 when minimality is required.

For two proposed graphs, the common preservation test is therefore their answer behavior under the same requirements and the same transport laws. Their topology alone is not that test. Equality of all required answers permits different graph serializations; a disagreement must identify an actual addressed question.

## 8. Discovery and computability

### 8.1 What effective calculus input permits

For the effective subclass of Section 1:

| Decision or procedure | General conclusion |
|---|---|
| Read an explicit finite supplied table | Computable |
| Check a finite derivation certificate | Decidable by the access hypothesis |
| Enumerate provable sentences | Computable by dovetailing certificate checks |
| Recognize provability | Semidecidable |
| Recognize nonprovability | Not available uniformly |
| Decide theoremhood | Not available uniformly |
| Decide or semidecide theorem-set equality | Not available uniformly |
| Semidecide theorem-set inequality | Not available uniformly |
| Check a supplied literal renaming of finite syntactic rule tables | Decidable |
| Find whether such finite tables are isomorphic | Decidable by finite bijection search |
| Decide equality of relations defined by arbitrary finite programs | No such conclusion follows from their program length |

The negative assertions have direct reductions.

The finite syntactic-table claims compare literal rule and side-condition records. They do not decide whether arbitrary programs for side conditions define the same relation.

Given a machine \(e\), define \(P_e\) with one possible theorem \(q\), accepting a certificate \(t\) exactly when \(e\) halts within \(t\) steps. The checker always terminates. Then

\[
P_e\vdash q\iff e\text{ halts}.
\]

Let \(P_{\emptyset}\) prove no sentence and \(P_q\) prove \(q\). Then

\[
P_e\equiv_{\rm th}P_{\emptyset}
\iff e\text{ does not halt},
\]

\[
P_e\not\equiv_{\rm th}P_q
\iff e\text{ does not halt}.
\]

Nonhalting is not semidecidable: otherwise dovetailing its recognizer with the recognizer for halting would decide halting. A halting decider is impossible by diagonalization: a program that, on input its own code, halts exactly when the alleged decider says it will not halt contradicts either answer. The underlying undecidability method is due to Turing [3].

Thus neither equality nor inequality of general theorem sets is semidecidable. Enumerating theorems does not provide an enumeration of all separators between theorem sets: a separator requires confirming a negative membership answer on one side.

The reduction can also be placed in one fixed propositional logic: enumerate the single additional axiom \(q\) exactly if \(e\) halts. Compare its deductive closure with that of the empty axiom set and with that of \(\{q\}\).

For finitely many ground judgments and finitely many explicitly supplied ground inference rules, forward closure terminates after finitely many additions. Theoremhood and equality of those finite closures are decidable. A finite list of rule schemata that generates infinitely many judgments does not satisfy this finite-domain hypothesis.

### 8.2 An exact algorithm for finite contextual sources

Assume:

- finitely many sorts, each with an explicitly indexed finite set \(A_s\) and decidable equality of its indices;
- finitely many finitary operations;
- a terminating evaluator for each operation that returns a result index or an explicit undefined tag;
- a finite readout family with decidable answer equality;
- a finite, known set of available parameters, or a known finite complete description of the permitted basic contexts.

Explicit operation tables are sufficient, but not necessary: on-demand terminating evaluators give the same information on a finite domain.

A finite source file or a finite grammar need not satisfy these hypotheses: it can generate infinitely many expressions. If an input instead supplies semantic names whose equality is undecidable, a finite list of those names is not the explicitly indexed finite algebra assumed here.

If fixed arguments must be denoted by closed terms over the available parameters, first compute their closure under the defined operations. Record a closed term for each newly obtained value. Finiteness makes this terminate. Use these values as the available fixed arguments. When all values are available initially, this step changes nothing.

Let \(X_s=A_s^\bot\). Form the finite family \(\mathcal L\) of strict basic context maps by fixing every permitted combination of non-hole arguments. A context whose fixed side term is undefined is everywhere undefined and separates no pair.

Define \(R_0\) by equality of all primitive readout values on defined elements, with \(\bot_s\) in a separate class. Iterate

\[
R_{n+1,s}
=R_{n,s}\ \cap\
\bigcap_{\ell:s\to t\in\mathcal L}
(\ell\times\ell)^{-1}(R_{n,t}).
\tag{8}
\]

**Theorem 12.** This process terminates at the contextual equivalence, and every split supplies a finite separating observation.

**Proof.** Each \(R_n\) is an equivalence, and the sequence decreases. Induction on \(n\) shows that \(R_n\) is agreement of readouts after every basic-context sequence of length at most \(n\). Each strict refinement increases the total number of equivalence classes. If the total number of lifted values is \(N\), and \(R_0\) has \(b_0\) classes across all sorts, there are at most \(N-b_0\) strict refinements.

At stabilization the relation is stable under every basic context and hence every composite. It preserves the readouts, so Theorem 5 makes it a subrelation of contextual equivalence. Conversely, contextual equivalence is a subrelation of every \(R_n\). Equality follows.

For witnesses, a split in \(R_0\) is witnessed by the identity context and a differing readout. A later split identifies \(\ell\) whose two outputs were already split. If \(C,j\) witness that earlier split, then \(C\circ\ell,j\) witness the new one. ∎

This algorithm discovers contexts from the operations and outputs; it does not assume the desired equivalence in advance.

If the readout family is infinite, a finite source set alone does not suffice. For a two-value identity algebra, define

\[
j_n(a)=0,\qquad
j_n(b)=[e\text{ halts within }n\text{ steps}].
\]

Every readout is decidable, yet agreement of all readouts is nonhalting. A finite complete readout basis, or a procedure deciding equality of the whole initial readout profile, is the missing access condition. To extract witnesses in the latter case, a differing readout must also be obtainable.

Likewise, finite value sets do not suffice if operation-domain membership is given only by a diverging program. Let \(f_e(b)=a\) always and let \(f_e(a)\) return \(a\) exactly when \(e\) halts. Under definedness tests, \(a\) and \(b\) are equivalent exactly when \(e\) halts.

### 8.3 Infinite effective contexts

If contexts and readouts can be enumerated and every full observation has a decidable answer, inequivalence is semidecidable: enumerate observations until one separates the pair. Equality need not be decidable.

For an explicit example, use sorts

\[
\mathsf{Prog}=\mathbb N,\quad
\mathsf{Time}=\mathbb N,\quad
\mathsf{Bool}=\{0,1\},
\]

with the total computable operation

\[
h(e,t)=[e\text{ halts within }t\text{ steps}].
\]

Read Boolean results exactly and allow all time parameters. Use only identities as the other operations. If \(z\) never halts, the program values \(e,z\) are contextually equivalent exactly when \(e\) never halts. All individual tests are decidable; their universal agreement is not.

If Boolean judgments are supplied only by semidecision procedures for truth, even inequivalence need not be semidecidable. With identity contexts, let the mathematical Boolean readout satisfy \(j(a_e)=[e\text{ halts}]\) and \(j(b)=1\). Their inequality is nonhalting.

Thus generating question addresses, evaluating their answers, finding a separating question, and certifying that no separator exists are four different computational tasks.

### 8.4 Finite DAGs do not decide general theoremhood

**Theorem 13.** Some fixed effective source has no finite effective encoding admitting a total computable decoder for every theorem-membership query.

**Proof.** Let \(U\) have sentence names \(h_n\), with a certificate \(t\) accepted exactly when machine \(n\) halts within \(t\) steps. Hence

\[
U\vdash h_n\iff n\text{ halts}.
\]

Suppose a finite graph, together with all its finite labels and auxiliary data, were encoded by a finite string \(z_U\), and a terminating program satisfied

\[
D(z_U,h_n)=[U\vdash h_n].
\]

Hard-code \(z_U\) in that program. It would decide halting, a contradiction. ∎

No computability assumption on the encoder is needed: the argument uses one fixed source and one fixed finite string. The sentence-to-graph address conversion must be part of the terminating decoding procedure or finite encoded data.

This does not prevent storing a proof-checking or proof-search program in a finite DAG. Proof search can return a proof when it finds one and need not terminate when no proof exists. It also does not prevent a mathematical, noncomputable decoder or an infinite oracle. Those satisfy different access requirements.

Merely restricting to theories whose theorem sets happen to be decidable does not supply a uniform decision procedure. A uniform effective subclass or a supplied correct terminating decider is required.

### 8.5 Canonical graph construction has a separate obstruction

**Theorem 14.** There is no computable encoding of all effective presentations into finite DAGs with decidable finite labels such that

\[
G(P)\cong G(P')
\quad\Longleftrightarrow\quad
P\equiv_{\rm th}P'
\]

for a fixed addressed language.

**Proof.** Finite labeled-DAG isomorphism is decidable by trying the finitely many vertex bijections and checking labels and edges. The proposed encoding would therefore decide theorem-set equality, contradicting Section 8.1. ∎

Requiring only invariance of a semantic interpretation is weaker than requiring canonical graph isomorphism. A graph can retain presentation data while its mathematical interpretation ignores derived-rule macros. Theorem 14 applies only when graph isomorphism itself is a complete invariant of the stated input equality.

## 9. Resolution of every requested issue

| Request | Resolution |
|---|---|
| A1: specify the source class without selecting a mathematical subject | Section 1 gives arbitrary supplied frameworks and diagrams, separately identifying the effective subclass |
| A1: specify permitted translations and input equality with a reason | Section 2 derives the relevant equality from each explicit recovery requirement and separates directional maps from equality witnesses |
| A1: state accessible data and computable decisions | Sections 1.3 and 8 give the access conditions, positive algorithms, and negative reductions |
| A1: retain relationships among theories | Sections 1.2 and 2.5 give diagram data, coherence, and a counterexample to nodewise comparison |
| A1: characterize surviving interpretations | Section 2.6 and Theorems 10–11 give their exact recovery and compatibility conditions |
| A2: derive observations and closure independently | Section 3 derives them from supported operations, available parameters, required outputs, and visibility of undefined substitution |
| A2: prove every required distinction has a separator | Theorem 6 proves this by constructing the adequate contextual quotient |
| A2: prove every admitted separation is required | The other direction of Theorem 6 shows that merging a separated pair contradicts exact recovery of its explicit task |
| A2: test uniqueness | Theorem 7 isolates the minimality requirement; Theorem 9 classifies the remaining congruence choices; Section 5.3 gives incompatible choices on the same data |
| A2: prove a guarantee common to the choices | Theorem 8 identifies exactly the distinctions forced by definedness |
| A2: connect expression equivalence to decoding across sources | Section 6 supplies addresses and transport; Theorems 10–11 supply the factorization tests |
| A2: discover distinctions effectively when possible | Theorem 12 gives finite refinement and witness extraction; Section 8.3 gives the precise general limits |
| A2: give a common preservation test for rival graphs | Equations (4)–(7), including the required transport and encoded address data |

The supplied properties do not choose between theorem recovery, primitive-calculus recovery, or other stronger tasks. The examples prove that no unique choice follows from them, and the classification specifies exactly what changes when one of those tasks is required. This is the negative resolution of the uniqueness demand; it is not an unproved conjecture or an instruction to complete the mathematics later.

## References

1. Joseph A. Goguen and Rod Burstall, *Institutions: Abstract Model Theory for Specification and Programming*, Journal of the ACM 39(1), 1992, 95–146. [Author-institution report and abstract](https://www.lfcs.inf.ed.ac.uk/reports/90/ECS-LFCS-90-106/); [author-hosted text](https://cseweb.ucsd.edu/~goguen/pps/ins.pdf). Background for logical signatures, coherent translation, and theory structuring.
2. Gordon D. Plotkin, *LCF Considered as a Programming Language*, Theoretical Computer Science 5, 1977, 223–255. [Author-hosted paper](https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf). Background for observing terms through contexts and for distinguishing operational observations from finer semantic equalities.
3. A. M. Turing, *On Computable Numbers, with an Application to the Entscheidungsproblem*, Proceedings of the London Mathematical Society, series 2, volume 42, 230–265. [Text including the correction](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf). Sections 8 and 11 give the undecidability background; the reductions used here are supplied in Section 8 above.
