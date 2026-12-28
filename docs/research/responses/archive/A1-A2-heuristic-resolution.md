# A1–A2 resolution: methods, task interfaces, and the limit on deriving mastery

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Result and scope

The revised briefs have a determinate answer, but the answer is not a uniquely determined mastery DAG.

1. A mathematical theory determines relations between admissible inputs, outputs, and evidence. A proof presentation additionally determines certified methods and equations between those methods. These data justify distinctions between tasks and constraints on composition.
2. Renaming and transparent definitions preserve that structure when the translations also transport the input and output interfaces. A new name for an existing procedure does not supply a new procedure after expansion.
3. B1's raw participation construction fails this invariance. On finite free acyclic method categories, an invariant repair derives its generators intrinsically as the nonidentity indecomposable methods. This is a theorem about mathematical methods; it is not a theorem that these generators are exactly human skills.
4. Correctly typed substitution must preserve applicability and the demanded result or evidence. Addition evaluation and cancellation have different contracts. One graph vertex can nevertheless preserve both through explicitly different interfaces.
5. Neither a theory's truth conditions nor its complete method semantics determine automaticity or the work that prior mastery saves. Two extensions with identical mathematical methods can satisfy elementary mastery conditions and disagree about that work. Thus the missing premise cannot be supplied by choosing a graph convention.

The positive results below cover the precise source classes stated with them. The negative results establish why the stronger theory-only conclusion does not follow. They resolve the A1–A2 requirements concerning invariance, necessary distinctions, whole-graph recovery, and the limits of the handoff to B1/B2. They do not claim the optimal mastery-DAG construction required by the larger research charter.

The inputs are the two revised briefs, the supplied stage review, and the supplied B1 coverage analysis. The exact issued B1 and B2 definitions were also checked at the commit linked by the coverage analysis. Sources and the executable finite verification are listed in §9.

## 1. What can be derived before choosing skills

### 1.1 Three different mathematical inputs

The following inputs support different conclusions.

| Input | What it specifies | What it does not specify merely by being given |
| --- | --- | --- |
| A many-sorted theory \(T\), in a declared logic | Formulas, their interpretations in models, and logical consequences | An effective evaluation interface for an arbitrary model; a preferred proof; human automaticity |
| A proof or program presentation of \(T\) | Typed methods, their application rules, and any declared equations between methods | A preferred generating basis in every presentation; learning costs |
| An effective presented structure or an explicit access interface | Encodings of available data, permitted queries, and implementations of supplied operations | Which procedures a person learns as one unit or how learning transfers |

A function symbol denotes a function in each model. That fact alone is not an algorithm for evaluating the function on encoded inputs. Likewise, a proof of existence is not, without an extraction argument, an algorithm selecting a witness.

These distinctions are consequences of the kinds of data supplied. The constructions below never infer an evaluator from a bare function symbol or an automatic skill from a correct evaluator.

### 1.2 Derive all task modes, rather than select a favored one

Fix a theory \(T\) and its sorts. For every formula \(\varphi(z_1,\ldots,z_n)\), consider every partition of its free variables into a tuple \(x\) of supplied variables and a tuple \(y\) of requested variables. In a model \(M\models T\), the admissible answers at supplied values \(a\) are

\[
R_{\varphi,x;y}^{M}(a)
  =\{b:M\models\varphi(a,b)\}.
\]

The theory determines which statements about these answer sets hold in every model: emptiness under a stated condition, existence, uniqueness, equality of answers, and relations between different task modes.

A particular problem supplies its actual input marking and required output. An unmarked relation does not determine which variables the problem has already supplied. The construction above derives every marking; it does not privilege one. Thus it does not introduce a theory-specific selection of tasks.

Proof use requires an additional distinction between symbolic parameters and supplied evidence. For every open sequent

\[
x;\ \Gamma\ \vdash_T\ \psi,
\]

the parameters \(x\) may remain symbolic, while the premises in \(\Gamma\) are evidence arguments. A derivation of this sequent transforms proofs of the premises into a proof of \(\psi\). Asking for a proof of an equality, asking for a numerical value, and asking for a witness to an existential relation are different output requirements.

Call all these relations and open sequents the **task structure**. It is generated before a skill partition. It is not asserted to be a list of automatic heuristics.

If the signature, axioms, and proof rules have effective presentations, finite expressions and certified derivations can be enumerated. An enumerated proof can be checked using its finite axiom and rule certificates. This does not give a terminating decision procedure for every consequence, every program's correctness, or equality of arbitrary methods.

### 1.3 Available information has an exact consequence

Let \(W\) be a set of admissible complete states for a stated task, let \(i:W\to I\) give the data initially supplied, and let \(q:W\to O\) be a uniquely demanded answer.

**Proposition 1 — information sufficiency.** An answer function \(f:i(W)\to O\) satisfying \(q=f\circ i\) exists exactly when

\[
i(w)=i(w')\quad\Longrightarrow\quad q(w)=q(w').
\]

**Proof.** If \(q=f\circ i\), equal supplied data give equal answers. Conversely, if the displayed condition holds, define \(f(a)\) to be the unique value of \(q\) on the states with supplied data \(a\). The condition makes that definition independent of the selected state. \(\square\)

Here the supplied-data map is determined by the stated task's input variables or access interface. It is not selected to validate a proposed skill partition.

For a finite explicitly presented state space, enumerate the states compatible with the input and compare their required answers. This computes the answer when the compatible set is nonempty and its required answer is unique. For an infinite state space, the proposition is an information criterion, not an executability theorem.

For tasks allowing several correct outputs, retain the answer relation. A deterministic correct selector is additional structure, and may fail the symmetry test in §3.

### 1.4 Composition determines its own applicability conditions

For partial methods \(p:X\rightharpoonup Y\) and \(q:Y\rightharpoonup Z\),

\[
\operatorname{Dom}(q\circ p)
=\{x\in\operatorname{Dom}(p):p(x)\in\operatorname{Dom}(q)\}.
\]

This follows directly from the meaning of executing \(p\), then executing \(q\) on its result.

For relational tasks, put

\[
(S\circ R)(x)=\bigcup_{y\in R(x)}S(y).
\]

The admissible intermediate choices that permit continuation are exactly

\[
R(x)\cap\operatorname{Dom}(S).
\]

Therefore:

- some first choice permits completion exactly when that intersection is nonempty;
- every admissible first choice permits completion exactly when \(R(x)\subseteq\operatorname{Dom}(S)\);
- a requested final quantity is independent of all successful choices exactly when it is constant on the permitted final results.

These are separate conditions. Local correctness of a first choice does not imply that every such choice permits the next operation. None of these equations establishes termination, execution cost, or automaticity.

For proof methods, composition is substitution of a derivation for a matching evidence argument. The hypotheses still left open are the external evidence requirements. A premise supplied at the start does not require executing a method that could have proved that premise.

No general claim that every procedure has a weakest first-order-definable precondition is needed. The relation determines applicability semantically; a particular source may or may not express or decide that relation in its assertion language.

## 2. A1: the presentation changes that have proved invariance

### 2.1 Renaming and transparent definitions

A permitted renaming is a bijection on the declared symbols and sorts, together with the corresponding translation of formulas, methods, evidence arguments, and available-data interfaces. It transports a task; it does not change which argument is supplied or what output is requested.

A **transparent definition** adds a name together with its defining expression. Definitions are acyclic, capture-avoiding, and well typed. A method definition \(m:=p\) means that applying \(m\) executes the expansion of \(p\). It adds no primitive implementation, cache, oracle, training state, or observable spelling.

**Proposition 2 — transparent-definition invariance.** For ordinary definitions without new sorts, expansion preserves formulas' truth in the corresponding model expansions, the input/output marking of tasks, and certified composition. For acyclic method definitions it terminates and commutes with substitution and composition.

**Proof.** Expand definitions in a topological order of their dependency relation. Each replacement uses exactly the defining formula or method at the same typed arguments. Induction on expressions gives preservation of interpretation. Induction on a method's construction gives preservation of its typed boundaries and composite execution. A definition cannot depend on itself through a cycle, so repeated expansion terminates. Capture-avoiding substitution and expansion act on the same argument positions; structural induction proves that their results agree, up to bound-variable renaming. \(\square\)

The theorem identifies a named procedure with its specified expansion at the method level, not merely at the level of theorems proved.

If a new name denotes a new implementation that only has the same input/output behavior, it is not a transparent definition in this sense. If spelling or a supplied syntax grammar is an output requirement, that interface must also be transported. If a translation replaces a sort by several coordinates or changes the access protocol, an explicit correspondence of those interfaces is required. Consequence preservation alone supplies none of these correspondences.

### 2.2 The exact B1 participation failure

Let \(P\) be a finite typed acyclic directed multigraph. Its vertices are task types; its edges are distinct primitive methods. Its methods are all finite composable edge sequences, with identities and concatenation. Equality is equality of sequences after removing identities and parentheses. Thus two different sequences can have the same endpoints without being equal methods.

All typed paths are admitted formal derivations in this class. If derivations instead mean successful executions, the separation statement below applies to occurring types with a successful one-step execution; a fresh macro must likewise have a successful execution to enter B1's occurring vocabulary.

B1's participation candidate assigns to each occurring rule type \(r\) the support

\[
\operatorname{Supp}(r)=\{d:r\text{ is used in }d\}.
\]

Its skills are the equality classes of those supports.

**Proposition 3 — one-step separation.** If every primitive type is admitted as a one-step derivation, distinct primitive types have distinct supports.

**Proof.** The one-step derivation \(r\) uses \(r\) and does not use any distinct type \(s\). It belongs to \(\operatorname{Supp}(r)\setminus\operatorname{Supp}(s)\). \(\square\)

Now adjoin a fresh name \(m:=p\) for a nonempty already admitted method. If the participation construction treats every declared name as a new primitive type and admits its one-step call, \(m\) supplies another distinct support class. The number of vertices increases by one.

Yet expansion identifies that call with \(p\), preserving its inputs, outputs, conditions, and composites. Therefore the extra vertex is not justified by a newly available mathematical method. Under graph equality requiring a bijection of skill vertices, **every graph with this prescribed new vertex set fails transparent-definition invariance**, regardless of its edges or vertex payload.

This is a stronger conclusion than “a derived edge preserves reachability.” The equation \(m=p\) is given. Merely adjoining an independent proof with the same endpoints would not establish that equation.

The conclusion does not say that learning a named composite can never be a separate human skill. It says that a presentation-only addition supplies no mathematical evidence for that learning claim. A model of trainable chunks would be additional input.

### 2.3 An intrinsic repair on this source class

Normalizing names against an arbitrarily selected primitive vocabulary is not a general theory-derived solution. On the present free acyclic class, a stronger repair is available.

Call a nonidentity method **indecomposable** if it is not a composite of two nonidentity methods.

**Proposition 4 — canonical generators for free paths.** In the method category just defined, the indecomposable methods are exactly the original one-edge methods. Every method has a unique factorization into them. After adjoining any finite acyclic family of transparent definitions and imposing their defining equations, the same methods and the same indecomposable generators are recovered.

**Proof.** A sequence of length one cannot be split into two nonempty sequences. A sequence of length at least two can be split after its first edge. Equality is sequence equality, so the successive one-edge factors are unique. Expansion maps the category with named definitions to the original one. Inclusion followed by expansion is the identity; expansion followed by inclusion is equal to the identity modulo the defining equations. Hence the quotient categories are isomorphic. An isomorphism preserves identities and factorization, so it preserves indecomposability. \(\square\)

Thus the generators can be derived from the supplied method category itself. No researcher-chosen naming base is required within this class.

Measure participation in the expanded methods using these intrinsic generators. If \(E\) is expansion, then

\[
\operatorname{Supp}_{\mathrm{expanded}}(r)
  =E^{-1}(\operatorname{Supp}_{P}(r)).
\]

Expansion is surjective because every original method remains expressible. Consequently two base supports are equal if and only if their inverse images are equal. The resulting B1 candidate vertices are invariant under transparent definitions and method-category isomorphisms.

This construction has limits. A theory given only by which conclusions follow from which premises has forgotten distinctions between proofs. A category with additional method equations need not have unique factorization into indecomposables. The theorem does not apply to all such categories, and it does not identify indecomposability with automaticity.

Any B2 construction defined solely from this transported expanded data is invariant provided its definition is itself invariant under the isomorphisms. No particular prerequisite rule has thereby been proved correct.

### 2.4 A second exact source class: finite partial methods

Suppose a presentation supplies finitely many finite input and output sorts and explicit partial-function tables for its operations. Generate contexts by well-typed composition. Observe whether a call is defined and, when defined, its demanded output.

**Proposition 5 — exact contextual equality on finite tables.** Two methods of the same input/output type are contextually equivalent exactly when their partial tables are equal.

**Proof.** Different tables disagree at some input on definedness or output, so the identity context separates them. Equal partial functions remain equal after any well-typed precomposition or postcomposition; induction gives equality in every generated context. \(\square\)

This equality is decidable by comparing the finite tables. Closing a finite collection of finite sorts under composition terminates: each hom-set has only finitely many partial functions. The closure and its contextual quotient therefore give a complete finite construction on this class.

Renaming elements transports tables by the corresponding bijections. Transparent definitions evaluate to a table already in the composite closure. Thus this contextual construction has proved invariance too. It identifies behavior under the stated task interfaces; it does not establish that two different algorithms with the same table are the same learned heuristic.

Participation and contextual equality can disagree even on the same typed operations. If two distinct declared primitive methods have the same partial table, one-step derivations separate their participation supports, while Proposition 5 identifies them. If all primitive methods of each common type have different partial tables, both partitions on those primitives are discrete. These conclusions follow from their definitions; no frequency judgment is involved.

## 3. Choices and relationships among theories

### 3.1 Derive the alternatives before considering a selector

For a task with input \(x\), let \(A_x\) be all choices satisfying the theory-derived relation and the continuation condition from §1.4. A selector \(s(x)\in A_x\) is not determined merely because \(A_x\) is nonempty.

Suppose a finite group \(G\) acts on a finite set of task inputs and their admissible answers, with

\[
A_{gx}=gA_x.
\]

A selector respects renaming when \(s(gx)=gs(x)\).

**Proposition 6 — the selector criterion.** A renaming-equivariant selector exists exactly when, for each orbit of inputs, some admissible answer is fixed by every element of the stabilizer of a representative input.

**Proof.** If \(gx=x\), equivariance requires \(gs(x)=s(x)\), proving necessity. Conversely, select one input from each orbit and an admissible answer fixed by its stabilizer. Define the answer at \(gx\) to be \(gs(x)\). If \(gx=hx\), then \(h^{-1}g\) fixes \(x\), so it fixes the selected answer; the definition is therefore independent of the expression for that input. It is admissible and equivariant. Only finitely many choices are made. \(\square\)

The necessity argument does not use finiteness and also applies to arbitrary automorphism groups. Finiteness makes the stated sufficiency proof require only finitely many selections.

For a concrete witness, over \(\mathbb F_2\) the equation \(x+y=1\) has admissible solutions \((0,1)\) and \((1,0)\). Swapping the variable names preserves the equation and exchanges the two answers. Neither answer is fixed. Therefore the equation determines the solution family but no particular solution invariant under that symmetry.

Validity of the equation and the solution family are invariant. The chosen coordinate values depend on the selection. More generally, only quantities constant on the admissible choices are choice-independent. Equivariance relates choices in a symmetry orbit; it does not assert that every two admissible methods are equivalent or have equal cost.

### 3.2 Theory relationships need method-level witnesses

A translation of sentences that preserves theoremhood can show that an appropriate target proof exists. It need not select that proof or its algorithm.

For a free method presentation, a proof-level translation consists of:

- a translation of task types and their supplied/required interfaces;
- for each primitive method, a target method with the translated type;
- preservation of any source equations between methods.

These assignments extend uniquely to compositions by translating each factor. If equations are imposed, the extension descends to the quotient exactly when their images are equal in the target.

The admissible translations are all assignments satisfying these conditions. If a primitive method may map to several target proofs and the automorphisms fixing its endpoint task interchange those proofs without fixing any, Proposition 6 excludes a natural selection. The correct invariant datum is then the family of possible lifts, or a supplied proof-level lift with its choice explicitly transported.

For several theories linked by a diagram, the admissible choices are coherent diagrams of these lifts. Every equation between composite relationship maps must also hold for their lifted methods. Existence of a proof for each individual translated conclusion does not establish existence of a coherent diagram. The diagram and its interface correspondences must be transported together. Two lifts \(F,G\) are compared by invertible interface maps \(\eta_X:F(X)\to G(X)\) satisfying \(\eta_Y\circ F(p)=G(p)\circ\eta_X\) for every method \(p:X\to Y\), together with the diagram's specified compatibility equations. These are interface-preserving natural isomorphisms.

A source primitive can map to a composite or an identity. Thus relationships among theories need not induce a map taking one skill vertex to one skill vertex. For an operation equivalence \(\sim\), a chosen translation \(F\) descends to operation classes exactly when

\[
p\sim q\quad\Longrightarrow\quad Fp\sim Fq.
\]

Both directions are required for equality of classes to be reflected as well as preserved. A relationship preserving only logical consequences does not establish these method-level conditions or preserve mastery transfer.

## 4. A2: the distinction between using an operation and evaluating it

### 4.1 The distinction comes from the theory

A required distinction is the difference between **the values or evidence a method accepts and the result or evidence it establishes**. Erasing it permits an invalid application, prevents a valid one, or changes the task solved. These are mathematical defects in using the method, independently of any skill partition.

Consider a theory with a left-cancellative addition:

\[
\forall a,x,y,\quad a+x=a+y\ \Longrightarrow\ x=y.
\]

For each \(a\), the function \(L_a(x)=a+x\) is injective. The two relevant contracts are

\[
\begin{aligned}
\mathrm{Evaluate}&:
  (\text{values of }a,x)
  \longmapsto (v,\text{evidence }a+x=v),\\
\mathrm{Cancel}&:
  (a,x,y;\ h:a+x=a+y)
  \longmapsto \text{evidence }x=y.
\end{aligned}
\]

Evaluation requires an executable interpretation of addition and supplied operand values. Cancellation accepts symbolic parameters and equality evidence. It applies the injectivity theorem directly and computes neither sum.

In the standard natural-number structure, the premise \(a+x=a+y\) does not determine a numeral for the common sum: the assignments \(x=y=0,a=0\) and \(x=y=0,a=1\) satisfy the premise and have different sums. Conversely, supplied values \(a=2,x=3\) determine the sum \(5\) but do not establish \(x=y\); the value of \(y\) remains unrestricted. Thus neither specified method can replace the other at its original task interface.

Cancellation is also not unrestricted subtraction. Injectivity gives at most one solution of \(a+x=z\); it does not give existence. In the same structure, \(1+x=0\) has no solution. Reversing the input/output marking changes the applicability condition.

There is an actual common proof heuristic across many operations:

\[
(f,\ \text{evidence that }f\text{ is injective},\
 h:f(x)=f(y))
 \longmapsto \text{evidence }x=y.
\]

Addition cancellation is an instance of this equality-reflection method. Evaluation is the different action of applying an executable map to a value. The mathematical family \(L_a\) relates those actions, but its name does not make their contracts equal.

Under an additive isomorphism \(h:M\to N\),

\[
h(L_a(x))=L'_{h(a)}(h(x)).
\]

Injectivity and the two contracts transport along \(h\). The distinction is therefore preserved by the renamings and interface-preserving definitions admitted in A1.

### 4.2 A complete format that fails

Let \(T_M\) be the commutative monoid theory for \(+,0\), and let \(T_C\) additionally assert cancellation. Any graph format determined solely by that operation signature—including all its permitted labels and edges—gives the same graph for these theories.

The legality of the displayed cancellation step differs. It follows in \(T_C\). It fails in the \(T_M\)-model \(\{0,1\}\) with \(a+b=\max(a,b)\): take \(a=1,x=0,y=1\). Both sums equal \(1\), while \(x\ne y\).

Therefore no decoder from the complete signature-only graph can answer that legality question correctly for both theories. This excludes every encoding factoring only through the signature. It does not exclude a format whose vertex data records the cancellation law.

### 4.3 A complete grouped format that passes the mathematical test

Here is a uniform construction on all explicitly tabulated finite left-cancellative monoids.

Verify associativity, the identity law, and left cancellation by enumeration of their finite tables. Construct a graph with one addition-associated vertex. Its local data consists of the addition table, its identity, and a verified cancellation certificate. The vertex exports two tagged typed calls:

| Call | Supplied arguments | Returned result |
| --- | --- | --- |
| Evaluate | Two named elements of the finite structure | Their table entry and a certificate for that ground equality |
| Cancel | Three well-formed symbolic terms and evidence of the required sum equality | The proof obtained by instantiating the verified cancellation law |

Each call has a direct implementation. Evaluate performs table lookup. Cancel substitutes the terms into the verified law and applies it to the supplied evidence. A proof checker verifies the premise's exact expression and the law instance. It does not evaluate the sums. Composition matches the returned value or evidence type with the next call's required type.

The graph has no inter-vertex edges. Its complete interface nevertheless preserves both distinct methods and all their well-typed composites. A relabeling of the finite elements transports the table and evidence constructors; transparent aliases expand to the same calls. Thus this is a uniform, invariant compatibility construction, rather than an unspecified payload that promises to store the answer somewhere.

It establishes that one vertex can preserve the mathematical distinction. It does not prove that the vertex is one learned heuristic, and the absence of edges is not an assertion that a human learns it without prerequisites.

The issued contextual B1 candidate does not itself merge these two calls merely because they mention addition. With their correct types, they are different comparison sorts. A vocabulary of algebraic function symbols alone omits the cancellation proof transformer; that is a coverage failure. Treating the two calls as one skill is an additional grouping proposal, not a consequence of contextual substitution.

### 4.4 When a merger is impossible for every encoding in a format

Let \(m\) be a specified method and \(k\) a current work state. The required applicability question is whether the supplied state meets that method's contract.

Suppose a graph interface addresses this question using only

\[
(G,\,[m],\,k),
\]

where \([m]\) is the skill vertex, and it retains no other information distinguishing member methods. If two merged methods have different applicability at the same \(k\), the complete decoder input is identical for two different required answers. No edge arrangement, static label, or decoder can recover both.

This proves an impossibility for every encoding with that erasure rule. If the query instead retains a typed method port, a demanded-output contract, or another reference that distinguishes the calls, the premise fails. The construction in §4.3 demonstrates why a blanket rejection of all single-vertex encodings would be false.

This is the needed transfer from the earlier premise-based preservation theorem. The compared facts are now the legality and results of actual typed methods at available-information states. The argument never identifies mastering an operation with possessing an atomic proposition.

## 5. Test the actual B1 identification and resolve the coverage cases

Each case below applies the preceding general criteria once. The curriculum supplies the cases to investigate; the derivations supply the mathematical grounds. No course title is used as an axiom about skill equality or prerequisites.

### 5.1 Substitution: dot-product methods

For a finite-dimensional Euclidean space, take coordinates in a supplied orthonormal basis. As operations from pairs of nonzero vectors to scalars, the coordinate formula and the norm-angle formula are equal:

\[
\langle u,v\rangle=\sum_i u_iv_i
  =\|u\|\|v\|\cos\theta.
\]

The coordinate equality follows by bilinearity and the orthonormal-basis equations; the angle is defined by the normalized inner product. The admissible basis choices are all orthonormal bases. The computed scalar is independent of that choice because every such coordinate expression equals the same inner product; the coordinate arrays themselves depend on it. Thus extensional contexts on that declared type cannot distinguish the two operations. This is an identification actually produced by B1's substitution candidate.

As direct procedures at a work-state boundary, their supplied-data contracts differ:

- the coordinate procedure reads coordinate arrays and sums the products;
- the norm-angle procedure reads the two norms and their angle and applies its formula.

The input interface is generated by marking which quantities are supplied in these equations. It is not generated from the desired partition.

Norm-angle data do not determine the original coordinate arrays. The vector pairs

\[
((1,0),(0,1))
\quad\text{and}\quad
((0,1),(-1,0))
\]

both supply the triple \((1,1,\pi/2)\) and have different coordinates. Therefore original coordinate evidence cannot be inferred from that triple alone. The direct coordinate procedure has an unsatisfied argument at a triple-only state; the direct norm-angle procedure does not.

Constructing convenient surrogate vectors and proving preservation of the inner product is a valid additional procedure when the required operations are available. It does not retroactively make the original coordinate arrays supplied. Its composition has its own input contract, as in §1.4. Likewise, a numerical implementation needs access to the required real-number operations; the identity alone supplies no such implementation.

Consequently:

1. If B1 compares the two total mathematical functions and requires only their final scalar, the identification is correct for that requirement.
2. If it compares the two direct procedures and must preserve their applicability at the actual input boundary, treating them as partial methods on evidence states separates them.
3. A single vertex can retain both procedure ports and the theorem that their outputs agree on compatible data. Its dispatcher can select an applicable procedure. This preserves the required distinction, so the identification is not ruled out for every permitted payload and query interface.
4. A format retaining only the common vertex as the selected-method reference cannot recover the different applicability answers on the triple-only state. Section 4.4 excludes every such format.

There is an additional domain distinction: the coordinate formula applies when a vector is zero, while the stated angle formula has no angle there. It becomes a total method only after adding and verifying an appropriate branch.

Thus B1 must state whether it identifies mathematical maps, direct access procedures, or a family of verified implementations. Those are different source-derived mathematical structures. None independently establishes common automaticity.

### 5.2 Specified notation

The order relation determines the endpoint condition \(a<x\le b\). A rendering task additionally asks for an expression in a specified grammar whose denotation is that set.

Two output strings can have the same denotation and differ in whether they belong to the required grammar. Preserving only denotation then fails the stated task. Conversely, a bare ordered-set theory has no premise selecting the glyphs used for an open or closed endpoint. Renaming the glyphs while transporting their meanings leaves the ordered-set structure unchanged.

Therefore the theory derives the endpoint condition; a supplied notation presentation supplies its output grammar. All grammatically permitted expressions with the required denotation form the admissible output relation. A unique string requires an additional normal-form rule if the grammar admits several. A1 translations must transport that presentation and requirement. No skill construction can recover a specific absent glyph convention.

### 5.3 Units and dimensions

Assume a quantity algebra with scalar-compatible multiplication. If \(u=\lambda v\), induction on \(d\ge0\) gives

\[
u^d=\lambda^dv^d,\qquad c\,u^d=c\lambda^dv^d.
\]

The base case is the multiplicative identity. Multiplying the \(d\)-case by \(u=\lambda v\) proves the \(d+1\)-case. Thus area conversion uses \(\lambda^2\) because its quantity is a square. A numerical multiplication rule without the quantity type omits a premise determining the scale.

If the source specifies two positive units on a one-dimensional real quantity space but no scale relation, it admits a completion with \(u=2v\) and another with \(u=3v\). The same request to express one \(u\) in units of \(v\) requires different coefficients. Proposition 1 therefore excludes recovery from the common source, for every graph encoding of that source.

The conditional theorem \(u=\lambda v\Longrightarrow c\,u^d=c\lambda^dv^d\) is still derivable. The missing concrete scale does not prevent deriving the dependence on dimension, but it prevents returning an unjustified number.

### 5.4 Repetition and parameterization

For a supplied Euler update

\[
T(x,y)=(x+h,\ y+h f(x,y)),
\]

composition derives every fixed iterate \(T^n\). A parameterized iterator has the different interface

\[
I:\mathbb N\times S\to S,\qquad
I(0,s)=s,\quad I(n+1,s)=T(I(n,s)).
\]

It is a method when the source permits this finite iteration and supplies executable access to \(T\). Its correctness follows by induction. It does not require declaring a fresh primitive name for each \(n\).

With \(f=1\) and \(h>0\), the same induction gives

\[
T^n(x,y)=(x+nh,y+nh).
\]

Different counts therefore yield different results. A set recording only that the update type was used loses \(n\). A graph can preserve \(n\) as a call argument or procedure label; separate vertices for each count are not required for recovery.

On the common type \(S\to S\), contextual equality separates the fixed powers. The parameterized iterator has type \(\mathbb N\times S\to S\), and fixing its first argument produces those powers. Equality does not decide whether the family, every specialization, or both count as automatic units. The complete task structure admits all of them without selecting that granularity.

### 5.5 Choosing and completing integration by parts

For differentiable functions \(u,v\), the product rule

\[
(uv)'=u'v+uv'
\]

implies the integration-by-parts relation

\[
\int uv'=uv-\int u'v
\]

modulo constants, on an interval where the stated functions and antiderivatives exist. For an input integrand \(f\), admissible choices of \(u,v\) satisfy \(f=uv'\) and the hypotheses of this identity. These equations derive the choice family. Whether the resulting remainder is solvable by currently available methods is the continuation condition of §1.4; the identity alone guarantees no progress measure or termination.

For a cyclic reduction, work in the real vector space of functions modulo constants, with \(c\) a constant scalar. From

\[
I=F+cI
\]

one obtains \((1-c)I=F\). If \(c\ne1\), multiplication by \(1-c\) is invertible, so the unique solution is \(I=F/(1-c)\). If \(c=1\), consistency requires \(F=0\), and the equation then does not determine \(I\). Over a general coefficient ring, being nonzero does not justify division. Having \(1-c\) be a unit suffices; more generally, a uniform unique solver for every right-hand side requires its scalar-action map on the chosen module to be invertible. A particular right-hand side can have a unique solution without that uniform condition.

The distinguished unknown and this side condition are mathematical application data. They are not an arbitrary observation of a preferred trace. If the reduction equation is supplied as input, solving it requires no preceding integration-by-parts application. If the task supplies only the integrand, producing the equation is additional work. Two complete algorithms can nevertheless return the same antiderivative class; result-only contextual equality does not recover their intermediate work.

### 5.6 Counterexamples and witness selection

A counterexample to \(\forall x(P(x)\Rightarrow Q(x))\) is an output \(a\) satisfying

\[
P(a)\land\neg Q(a).
\]

A finder outputs \(a\) and its required evidence. A checker takes \(a\) as an input. A Boolean decision about the universal statement has neither of those interfaces. The distinction follows from the requested judgment, independently of how the procedures are grouped.

For a finite presented domain with decidable predicates, enumerating its elements and testing this conjunction terminates and returns a witness if one exists. A chosen enumeration may select a particular witness; that selection need not respect every automorphism. The admissible witness family itself does transport, as does the choice obstruction in Proposition 6.

On an unrestricted domain, no enumeration or terminating search is supplied merely by the existence relation. In classical logic a proof of a negative universal statement can justify an existential statement, but that logical implication alone is not an executable witness extractor.

These six cases have the same outcome: the mathematical relations derive the contracts and the admissible choices; given task and access data determine the relevant boundary; neither an equality test nor a curriculum label determines the automatic skill units.

## 6. What B2 can derive about prerequisites

### 6.1 Fix the initial task before quantifying over realizations

For an open method \(s:B\vdash C\), evidence \(B\) is an application requirement. Mastery of a particular producer \(r:A\vdash B\) is not thereby a requirement. The task may supply \(B\), or a different method may establish it.

The composite \(r;s:A\vdash C\) and the method \(s:B\vdash C\) have different initial boundaries. A claim about every realization must keep that boundary fixed. Otherwise changing the initial information can create or remove a supposed prerequisite without changing either inference rule.

The theory determines families of sufficient premises and certified realizations, once the interface and method language are stated. A selected derivation also determines which evidence arguments and method calls it actually uses. These facts distinguish:

- evidence required by an application;
- methods called by a selected implementation;
- methods called by every admitted implementation of the same task;
- skills a person must master, or benefits from mastering, before a task becomes automatic.

The first three are mathematical or operational questions about the declared source. The fourth requires a bridge from those data to mastery.

In particular, an explicit proof-rule implementation can apply an available theorem without calling a numerical evaluator. A source-derived method-use relation must respect that implementation; the mere appearance of an operation symbol does not establish a call to its evaluator.

### 6.2 The exact closure condition for the necessary-use candidate

This is a conditional result on B2's first candidate, after its vertex set has been justified.

For each \(b\in V\), let \(R_b\ne\varnothing\) be the admissible realizations of its fixed task interface. Let \(U(r)\subseteq V\setminus\{b\}\) record the other whole skills used by a realization \(r\in R_b\). Define

\[
a\prec b\quad\Longleftrightarrow\quad
\forall r\in R_b,\ a\in U(r).
\]

Require expanded use records to satisfy

\[
b\in U(r),\ r\in R_c
\quad\Longrightarrow\quad
\exists s\in R_b,\ U(s)\subseteq U(r).
\tag{Closure}
\]

**Proposition 7.** Under these hypotheses, \(\prec\) is a strict partial order.

**Proof.** No \(r\in R_b\) records \(b\), and \(R_b\) is nonempty, so \(b\not\prec b\). If \(a\prec b\) and \(b\prec c\), take any \(r\in R_c\). It uses \(b\). Closure supplies \(s\in R_b\) whose uses are also recorded by \(r\). Since \(a\prec b\), \(s\) uses \(a\); hence \(r\) uses \(a\). This holds for every \(r\in R_c\), proving \(a\prec c\). Irreflexivity and transitivity exclude cycles. \(\square\)

Transparent aliases must be expanded when producing these use records. Recording only the alias and suppressing its calls does not satisfy the required justification. Conversely, an independently supplied direct implementation can change the realization family; equating it with an expanded implementation requires a separate argument.

The condition is sufficient, not asserted necessary for every possible acyclic relation. It does not derive the realization families or prove that necessary method use equals prior automatic competence.

For B2's second candidate, the mathematical theory can supply executable capability sets only after “capability” and the available interfaces have been defined. If its sets instead mean possible human mastery states, the theory-only input does not supply them. Membership implication then cannot be evaluated from mathematics alone. Mutual implication between two such capabilities is not by itself a proof that their heuristics are equal.

Pairwise membership implications infer a preorder \(\preceq\) from a family \(F\) of feasible skill sets; antisymmetry requires a separate proof on the prescribed vertices. Let \(\operatorname{Down}(\preceq)\) be its downward-closed subsets. Every member of \(F\) is downward closed by the definition of the implications. If \(F\subsetneq\operatorname{Down}(\preceq)\), any set in the difference witnesses that satisfying all pairwise prerequisites is insufficient for feasibility. Recovering the original feasibility judgment then needs additional graph information or a proof that equality holds. This is a condition on a format recording only that relation, not a claim that labels can never preserve the additional relation.

## 7. The exact limit: correctness does not determine automaticity

The missing premise is not another naming choice or a better selected observation. It is a mathematical connection between the methods and their learning behavior.

### 7.1 A uniform independence proof

Use a free path method source with at least one admissible execution of a two-step method. Even grant that B1 has justified that method and its constituents as heuristics eligible for training. Let \(L\) be a finite set of trained expanded methods. For a nonempty expanded word \(p=r_1\cdots r_n\), define

\[
N(p,L)=\sum_{i=1}^{n}
  \mathbf 1_{\,[r_i]\notin L},
\]

where \([r_i]\) means the one-step method, not an equivalence class. Define two residual-work functions:

\[
W_0(p,L)=
\begin{cases}
0,&p\in L,\\
N(p,L),&p\notin L,
\end{cases}
\]

\[
W_1(p,L)=
\begin{cases}
0,&p\in L,\\
N(p,L)+\mathbf 1_{n\ge2},&p\notin L.
\end{cases}
\]

Give identities work zero. Call a method automatic in a training state when its residual work is zero.

**Proposition 8 — automaticity is not entailed.** These are two extensions of exactly the same mathematical methods, applicability conditions, compositions, and outputs. Both satisfy:

1. residual work is nonnegative;
2. adding training cannot increase work;
3. training a method itself makes it automatic;
4. work is invariant under consistent renaming and transparent macro expansion.

Nevertheless they disagree about whether a composition of trained one-step methods is automatic.

**Proof.** Nonnegativity follows from the displayed sums. Enlarging \(L\) can only remove untrained-letter indicators; if it newly includes \(p\), the cost becomes zero. Own training gives the first branch of both definitions. Renaming transports word equality and membership without changing length or the number of indicators. Both definitions use expanded words, so transparent names have no effect.

Take \(p=r;s\), with the two one-step methods in \(L\) and \(p\notin L\). Then \(N(p,L)=0\), so \(W_0(p,L)=0\) and \(W_1(p,L)=1\). The executable sequence and its result have not changed. \(\square\)

The distinction is whether composing trained calls still requires a separate control action. Training the composition saves that action in the second extension and saves no residual work in the first state. Both satisfy the premise that each method's application can become automatic.

The numbers are synthetic countermodels, not empirical measurements or a recommended cost convention. The proof does not assert that either model accurately describes a learner. It shows that the supplied mathematical premises, even strengthened by the four listed conditions, do not select one answer.

The same independence applies to transfer between separate methods, using two further uniform definitions. For nonidentity methods put \(V_{\mathrm{ind}}(q,L)=\mathbf1_{q\notin L}\) and \(V_{\mathrm{all}}(q,L)=\mathbf1_{L=\varnothing}\); give identities work zero. Both are nonnegative, monotone, invariant under renaming and transparent expansion, and make a trained method automatic. For distinct nonidentity methods \(p,q\) and \(L=\{p\}\), they give work \(1\) and \(0\) respectively for \(q\). They disagree on whether training \(p\) reduces the work of \(q\), while its mathematical execution is unchanged. No axiom about the mathematical input/output relations rules out either extension.

### 7.2 What the impossibility does and does not establish

Fix the theory, every supplied procedure, every task interface, and every mathematical correctness judgment. Proposition 8 still gives different answers to a mastery question. Any graph constructed solely from that fixed input is the same in both extensions. At an identical graph query, it cannot recover both different answers.

This is an input insufficiency for every encoding, including unrestricted labels. Storing the entire mathematical source does not restore the missing learning law.

It follows that a theory-only construction cannot be proved to recover these actual mastery facts from the present assumptions. A different mathematical definition of “skill” can be proposed, but proving that it represents heuristics whose application becomes automatic still requires the missing connection. The independence proof must not be replaced by the researcher's selection of one convenient extension.

The additional premise would have to specify or justify, at minimum:

- what learner or execution state constitutes automatic application of a method;
- which training or mastery changes that state;
- how control, method selection, composition, and specialization affect residual work;
- why the resulting facts transport under the permitted presentation changes.

These are obligations on an extended theory of mastery. They are not values or conventions supplied by the mathematical theory being learned. No claim of a unique true skill partition or human prerequisite DAG follows until that bridge is established.

## 8. Decisions the revised briefs can use

### 8.1 A1 decision

For the stated source classes, require covariance under typed renaming and transparent definitions, with the supplied/required interface transported. This requirement follows from a proved identity of the mathematical methods after expansion.

Reject the raw participation policy that turns each transparent alias into another vertex. Carry forward the invariant indecomposable-generator construction on finite free acyclic method categories as a mathematical candidate, with its scope explicit. Carry forward finite-table contextual equality for behavior at the stated task interfaces. Neither candidate has yet been proved to coincide with automatic heuristic units.

For arbitrary choices, derive the full admissible relation and its continuation guards. A selected choice must be carried as choice data, or a selector theorem must be proved. For theory relationships, require an actual method/interface translation or retain the admissible family of lifts.

### 8.2 A2 decision

Preserve application conditions, the initially available data and evidence, the demanded result/proof/witness, and the side conditions for composition. These distinctions are justified by the theory and the actual task, independently of B1's partition.

Reject signature-only encodings that cannot determine legal inference, and reject interfaces that identify calls with different required applicability answers. Do not claim these arguments forbid every graph with a grouped vertex. Typed ports provide a proved compatibility construction.

Use the same distinction to test B2: a needed premise, a selected procedure's call, an unavoidable call in every realization, and a learned prerequisite are different relations. The first three can be derived relative to stated mathematical and operational inputs. Proposition 8 prevents identifying them with the fourth without an additional premise.

### 8.3 Effective scope

The positive finite constructions are executable: compare finite partial tables, enumerate finite paths, expand acyclic definitions, and recover their indecomposable factors. The task structure for a general effectively presented theory can instead be infinite, and exact contextual equality need not be decidable.

Here is a direct limit, even for total programs on natural-number inputs. For any program \(e\), let

\[
b_e(n)=
\begin{cases}
1,&e\text{ halts within }n\text{ steps on its fixed input},\\
0,&\text{otherwise}.
\end{cases}
\]

Each \(b_e\) is total because it performs a bounded simulation. It equals the constant-zero function on every input exactly when \(e\) never halts. A procedure deciding exact equality for all these total programs would therefore decide halting.

Such a halting decider cannot exist: if \(H(c,x)\) decided whether program \(c\) halts on input \(x\), form \(D(x)\) that loops when \(H(x,x)\) says “halts” and halts otherwise. Applying the proposed decider to \(D\) on its own code contradicts its answer in either case. Thus no general terminating equality procedure exists on any source class admitting this construction and observing every returned value.

This limit does not affect the finite algorithms proved above. It establishes why an unrestricted effective B1 construction cannot be claimed without a narrower source class or additional structure.

### 8.4 What is resolved, and what is not supplied

| Requirement | Resolution |
| --- | --- |
| Derive method conditions and composition from the theory | All typed relation modes and open proof contracts; explicit composition guards |
| Handle arbitrary choices without a researcher-selected convention | Admissible families, the stabilizer criterion, and choice-dependent continuation |
| Compare presentations and theory relationships | Renaming/definition proofs; typed method translations and their lift obligations |
| Judge named procedures and expansions under B1 | Raw participation fails; intrinsic-generator repair proved on the free acyclic class |
| Include reasoning with an operation | Equality reflection through injectivity, distinguished from value evaluation |
| Test an actual B1 identification | Extensional dot-product identification; precise richer-interface separation |
| Account for complete graphs | Signature-only and mode-erasing impossibility results; a uniform grouped construction that passes |
| Ground the coverage cases | Derivations or input-insufficiency proofs for all six cases |
| Explain what B2 may infer | Boundary-specific evidence/use dependencies, with an explicit sufficient closure theorem |
| Derive actual automaticity or work saved solely from the mathematical theory | Impossible from the stated premises, by two compatible extensions with different answers |

The remaining missing ingredient is now a proved absence of determining information, not an unresolved selection among graph conventions. The broader charter's optimality and construction requirements cannot be completed from this input by silently choosing that ingredient. A1–A2 have supplied the invariant mathematical structure, the valid rejection tests, and the exact obstruction to the stronger claim.

## 9. Verification and sources

### Verification

The companion file, [verify_heuristic_resolution.py](https://chatgpt.com/library?file_id=libfile_fde3_f-abec38cc7b7c81918a3a4ad4db5ebdad_0229381dbd588191a49f76569cbe5ff1&account_id=personal), is a complete Python program using only the standard library. Run it with Python 3.10 or newer. It prints a JSON report and exits unsuccessfully if an assertion fails.

Its finite checks cover transparent expansion and its participation failure/repair, intrinsic generators, typed partial-function contexts, admissible-choice composition guards, and the symmetry obstruction. It also implements the grouped finite-monoid interface with a symbolic equality-proof checker, and checks the two work models. The universal statements rest on the proofs above; finite enumeration is an independent check of instances.

The completed run returned “all assertions passed,” with these counts:

| Verification | Completed checks |
| --- | ---: |
| Increasing DAGs on zero through four vertices | 76 |
| Transparent composite-name extensions | 74 |
| Expansion/composition equations | 1,698 |
| Support inverse-image equations | 297 |
| Indecomposable-generator checks | 150 |
| Typed partial-map equivalence pairs | 115 |
| Expanded-composite context checks | 26,035 |
| Contract pairs with composition guards | 2,401 |
| Admissible realization pairs | 4,096 |
| Finite-monoid evaluation certificates | 66 |
| Symbolic cancellation assignments | 316 |
| Relabeled evaluation checks | 54 |
| Invalid certificates or calls rejected | 6 |
| Residual-work monotonicity checks | 2,688 |
| Own-training zero-work checks | 896 |
| Equal-output checks across the two work models | 1,344 |

The symbolic cancellation implementation requires no variable-value assignment and makes zero calls to the value evaluator. Its finite source-law verification is performed when the interface is constructed. The work-model tests enumerate all 64 subsets of the six nonempty words of length at most two over a two-letter method alphabet.

### Task sources

- [A1-source-equivalence(2).md](https://chatgpt.com/library?file_id=libfile_fde3_f-8dd55b9891088191889bf3c2f850eeda_0229381dbd588191a49f76569cbe5ff1&account_id=personal): the revised A1 brief.
- [A2-required-distinctions(2).md](https://chatgpt.com/library?file_id=libfile_fde3_f-550a2e9877e88191b7319d5ab375fb72_0229381dbd588191a49f76569cbe5ff1&account_id=personal): the revised A2 brief.
- [questions.md](https://chatgpt.com/library?file_id=libfile_fde3_f-165a296288308191a72f59c47d53e76c_0229381dbd588191a49f76569cbe5ff1&account_id=personal): the supplied stage review, especially its warning that proposition-grouping results do not by themselves transfer to operation mastery.
- [B1-skill-coverage.md](https://chatgpt.com/library?file_id=libfile_fde3_f-c72687db3d5c81918af64b2d255db7d6_0229381dbd588191a49f76569cbe5ff1&account_id=personal): the supplied six coverage cases and their stated limits.

The derivations in this response do not rely on the curriculum pages as evidence of actual prerequisite edges or automaticity.

### Checked project definitions

- [Issued B1: Skills and equality](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e21d80a4e7132ce0cb2356b0042675246b7491f9/docs/research/open/B1-skills.md).
- [Issued B2: Prerequisites](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e21d80a4e7132ce0cb2356b0042675246b7491f9/docs/research/open/B2-prerequisites.md).
- [Research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e21d80a4e7132ce0cb2356b0042675246b7491f9/docs/research/charter.md).
- [Completion standard](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e21d80a4e7132ce0cb2356b0042675246b7491f9/docs/research/completion.md).

All mathematical results asserted here are accompanied by their derivations or countermodels. The reported finite implementation checks are reproducible in the companion program.


