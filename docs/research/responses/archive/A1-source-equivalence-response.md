# A1: theory-derived contracts, procedures, and the limits of finite coverage

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Status

**The attached brief is not fully resolved.** The results below close a larger finite case than the earlier inference-rule and input–output results: they cover every terminating causal procedure on specified finite input types, relative to an explicitly retained operational interface, and preserve its recorded recognition, choice, calculation, intermediate outputs, and resumption behavior. A second theorem covers one method uniformly on words of every finite length when its future behavior has a finite sufficient memory. The response also characterizes the choices, compares source accounts on identical inputs, and gives exact tests that A2 and A3 can use.

The remaining obligation is not another enumeration of finite rules. It is a source-to-procedure result showing that the operational distinctions needed by the intended skill definitions have all been obtained from the theory, including common methods on unbounded families beyond the finite-memory class. No argument below establishes that every heuristic contemplated by the charter has either proved scope, or that a mathematically defined operation is already available as an elementary computation. Section 14 states the remaining obligations precisely. They are not presented as impossible.

This response addresses `A1-source-equivalence(6).md` as issued. The linked [charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/charter.md), [A2](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A2-routine-work.md), and [A3](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A3-skills.md) were read on 6 December 2026. A2 and A3 remain research questions; this response does not treat a proposed account of automaticity as an established premise. The four reviews cited in the attachment are listed in the references.

## 1. The mathematical input and the claim to be proved

A finite consequence theory is a pair

\[
T=(J,C),\qquad C:\mathcal P(J)\longrightarrow\mathcal P(J),
\]

where \(J\) is a finite set of judgments and \(C\) is extensive, monotone, and idempotent. Write \(K\vdash_T q\) for \(q\in C(K)\). A finite definite-Horn rule list presents this theory when its forward-chaining closure is \(C\).

The judgments remain distinct even when they entail one another. This is necessary for questions about which judgment is initially given and which different judgment is produced. Section 11 proves that quotienting mutually entailing judgments can erase that distinction.

A source isomorphism \(f:T\cong T'\) is a bijection \(f:J\to J'\) such that

\[
f(C(K))=C'(f(K))\qquad(K\subseteq J).
\tag{1}
\]

The construction will respect these isomorphisms and changes of Horn rule list that leave \((J,C)\) unchanged. It does not assume that every equivalence of mathematical theories preserves procedural work.

Three separate claims must be distinguished:

1. **Contract coverage:** account for the mathematical questions, witnesses, and intermediate results that can be stated using the finite source.
2. **Procedure coverage:** account for how a method recognizes, chooses, computes, exports results, and continues.
3. **Skill justification:** determine which of that work can become routine and which procedures should count as the same skill.

The earlier finite-relation result establishes a version of the first claim. Sections 4–7 establish a relative version of the second. Section 10 supplies exact inputs and tests for the third, without claiming that validity or termination proves automaticity.

The principal positive result is the following.

**Finite procedural coverage theorem.** Fix a finite consequence theory, finite source-derived input and output types, and an explicit finite operational interface. Consider a causal procedure whose initial local state depends only on the supplied information, whose steps have finite branching, and whose every maximal legal execution path terminates. In particular, no fairness or eventual-response condition discards an otherwise legal infinite path. Record the computation events and intermediate exports that the comparison is required to preserve. There is a finite decorated controller with the same recorded runs, choice points, exports, and resumable calculation states. The construction handles all inputs with one controller. Its correctness and its finite behavioral comparisons are decidable. Source isomorphisms transport the entire construction, including its interface choices.

This theorem is proved in Section 7. Its interface and finite-input hypotheses are material; they are not consequences of the finiteness of \(J\).

## 2. Derive target uses before deriving procedures

Define the minimal-premise relation

\[
\begin{aligned}
\operatorname{Prime}_T(P,q)\iff {}&q\notin P\ \land\ q\in C(P)\\
&{}\land\ \forall P'\subsetneq P\;q\notin C(P').
\end{aligned}
\tag{2}
\]

This includes \(P=\varnothing\) when \(q\) is a fact. The following contracts depend only on \(C\); none mentions a skill, a routine, or a chosen set of candidate methods.

| Mathematical use | Initial mathematical data | Correct result or condition | Independent use of the result |
|---|---|---|---|
| Infer a judgment | \(K,q\) | \(q\in C(K)\) | Add \(q\) to an argument and continue by any applicable method |
| Verify applicability of a proposed rule | \(K,P,q\) | \(\operatorname{Prime}_T(P,q)\land P\subseteq K\) | Decide whether to use this rule |
| Find a support | \(K,q\) | Return \(P\) satisfying the preceding condition | Inspect, retain, or use the support |
| Find all supports | \(K,q\) | Return exactly all such \(P\) | Compare alternative justifications |
| Offer a next move | \(K\) | Return \((P,q)\) with \(\operatorname{Prime}_T(P,q)\), \(P\subseteq K\), \(q\notin K\) | Select, decline, or postpone that inference |
| Propose missing premises | \(K,q,P\), with \(\operatorname{Prime}_T(P,q)\) | Return \(P\setminus K\) | Adopt some or all of these as subgoals |
| Test premise redundancy for a goal | \(K,q,p\), with \(p\in K\) | Decide \(q\in C(K\setminus\{p\})\) | Simplify a proposed justification |
| Produce several intermediate judgments | \(K,Q\) | Establish \(Q\subseteq C(K)\) | Use any selected member of \(Q\) later |
| Certify nonentailment | \(K,q\) | Return \(F\) with \(K\subseteq F=C(F)\) and \(q\notin F\) | Reject this consequence claim or revise premises |

The optional offer is deliberately distinct from executing the offered inference. Its output satisfies a mathematical contract even if the argument proceeds differently.

These contracts can be partial. In particular, the support-finding row is guaranteed a result on \(q\in C(K)\setminus K\); when \(q\in K\), a minimal support excluding \(q\) need not exist. A total finder returns a separately tagged `NoSuchSupport` exactly when its witness relation has an empty fiber. This is distinct from `NotEntailed`.

**Proposition 1 — inference and countermodel completeness.** If \(q\in C(K)\setminus K\), there is a \(P\subseteq K\) satisfying (2). Also,

\[
q\notin C(K)
\quad\Longleftrightarrow\quad
\exists F\;[K\subseteq F=C(F)\ \land\ q\notin F].
\tag{3}
\]

**Proof.** Choose an inclusion-minimal member of the finite nonempty family \(\{P\subseteq K:q\in C(P)\}\). Since \(q\notin K\), the chosen \(P\) does not include \(q\). For (3), if \(q\notin C(K)\), take \(F=C(K)\). Conversely, \(K\subseteq F=C(F)\) implies \(C(K)\subseteq F\), so \(q\notin F\) implies \(q\notin C(K)\). ∎

Equation (3) is a statement about nonentailment. It is not a derivation of a negated judgment in a definite-Horn language.

The grounds for examining the rows are their effects on mathematically specified reasoning: establishing a consequence, supplying its evidence, identifying a legal next action, decomposing its requirements, or certifying its failure. Their validity is derived before deciding whether any one procedure realizing them is a skill. The rows are examples of contracts, not a claimed exhaustive enumeration of procedures.

### 2.1 A complete finite contract family

Form the finite relational structure with sorts \(J\) and \(\mathcal P(J)\), membership, and the graph of \(C\). Finite products, disjoint sums, and powersets give further finite data types. Parameters, when used, are explicit arguments. On a fixed pair of such types \(X,Y\), consider every relation \(R\subseteq X\times Y\) preserved by source automorphisms.

**Proposition 2 — finite definability.** On each such interpreted finite structure, a parameter-free relation is definable by a first-order formula exactly when it is invariant under automorphisms.

**Proof.** Every formula is preserved under automorphisms. Conversely, enumerate the elements of every finite sort by variables. Specify distinctness, exhaustion of each sort, and every true and false basic relation instance. Existentially quantify this complete diagram while tying the free variables to a chosen tuple. Its realizations are exactly that tuple's automorphism orbit. A finite disjunction defines any union of orbits. Every invariant relation is such a union. ∎

For powerset sorts, the membership relation ensures that an automorphism is the induced action on subsets. For disjoint sums and products, use their constructor/projection relations. Parameters are handled by treating them as additional input coordinates; fixing a parameter replaces the automorphism group by its stabilizer.

This proves completeness for finite, source-definable **contracts**. It does not equate two procedures that satisfy the same contract. It also does not infer that every invariant relation is pedagogically useful; A3 and the later selection problem must make those judgments.

## 3. The finite data types do not impose an unexplained narrow vocabulary

Let \(G=\operatorname{Aut}(T)\). A finite set with a \(G\)-action describes how a finite data type is relabeled when the source is relabeled.

**Proposition 3 — finite type coverage.** Every finite \(G\)-set embeds equivariantly into a finite disjoint sum of powersets of \(J^n\), where \(n=|J|\).

**Proof.** Let \(E\subseteq J^n\) be the set of enumerations of \(J\). Every stabilizer of an element of \(E\) is trivial: an automorphism fixing every entry fixes every judgment. For a transitive \(G\)-set \(G/H\), choose \(e\in E\) and define

\[
gH\longmapsto\{gh\cdot e:h\in H\}\subseteq E.
\]

Equality of these subsets is equality of left cosets because the action on \(e\) is free. The map is equivariant and injective. Decompose an arbitrary finite \(G\)-set into its transitive orbits and use a different disjoint-sum tag for each orbit. If \(J=\varnothing\), then \(G\) is trivial and finite sums of the singleton type suffice. ∎

No embedding must be selected. Enumerating all embeddings preserves the choices. Equivalently, enumerate finite \(G\)-sets of size \(m\) by enumerating homomorphisms \(G\to S_m\), for \(m=0,1,\ldots\).

This is an expressive completeness result for finite auxiliary data. It does not establish the effort required to construct or inspect those data.

## 4. Derive the family of information interfaces, not a privileged interface

A task relation specifies possible complete mathematical inputs \(x\in X\). It does not specify how those inputs are supplied to a procedure.

A finite information interface consists of:

- An initial-information map \(i:X\to I\).
- A finite set \(E\) of test instructions.
- A finite reply set \(A_e\) and a map \(f_e:X\to A_e\) for each \(e\in E\).

The next instruction may depend on \(i(x)\), stored calculation state, and replies already received. It may not inspect \(x\) through an undeclared route. Different instructions may have the same mathematical map; instruction identity and implementation are not quotiented by equality of maps.

Every finite-valued observation factors through a partition:

\[
X\xrightarrow{q_f}X/\ker f\xrightarrow{\bar f}\operatorname{im}(f),
\tag{4}
\]

where \(\bar f\) is a bijection. Thus all partitions of \(X\) classify the possible information disclosed by deterministic observations, up to renaming replies. All finite interface tables can be enumerated. Relabeling \(X\) transports the partitions, maps, and all their alternatives.

This derives a complete family of mathematical observation choices. It does **not** assert that a test is physically supplied, requires one computational action, or becomes effortless. In particular, three data must remain distinct:

1. The graph of a mathematically defined function.
2. A stored table or index for evaluating it, together with how that table is supplied or built.
3. A procedure implementing an evaluation, including the observations and calculations it performs.

If the candidate uses a precomputed table of all minimal supports, its initial requirements must name that table. If the table is not initially supplied, its construction is part of the method. Two compared methods must use the same starting information and the same supplied facilities.

### 4.1 Soundness under partial information

After initial value \(i(x)\) and replies \(a_1,\ldots,a_k\) to instructions \(e_1,\ldots,e_k\), the compatible inputs are

\[
W=\{x':i(x')=i(x),\ f_{e_j}(x')=a_j\ (1\le j\le k)\}.
\tag{5}
\]

For a contract \(R\subseteq X\times Y\), an emission of a specified \(y\) at this history is sound exactly when

\[
W\subseteq R_y,\qquad R_y=\{x:R(x,y)\}.
\tag{6}
\]

The equivalence follows because the procedure cannot distinguish members of \(W\) from the information acquired so far. A public choice or additional recorded internal state refines the history as appropriate.

Equation (6) is an informational correctness test, not a work measure. When all inputs are given, \(W\) can already be a singleton although a proof, calculation, or data structure still has to be produced. Section 6 therefore retains calculation states and actions in addition to \(W\).

### 4.2 Exact comparison of query power

Write \(\pi_0\) for the initial partition and \(\mu_f\) for the partition disclosed by each available test in an interface \(Q\). Let \(\lambda\) be the partition disclosed by another proposed test. Write \(\alpha\preceq\beta\) when \(\alpha\) is finer than \(\beta\).

**Proposition 4 — finite query simulation.** A finite adaptive query procedure using \(Q\) computes the \(\lambda\)-answer on every input exactly when

\[
\pi_0\wedge\bigwedge_{f\in Q}\mu_f\preceq\lambda.
\tag{7}
\]

**Proof.** If two inputs agree initially and on every available test, induction on query history shows that every adaptive procedure receives the same replies on both. Therefore it cannot return distinct \(\lambda\)-answers. This proves necessity. For sufficiency, query every available test; the resulting joint partition cell lies in one \(\lambda\)-cell by (7). ∎

Equality of the joint partitions therefore means equal finite query power. It does not mean equal recognition work. Substituting a query tree for one test inserts the tree's actual queries. Those queries may also disclose independently usable information that the original test did not export. A2 must see this difference.

## 5. What can and cannot be chosen invariantly

Choices may depend on the complete input already supplied. The relevant group is consequently the stabilizer of that input, not necessarily all of \(G\).

**Proposition 5 — exact selector criterion.** Let finite \(G\)-sets \(X,Y\) and an invariant relation \(R\subseteq X\times Y\) be given. An equivariant function \(s:X\to Y\) with \(R(x,s(x))\) exists exactly when, for every \(x\), the allowed set \(R_x\) has an element fixed by

\[
G_x=\{g\in G:gx=x\}.
\tag{8}
\]

**Proof.** If \(gx=x\), equivariance requires \(gs(x)=s(gx)=s(x)\). Conversely, choose one \(x\) per orbit and a \(G_x\)-fixed \(y_x\in R_x\). Define \(s(gx)=gy_x\). If \(gx=hx\), then \(h^{-1}g\in G_x\), so the value is independent of that choice of group element. ∎

This distinguishes four conclusions:

- The admissible relation and the set of all its solutions are determined.
- An invariant solution may fail to exist.
- Several invariant solutions may exist.
- A chosen solution can be retained as a parameter and transported.

Having several solutions does not, by itself, prove that no other justified criterion can prefer one. Having no invariant solution proves that no deterministic selector satisfying this specific invariance condition exists. Returning all choices or changing the input can avoid that obstruction.

An algorithm that uses an arbitrary order can be included by carrying the order as an explicit parameter. The family of all such parameters is invariant even when no particular parameter is invariant. The order-binding operation is part of applying the family; it is not silently credited as routine.

For completeness, the obstruction can apply to Horn bases themselves. For any \(n\ge3\), take an \(n\)-judgment theory with \(C(\varnothing)=\varnothing\) and \(C(K)=J\) for every nonempty \(K\). Its minimal-premise rules are all \(n(n-1)\) directed implications between different judgments, and \(S_n\) acts transitively on them. An invariant rule subset is therefore either empty or the entire set. The empty set is not complete; the entire set is not inclusion-minimal because a directed cycle is already complete. Thus no inclusion-minimal complete basis is invariant. Keeping all such bases avoids selecting an impossible invariant member.

## 6. Candidate procedures with explicit work

For every finite contract and interface, construct all finite decorated controllers. A controller has a finite set \(M\) of calculation states, an initialization map from initially supplied data, and instructions of the following forms:

| Instruction | Recorded behavior |
|---|---|
| `Ask e` | Record the test identity, receive its reply, and branch to a specified state |
| `Calculate a` | Record a specified internal action and the resulting stored data |
| `Emit y` | Make \(y\) independently available under its declared contract, then continue |
| `Offer y` | Make a valid proposed action available without performing it |
| `Choose B` | Expose a finite set of continuations and record the selected continuation |
| `Yield v` | Export \(v\) and permit suspension and later resumption |
| `Stop y` | Terminate with the declared result |

This table is a finite instruction format, not a list of psychologically elementary acts. In particular, `Calculate a` must retain the chosen operation's meaning and, when its internal work matters, its implementing controller. An unexplained instruction named `FindPremises` does not discharge the premise-finding requirement.

The transition data specify exactly what each instruction can read, what it changes, and what it exports. Finite values may be encoded by finite sets as in Section 3. Unobservable implementation steps need not be interpreted as mathematical achievements, but their identities and order are retained if the A2 comparison concerns them.

All assertions and exports are checked against their theory-derived contracts on every reachable pair \((x,m)\). Choice ownership is retained: a choice made by the user is different from a choice made by the procedure or its environment. No commitment to eventual completion of a larger argument is required for `Offer`, `Emit`, or `Yield`.

### 6.1 Intermediate results and residual methods

At a resumable state \(m\), retain:

- The values that have already been supplied or calculated.
- The outputs already made independently available.
- The continuation starting at \(m\).
- The precondition under which that continuation is sound.

An external continuation can consume an exported value and ignore the rest of the original method. Thus a method that helps without finishing a problem remains observable.

This does not declare every instruction a skill. It preserves the evidence A3 needs to decide whether an independently invocable fragment qualifies. If an internal step requires a particular stored invariant, its invocable version must require that invariant; it is not advertised as usable from less information.

For a finite product of possible initial registers, one can also enumerate every subset of registers sufficient to determine the continuation behavior. Test a subset \(B\) by checking that every two admissible states agreeing on \(B\) have equivalent continuations under the selected behavioral comparison. Inclusion-minimal sufficient subsets can then be enumerated. This determines sufficient data **relative to the register interface and equality test**; it does not determine the effort of obtaining those data.

### 6.2 A canonical family rather than one assumed method graph

For each finite size, enumerate all finite data types, interface tables, controller tables, action interpretations, and contract assignments; keep those satisfying the finite typing, causality, and soundness checks. Include every choice parameter and every transport of it. When a candidate is presented by a program in a specified effective language, retain its one program, control-location labels, and parameter-binding procedure, together with finite execution certificates connecting that program to the controller on the declared finite input domain. Programs and finite certificates can also be enumerated, and each certificate checked. Denote the resulting family by

\[
\mathfrak E(T).
\tag{9}
\]

No elementary-method graph is selected in advance. The finite graphs are generated as descriptions of candidate procedures, and their assertions are constrained by \(T\). The family is countable and effectively enumerable when \(C\) and all finite tables are explicit. It is generally infinite because controller size is unbounded.

Here enumeration uses finite codes for sets, tables, annotations, programs, and parameter data, up to the retained relabelings. It does not enumerate literally all sets with arbitrary element identities. If a finite semantic value is assigned a code, the interpretation of that code is retained. Every implementation whose internal behavior is claimed to be checked must be expanded into the explicit finite configuration graph. An opaque primitive or an implicit unbounded call stack does not meet that condition; finite checking establishes no claim about its unexpanded internal computation.

The enumeration alone is not the coverage argument. That argument must start with a target procedure described independently of membership in \(\mathfrak E(T)\).

## 7. Coverage proved independently of the controller syntax

### 7.1 Independent target class

Fix a finite initial input domain and a finite operational interface. A target calculation is a sequential procedure satisfying:

1. Initialization factors through the initial-information map \(i:X\to I\). Its next action depends only on procedure-local control and registers, initially supplied data, and replies already received. A query continuation depends on the declared reply, not on the latent complete input.
2. Each performed step and each interaction has finitely many possible successors.
3. Every maximal path allowed by the stepwise interaction rules terminates. An infinite path whose every finite prefix is legal counts as an admitted path. There is no additional fairness or eventual-stop restriction that removes such paths.
4. Its mathematical assertions and exported witnesses satisfy their contracts.
5. Every action, decision, and intermediate value whose use is to be preserved is specified in its execution semantics.

The definition does not refer to the proposed controller language. The procedure may have loops, recursion, or a language permitting unbounded memory. The hypotheses concern its actual behavior on the admitted inputs.

**Theorem 6 — exact finite compilation.** Every such target calculation has a finite controller in the corresponding family (9), preserving the order and multiplicity of recorded actions, replies, choices, outputs, and resumption points. A single controller handles all admitted inputs.

**Proof.** For a deterministic noninteractive procedure, there are finitely many admitted inputs and one finite execution for each. Their union uses finitely many local configurations and transitions. Restrict the original transition law to those configurations, retaining their data, instruction labels, and output annotations. The initial-state map remains the original map from \(I\); query transitions remain indexed by the declared replies. The compiler must not put the latent input \(x\) into the method's local state or select a separate execution tree using \(x\). Causality ensures that identical local states and supplied replies receive the same permitted next instruction. This gives the required controller without any additional input access. In particular, the construction does not replace a multi-step run by its final result.

For finitely branching interaction, form the tree of finite execution prefixes for each initial input. If such a tree had infinitely many vertices, some child of its root would have infinitely many descendants. Repeating that choice gives an infinite branch, contradicting termination of every admitted run. Thus every tree is finite. Their finite union gives a controller, either directly or by identifying prefixes with the same original configuration and continuation law. Branch ownership and selected replies remain recorded.

At a preserved suspension boundary, restarting from the corresponding state reproduces the original continuation. Export annotations are copied, so any external use of an intermediate result remains possible. Every preserved assertion was correct in the target procedure and remains correct. ∎

The proof explains why a procedure is reusable across the admitted inputs: it retains one transition law, not one unrelated successful answer per input. If the procedure has a finite program or schema, retain that program and its parameter-binding procedure as well as the finite controller. The restricted controller alone need not identify the original generic program outside the admitted domain.

### 7.2 What is effective

Given an executable deterministic procedure promised to terminate on every input of a finite domain, run all those inputs until completion and collect its reachable transitions. This halts under the promise. The analogous exhaustive exploration works for interactions when terminal status and a complete finite list of legal successors are computable at each configuration and every maximal legal path terminates. A merely computably enumerable finite successor set is not enough: its enumeration need not announce that it has finished. Deciding the termination promise for arbitrary program input is a different problem.

Given an explicit finite controller and an explicit finite-state protocol for any stateful environment, no promise is needed to check safety or termination: explore their finite product with semantic inputs. Under the same maximal-path convention, an infinite run exists exactly when a reachable nonterminal directed cycle can be repeated. Choice-sensitive winning questions can likewise be solved on the finite game graph once choice ownership is specified. A permitted suspension can end an invocation with an explicit resume record; the theorem does not require the caller eventually to resume it.

### 7.3 What this coverage does not prove

The theorem preserves the supplied execution semantics. It does not infer that these are all distinctions that matter to mastery. If a test implementation was omitted from that semantics, compilation cannot recover it. If the input family consists of arbitrarily long terms or histories, its finiteness hypothesis does not hold. If a generic method ranges over theories of unbounded size, a separate controller for each theory does not identify that method.

Those are limits of the theorem, not grounds for excluding those uses from A1.

## 8. Compare rival source accounts on the same inputs

Fix \(T\), the contract, the initial data, and the operational interface before comparing the following accounts.

| Account | What it derives | What it retains | What it cannot recover without further data |
|---|---|---|---|
| All valid input–output relations | Source-definable contracts | Applicability as a relation and possible outputs | Recognition procedure, execution order, intermediate calculations, choice timing |
| All minimal-premise implications | Relation (2) | Exactly which premise subsets suffice minimally for one new conclusion | How those premises are found, optional offers, implementations with the same rule |
| A minimal generating family | A chosen complete Horn basis | Consequences and derivations in that basis | Omitted direct uses without introducing additional steps; a canonical basis can fail to exist |
| Proof derivations | Derivation structures over specified valid rules | Premise dependencies and intermediate judgments | Work outside the derivation notation, including input inspection and strategy selection |
| Information-query strategies | Interface maps and causal query histories | Which information is acquired, in what recorded order | Internal computations having the same observations |
| Decorated controllers | The full finite family (9) | Recorded recognition, calculation, choice, exports, and continuation | Unrecorded primitive implementations and generic methods outside the finite domain |

The range is organized by what an account observes: results, justification, acquisition of information, and execution. It is not an assertion that these names exhaust all possible formalisms. An alternative formalism can be compared by translations preserving these same observations.

### 8.1 Exact loss when a basis omits a minimal rule

Suppose \(B\) generates \(C\), every rule in \(B\) has minimal premises, and \((P,q)\) is a minimal-premise rule omitted from \(B\). Starting from exactly \(P\), any \(B\)-derivation of \(q\) must first produce a judgment different from \(q\).

**Proof.** If the first new judgment were \(q\), the applied rule would have antecedent \(A\subseteq P\). Minimality of \(P\) forces \(A=P\), so that rule would be \((P,q)\), contrary to omission. ∎

Thus the basis preserves final derivability but inserts intermediate work. The omitted valid direct implication remains a candidate; there is no basis for declaring its recognition or execution effortless merely because the implication is valid. Conversely, the inserted intermediate result can be independently useful. Neither difference can be erased on the ground that final conclusions agree.

### 8.2 One comparison separating the procedural accounts

Consider the theory on \(\{a,b,c,d,e\}\) generated by

\[
\{a,b\}\Rightarrow d,\qquad
\{b,c\}\Rightarrow d,\qquad
\{d\}\Rightarrow e.
\tag{10}
\]

The semantic input is \(K\subseteq\{a,b,c\}\). Both methods initially have the same public task, the same theory, no membership replies, and exactly the same three membership tests. Both must report whether \(e\in C(K)\).

Method \(L\) tests \(a\), then \(b\) if needed; if \(\{a,b\}\) is unavailable, it tests only the still-unknown data needed to decide \(\{b,c\}\). Method \(R\) makes the symmetric choice, testing \(c\) before testing \(b\) and then the still-unknown data for \(\{a,b\}\). Both implement

\[
e\in C(K)\iff b\in K\ \land\ (a\in K\lor c\in K).
\]

On the same input \(K=\{a,b\}\), \(L\) makes two membership tests and \(R\) makes three. On \(K=\{b,c\}\), the counts reverse. These counts concern interface calls, not human effort.

After finding a support, either procedure can offer the applicable inference without using it. If it is used, the procedure can emit \(d\) and yield; an external continuation may use \(d\) without asking for \(e\). Alternatively it can apply the valid minimal-premise implication directly to \(e\), without first exporting \(d\).

This single comparison establishes three distinctions on fixed inputs and facilities: same entailment relation with different recognition work; a useful offer without execution; and a useful intermediate result without completion. The semantic-relation account identifies the decision outputs of \(L\) and \(R\). The proof account distinguishes the derivation via \(d\) from a direct valid implication but does not, by itself, record their membership tests. The decorated controller retains all of them. The example is not used as a benchmark for unrelated claims.

### 8.3 A precise equivalence test for rival procedural languages

Two procedural accounts are equivalent for a declared observation family when there are translations in both directions that preserve the same initial data, choice parameters, recorded events, exported values, and resumption behavior, with each round trip equivalent to its starting method under that observation family.

Encoding a controller by a finite table and encoding the same table as exhaustive case analysis meet this test when the case-analysis encoding is interpreted as a description of the original instructions. An implementation that actually executes extra comparisons is different: those comparisons must be retained. Translation of an inference into a longer derivation likewise proves consequence preservation, not this stronger equivalence.

A later A2 result could justify ignoring a particular coordinating or recognition action under a fixed preparation. Until that result is proved, the translations retain it.

## 9. The exact handoff to A2

Each candidate is supplied with the following record:

\[
h=(\text{parameters},\text{initial data},\text{contract},
\text{recognizer},\text{controller},\text{exports},\text{resumptions}).
\tag{11}
\]

All interface and implementation choices are part of this record. The recognizer need not be invoked when its output is already given. Conversely, an applicability predicate alone is not advertised as a recognizer.

For an explicit finite candidate, A2 can determine:

1. Its mathematical applicability condition.
2. The data and facilities required before invocation.
3. Which tests recognize applicability from that starting information.
4. Which choices remain optional or require a reply from the caller.
5. Which computations execute the selected use.
6. What each intermediate export supplies and which continuations can use it.
7. What setup work was assumed already finished.

These are finite reachability and relation checks. To compare preparations, retain the same candidate and change only the explicitly specified routine abilities. No theorem here says that every terminating composition of routines is itself routine. It is exactly that disputed work that the candidate description must leave visible.

The output is therefore adequate for an A2 definition that is a function of this retained data. It is not a proof that every defensible account of ease must be such a function. That further adequacy statement belongs to the remaining coverage obligation.

## 10. What A3 can test, and what remains conditional

The issued A3 asks for qualification and equality proposals; it does not supply an already established predicate deciding automaticity. A1 cannot test an unspecified predicate. It can supply complete finite procedures and show precisely which proposed equalities are computable and what they forget.

### 10.1 Support in derivations

For a fixed finite controller family and rule-type labeling, let \(\mathcal D\) be its admitted finite runs or derivations. Define

\[
\operatorname{Supp}(r)=\{d\in\mathcal D:\text{a step of }d\text{ has type }r\}.
\tag{12}
\]

Equality of supports can be decided by searching for a derivation that uses one type but not the other. On a finite transition graph, add two Boolean flags recording whether the two types have been used; a reachable admitted endpoint with exactly one flag set is a separating derivation. If prefixes count as derivations, every reachable prefix is an admitted endpoint.

**Proposition 7 — independent invocation makes this equality discrete.** If every candidate type \(r\) has an admitted invocation using \(r\) and no other candidate type, distinct types have distinct supports.

**Proof.** That invocation belongs to \(\operatorname{Supp}(r)\) and not to \(\operatorname{Supp}(s)\) for \(s\ne r\). ∎

This is a consequence of the admitted derivations, not a proof that every distinct label is a distinct skill. In particular, source syntax can give two names to the same procedure. Support equality cannot eliminate that duplication under the proposition's hypothesis. A schema assigning several parameter values to one method must be retained explicitly if that common method is to be available to A3.

Omitting a permitted optional move from one derivation shows that it is not used in that derivation. It does not show that it is invalid, unusable, or incapable of being mastered.

### 10.2 Interchangeability under observations

For finite controllers with fixed input type and interface, there are distinct equality proposals:

\[
\text{labeled-state isomorphism}
\Longrightarrow
\text{strong bisimulation}
\Longrightarrow
\text{recorded-trace equality}
\Longrightarrow
\text{terminal-result equality}.
\tag{13}
\]

Make these comparisons separately for every same semantic input and choice parameter; do not union unrelated inputs' traces. This indexing is a comparison performed by the analyst and grants the method no additional input access. A decorated trace records the selected state-observation vector at every prefix, the action and reply labels, and any termination marker. Its observation vector includes exported values and choice ownership whenever those are tested by bisimulation. Each implication then follows by transporting runs. Finite isomorphism is decidable by enumerating bijections. Bisimulation is decidable by repeatedly deleting state pairs with incompatible observations or unmatched transitions until a fixed point is reached. Finite trace equality is decidable by the finite subset construction, followed by a product search for unequal acceptance. Terminal relations are computed directly.

For deterministic labeled controllers, meaning at most one successor for each transition label, these fully decorated, input-indexed trace and bisimulation comparisons agree on reachable behavior: a common action history reaches at most one state on each side, and equality of the continuation traces matches its observations and successors. Reply values are included in query-transition labels. Nondeterministic controllers can separate them because they may commit to a continuation at different times despite permitting the same complete traces.

To give one explicit contextual proposal, admit tests generated by state predicates, Boolean operations, and \(\langle a\rangle\varphi\), meaning that an \(a\)-transition can reach a state satisfying \(\varphi\). On finite graphs, agreement on all such tests is exactly strong bisimulation. One direction is induction on tests. For the other, a pair removed at a finite stage of the bisimulation computation has a distinguishing test constructed from the transition that caused its removal; finite conjunction rules out all matching successors. Thus this proposal has a decidable complete test family.

That is a defined observation proposal, not a claim that these modal tests are identical to all one-shot human uses. A3 must justify its observation choices by the work mastery is required to preserve. In particular, final-value contexts cannot distinguish different recognition procedures with the same final answer. Prefix and resumption observations can distinguish exported intermediate results that final-value contexts ignore.

### 10.3 Qualification is not inferred from these equalities

A sound controller, an easily checked controller, a terminating controller, and a controller that can be executed using currently credited routines are four different predicates. None, without further argument, is the charter's predicate that the heuristic's application can become effortless.

The finite construction covers every qualifying method **if** the proposed qualification ranges over the finite causal calculations of Section 7 and depends only on the preserved data. This conditional statement is useful, but it is not the independent justification that those hypotheses hold for all intended skills.

A1 need not solve A2 or select a final definition of skill before supplying candidates. The unresolved A1 claim is the adequacy of its use scope and retained distinctions for the definitions being compared. It is not the separate fact that A2's and A3's research questions remain open.

The same limit applies to join-irreducible capability states. Once a finite capability closure is supplied, its minimal join generators can be calculated. The construction here does not turn an arbitrary supplied capability closure into a theory-derived account of attainable mastery.

### 10.4 Shared work is available for inspection

Suppose two larger methods expose an identical resumable subprocedure under the same initial data and interface. A3 can test their subprocedure equality by any of (13), inspect the same applicability contract, and ask whether mastering it makes the same actions routine at the preparation being held fixed.

If only their final contributions agree, this does not establish a common procedure. If their common subprocedure qualifies, it can be recorded once while the distinct larger controllers remain distinct. Whether it qualifies is the outstanding A2/A3 justification, not something inferred merely from an overlap of outputs.

## 11. Presentation changes and collections of theories

### 11.1 Proven invariance

Under (1), transport every judgment, premise set, contract tuple, interface map, parameter, exported result, and calculation-state interpretation. For a map on a derived type, transport is conjugation by the induced bijections. An induction on a run proves that its transported controller has exactly the transported recorded run. Applying \(f^{-1}\) gives the inverse construction.

Consequently the contract family, finite coverage theorem, applicability conditions, selector criterion, and the finite equality tests are preserved. Different Horn rule lists computing the same \(C\) give the same semantic source family. If a candidate uses a particular rule list as an operational data structure, that list remains a candidate parameter and its construction or provision remains explicit.

### 11.2 Why stronger equivalences need additional proofs

**Proposition 8 — the closed-set lattice is insufficient for judgment-level uses.** There are finite closure theories with isomorphic closed-set lattices but different sets of independently named judgments and new one-premise inferences.

**Proof.** Let one theory have judgments \(p,q\), with each entailing the other and no facts. Its closed sets are \(\varnothing\) and \(\{p,q\}\). Let the other have a single judgment \(a\) and identity closure. Its closed sets are \(\varnothing\) and \(\{a\}\). Their closed-set lattices are isomorphic. The first has the new inferences \(p\Rightarrow q\) and \(q\Rightarrow p\), while the second has no new one-premise inference. ∎

This proves a limit on a specified weaker source equivalence. It does not prove that every meaningful mathematical equivalence must preserve judgment names. If a later construction discards these names, it must show that the corresponding uses and their work can still be recovered.

Likewise, a syntactic recognition method cannot be preserved merely by identifying terms with equal denotations. A derivation must retain or reconstruct the expression structure that the recognizer inspects. A bijection preserving closure is the present theorem's scope; general definitional, categorical, or Morita equivalence is not asserted.

### 11.3 Derive intertheory transfer candidates

For \(T=(J,C)\) and \(T'=(J',C')\), define

\[
\operatorname{Hom}(T,T')=
\{f:J\to J': f(C(K))\subseteq C'(f(K))\text{ for all }K\subseteq J\}.
\tag{14}
\]

This finite family is determined by the two sources and can be enumerated. Its members transfer consequences: \(q\in C(K)\) implies \(f(q)\in C'(f(K))\). Identities and compositions satisfy (14), by direct substitution.

It therefore grounds additional contracts: find such a map, check a proposed map, evaluate it on supplied premises, and transfer a consequence. Each has its own recognition and execution procedures. A map's existence does not make finding or applying it routine. A nonbijective sound map need not preserve minimal supports or distinguish source judgments; only the weaker consequence-preservation claim follows from (14).

For a finite collection of theories, retain all these map families and their compositions. If particular relationships are already specified, the input is a diagram of theories and maps, and isomorphisms of such diagrams must commute with those maps. This is extra input only when the actual maps are specified; it is not inferred from the list of theories alone.

There need not be an invariant selected alignment. For two separate \(n\)-element sets with identity closure, \(n\ge2\), every bijection is an isomorphism. A selected bijection \(f\) invariant under independent target relabelings would satisfy \(h\circ f=f\) for every target permutation \(h\). Surjectivity would force every \(h\) to be the identity, a contradiction. The family of all alignments remains invariant.

This treats logical transfer relationships on the finite-closure domain. Other mathematical relationships require a richer source and a corresponding preservation theorem; they are not excluded because (14) fails to express them.

## 12. Generic methods and effectiveness beyond finite invocation domains

### 12.1 Pointwise existence does not identify one method

Let \(K\subseteq\mathbb N\) be an undecidable set. For each fixed \(n\), a constant program returns the bit \(\chi_K(n)\). There is no single effective program that returns that bit from arbitrary \(n\). Hence

\[
\forall n\;\exists P_n\quad\not\Rightarrow\quad\exists P\;\forall n.
\tag{15}
\]

The same problem remains for isomorphism-invariant families: encode \(n\) by the size of a finite source. Each fixed source permits a constant answer, but invariance alone does not make the answers uniformly computable. A family of finite tables therefore cannot replace one parameterized method.

This uses the existence of undecidable sets; the classical source is [Turing, *On Computable Numbers, with an Application to the Entscheidungsproblem*](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf), §§8 and 11. The application (15) follows by the displayed argument.

### 12.2 A uniform theorem on unbounded finite input words

There is a positive extension beyond bounded input domains. The source gives the finite alphabet \(J\); its finite words \(J^*\) can supply premises in sequence. For a word \(w\), the whole-input consequence contract is

\[
\operatorname{Result}(w)=C(\operatorname{set}(w)).
\tag{16}
\]

The order and repetition of supplied judgments are presentation data. This account retains the sequential access convention and compares methods under that same convention; it does not declare it the only source-derived interface. A method may make a sound positive assertion after a prefix. A negative claim about the complete input waits for its explicit `End` marker.

Independently of transducer syntax, specify a causal behavior that produces a finite recorded action block after each received input symbol and a finite final block at `End`. The action blocks record actual recognition and calculation events, choices, and exports, with input boundaries retained. Internal implementations relevant to the comparison are expanded in these blocks. Include an initial block, which can, for example, establish facts in \(C(\varnothing)\).

Two histories \(h,k\) have the same **residual behavior** if every common continuation gives identical future recorded blocks, observed state values, permitted replies, and `End` behavior. Include protocol phase and initially supplied parameters in the histories. This is an equivalence defined by future uses, before choosing a finite state description.

**Theorem 9 — uniform finite-memory normal form.** Such a deterministic causal behavior has a finite transducer preserving all its recorded behavior exactly when its residual-behavior equivalence has finite index.

**Proof.** A finite transducer's current state determines its future blocks and `End` behavior. Histories reaching the same state are therefore equivalent, so there are at most as many residual classes as states.

Conversely, use the finitely many residual classes as states. The transition after input \(a\) sends \([h]\) to \([ha]\) and emits the behavior's block for \(a\) after \(h\). Equality of residual behavior makes both the emitted block and the successor class independent of the chosen history. The same argument defines the `End` output. The class of the empty history is the initial state, with the declared initial block. Induction on word length proves exact preservation on every finite word. This is one transition law for all lengths. ∎

This is a finite sufficient-memory condition on an independently specified behavior, not a definition of skill as membership in the candidate list. It also identifies the smallest number of states at input boundaries for that declared behavioral equality: any exact transducer must distinguish different residual classes, and the quotient transducer uses one state per class. Expanding an action block into separate internal transitions can require additional states between input boundaries.

The existence theorem does not let finite testing of a black-box procedure certify finite index. Effective extraction requires a supplied finite controller, a computable finite sufficient-memory description, or other effective information establishing the quotient. A finite-index promise alone is not used as an extraction algorithm here.

#### Verify all finite input lengths

For an explicit finite controller \(M\), track the source judgments already supplied, \(S\), and already established, \(K\). Initially \(S=K=\varnothing\). A `Read j` adds \(j\) to both. A `Claim q` requires \(q\in C(K)\) and adds \(q\) only to \(K\). Induction gives

\[
S\subseteq K\subseteq C(S),\qquad C(K)=C(S).
\tag{17}
\]

An offer with support \(P\) is checked by \(\operatorname{Prime}_T(P,q)\land P\subseteq K\); it does not change \(K\). Witnesses, missing-premise proposals, and other finite exports have their own contracts from Section 2. An `End` result is checked against the whole-input contract using \(S\).

Every read and recorded action updates the finite product

\[
M\times\mathcal P(J)\times\mathcal P(J)
\tag{18}
\]

and any finite protocol state. Search this product for a bad export or a bad `End` result. The search is exhaustive for **all finite words**, because induction on word length maps every input to a path in the product, and every reachable product state is reached by some legal finite input history. There is no cutoff on word length. Infinite input streams need not terminate; this result uses a finite-state invariant, not the universal-termination argument of Theorem 6.

For two deterministic finite controllers under the same interface, exact boundary-sensitive work equality is also decidable. Explore pairs of states; for each same next input, compare the full emitted blocks and move to the next pair. Compare initial blocks, observed values, and `End` behavior as well. A mismatch gives a finite distinguishing input; absence of a reachable mismatch proves equality by induction on input length. Boundary markers are essential: equality after erasing them is a different comparison, particularly for methods that delay outputs.

Finite external choices can be treated as explicit reply symbols with a finite protocol. An input legal for one method and illegal for another must be distinguished, for example by an explicit refusal event. This does not cover unrecorded nondeterminism or arbitrary stateful environments.

A source isomorphism acts letter by letter on words and transports the action records and the sets in (18). Induction on the input length gives the transported behavior. The resulting bijection on histories preserves residual equivalence, its finite-index condition, and the verification and equality judgments.

#### A complete generic method derived from closure

The following method is specified uniformly for every finite closure table \(C\), every supplied enumeration \(\lambda\) of \(J\), and every word length. Its initial requirements include that table and enumeration; constructing the table from a Horn presentation is additional work if it is not supplied.

Maintain the sets \(S\) of read judgments and \(E\) of asserted judgments. Initially both are empty. Perform a scan initially and after each `Read j`, which first updates \(S\) to \(S\cup\{j\}\). In a scan, visit every \(q\) in the carried order \(\lambda\); record the test \(q\in C(S)\). Whenever the test is true and \(q\notin S\cup E\), emit `Claim q` and add \(q\) to \(E\). At `End`, return the stored set \(S\cup E\).

After each scan, \(S\cup E=C(S)\). Indeed, each asserted judgment is entailed, and the scan adds every entailed judgment not already supplied or asserted. Later reads preserve earlier assertions by monotonicity. The initial scan handles \(C(\varnothing)\ne\varnothing\). The returned result therefore satisfies (16) on every finite word. Every intermediate assertion has its own valid use, and each scan records its recognition tests separately from its assertions.

This is one finite program schema across source sizes as well as input lengths. Its memory bound depends on \(|J|\), and its carried order is a choice transported with the source. The claim is that it is a source-derived candidate, not that its table access, scans, coordination, or entire composition have been proved routine.

Theorem 9 and (18) therefore discharge a genuine part of the uniform-family requirement. They still do not prove that every intended heuristic has finitely many residual behaviors, or that every useful unbounded data type admits this interface.

### 12.3 A genuine uniform algorithm theorem, with its limits

[Gurevich's sequential ASM theorem](https://web.eecs.umich.edu/~gurevich/Opera/141.pdf), Theorem 6.13, starts with independently stated sequential-time, abstract-state, and bounded-exploration postulates and constructs one finite ASM program with the same state transitions. It gives a uniform program across the algorithm's initial states, rather than separate successful programs for individual inputs.

[Blass, Dershowitz, and Gurevich's exact-exploration theorem](https://www.math.tau.ac.il/~nachumd/papers/HangingAlgorithms.pdf), Theorem 6, additionally preserves the set of terms explored at each state. Its §7 explicitly does not preserve exploration order or repeated-access counts unless they affect which terms are explored.

These results supply a noncircular coverage bridge for their stated algorithm classes. They do not derive the state vocabulary, primitive-function implementations, initial-state discipline, or desired granularity from \(T\). If order, repeated access, or an internal intermediate result matters, expose it in the state transitions before applying such a theorem. Choosing that refinement still requires justification. Neither theorem proves that semantic validity makes an operation routine.

This is a possible extension route, not a claimed solution of the source-to-work obligation.

### 12.4 Exact undecidability boundary

For a program index \(e\), define a total computable function

\[
f_e(n)=
\begin{cases}
1,&e\text{ halts within }n\text{ steps},\\
0,&\text{otherwise}.
\end{cases}
\]

Each evaluation is a bounded simulation. But \(f_e=0\) exactly when \(e\) never halts. Thus a procedure deciding extensional equality of all total computable methods would decide halting. This proves a limit on that equality test, even for total methods. It does not rule out decidable syntactic equality or finite-state behavioral equality.

Similarly, an effective soundness test for arbitrary first-order assertions from no premises would decide first-order validity, contrary to Turing's Entscheidungsproblem result cited above. Proof-certified candidates can instead be enumerated. That gives positive certificates for the specified proof system, not a decision procedure for every candidate or a theorem that its proofs preserve all relevant work.

These limits concern concrete effectiveness demands. They do not prove that a mathematical characterization of all suitable heuristics is impossible.

## 13. Verification

The accompanying `verify_a1_finite.py` is complete, uses only the Python standard library, and was executed successfully. It independently checks the following finite assertions.

| Verification | Explicit range | Result |
|---|---|---:|
| All closure operators | Judgment-set sizes 0, 1, 2, 3 | Counts 1, 2, 7, 61 |
| Entailment versus closed-set countermodels | Every premise set and judgment in those theories | 1,524 cases |
| Minimal supports for new consequences | Every applicable case in those theories | 289 cases |
| Minimal-premise rules | Those theories | 147 rules |
| Partition-refinement criterion | All partitions on sets of sizes 1–4 | 255 pairs |
| Observation quotient factorization | All functions \(X\to A\), \(1\le |A|\le |X|\le4\) | 396 functions |
| Adaptive query simulation versus joint refinement | Every subset of available partitions, initial partition, and target partition for \(|X|\le3\) | 818 cases |
| Stabilizer criterion for equivariant selection | All actions of \(C_2,C_3,S_3\) on sets of sizes 1–3 and all invariant relations between them | 4,358 cases |
| Uniform stream method | Every closure operator on 0–3 judgments and every carried scan order | 383 theory/order pairs |
| All-word stream safety | Complete reachable finite products for those pairs | 19,220 states; 27,273 transitions |
| All-word stream result correctness | Every reachable state at which `End` is legal | 4,063 checks |

The script also checks the comparison in Section 8.2. Its stream validator performs an initial scan, records read, test, and assertion transitions separately, and checks the output against independently tracked supplied judgments. Its complete finite-product exploration verifies all finite word lengths for each tested theory/order pair; it does not merely enumerate words up to a chosen length. These executions corroborate the claims at the displayed theory-size bounds. They do not establish the unproved general coverage or automaticity claims.

Run:

```bash
python3 verify_a1_finite.py
```

## 14. Requirement audit and the unresolved obligations

| Brief requirement | Established here | Remaining limit |
|---|---|---|
| Define the theory and derive candidate mathematical uses | Finite closure theories; source-derived contracts; complete finite invariant relation family | Not a coverage theorem for arbitrary mathematical subjects |
| Include recognition, finding, choice, and partial progress | Explicit contracts and decorated procedures | Interfaces and action implementations must be retained |
| Compare alternatives on the same input and information | Sections 4 and 8 | No cognitive-effort comparison follows from call counts |
| Preserve independently usable intermediate work | Exact finite compilation, exports, resumption, and residual contracts | Unrecorded primitive internals cannot be recovered |
| Recover a common method across cases | One controller per finite invocation family; one residual-behavior transducer for all word lengths; an explicit generic closure-scan schema | Arbitrary unbounded-memory method families remain beyond the completeness theorem |
| Justify the target independently of a skill list | Contracts precede candidates; finite causal calculations precede controller syntax | It is unproved that every intended qualifying use is in this class |
| Derive and compare choices | All finite interfaces, finite state types, controller tables, and the exact selector criterion | The family does not select which boundary is elementary or routine |
| Preserve changes of presentation | Closure-preserving judgment bijections; equivalent Horn presentations with operational data retained | Broader equivalences need work-preserving translations |
| Treat collections and relationships | All finite consequence-preserving maps and their compositions | Relationships outside this source language need richer input |
| Supply A2 with application requirements | Record (11), finite reachability, explicit setup and recognition | The criterion of routine work remains to be justified |
| Supply A3 with qualification and equality tests | Exact finite equality tests and conditional coverage | Automaticity qualification is not supplied by A1's validity checks |
| State effective construction and limits | Effective finite enumeration, checking, and promised-total compilation; exact undecidability reductions | No unrestricted effective soundness or semantic-equality test |

### 14.1 The missing theorem

To close the full brief, one needs a theorem of this form:

> From the stated mathematical theories, derive a class of operational uses and its admissible realizations such that every use independently warranted by those theories and qualifying under each justified A2/A3 proposal has a uniform interpretation in that class. The interpretation must preserve the data required before use, the work of recognizing and performing the use, optional choices, and each independently usable intermediate contribution. Any quotient identifying two realizations must preserve what mastery permits at every preparation being compared.

The finite theorem proves this after the operational scope and observations are specified. The stream theorem extends it to arbitrarily long finite inputs under the independent finite-residual-behavior hypothesis. Neither proves that all relevant methods satisfy one of those hypotheses. The earlier inference and invariant-relation results do not supply the missing scope justification. The ASM theorems supply a strong procedural normal form after their state and exploration assumptions are met; they do not derive those assumptions from the source theory.

### 14.2 Why the known obstructions do not finish the task negatively

Equal consequence relations can arise from different method graphs. For instance, one edge and two parallel edges with the same source and target induce the same reachability but have different edge sets. Therefore closure alone cannot reconstruct the edge identities of every previously intended graph: the same input would have to recover sets of different cardinalities.

That is a valid impossibility result about exact reconstruction. It does **not** prevent the theory from determining a family of candidates that includes both graphs. Similarly, failure of an invariant selector does not prevent returning the whole invariant family. These observations cannot be used to declare the charter impossible or to transfer the research obligation back to the user.

The remaining work is consequently substantive: justify operational use coverage and the link to the intended routine-work criteria, including uniform families. This response does not claim to have proved those statements. A1 should remain open at that scope.

## References

### Issued brief and project dependencies

- Attached `A1-source-equivalence(6).md`.
- [Research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/charter.md).
- [A2: What mathematical work can become routine?](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A2-routine-work.md).
- [A3: What mathematical object is one skill?](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A3-skills.md).
- [Minimal premises and transfer between uses](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-theory-derived-work-review.md).
- [Generating families, search, and transfer](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-comparative-review.md).
- [Factorization of methods and the work of applying them](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-heuristic-review.md).
- [Derived uses and remaining work](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-residual-work-review.md).

### Primary mathematical sources

- Yuri Gurevich, [*Sequential Abstract State Machines Capture Sequential Algorithms*](https://web.eecs.umich.edu/~gurevich/Opera/141.pdf), ACM Transactions on Computational Logic 1(1), 2000, pp. 77–111; especially Theorem 6.13 and §7.1.
- Andreas Blass, Nachum Dershowitz, and Yuri Gurevich, [*Exact Exploration and Hanging Algorithms*](https://www.math.tau.ac.il/~nachumd/papers/HangingAlgorithms.pdf), CSL 2010, pp. 140–154; especially §§5–7 and Theorem 6.
- A. M. Turing, [*On Computable Numbers, with an Application to the Entscheidungsproblem*](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf), 1936; especially §§8 and 11.

All other propositions in this response are proved in the text. The finite verification script corroborates the explicitly listed bounds only.
