# A1 resolved on an explicit domain: source-derived uses and uniform procedures

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## Result and scope

The theory determines a family of admissible mathematical contracts, information interfaces, and procedures. It need not select one interface, one generating basis, or one decomposition into elementary actions. Retaining the entire choice-indexed family gives a construction; selecting a privileged member is a separate question.

This response resolves the issued **A1-source-equivalence(6).md** on this domain:

> Finite consequence theories, and the explicitly presented relational theories described in §12, with finite-record causal procedures whose contracts and analyzed semantic annotations have finite formulas in the source-relative specification language defined below, or effective program descriptions expressible there. The procedures may have unbounded inputs, unbounded finite memory, loops, partiality, external interaction, optional moves, and independently usable intermediate results. Their effective implementations have finite program descriptions. A single program may range over all input sizes and all finitely presented sources in a specified class.

“Finite-record” means that each individual stored state has finitely many records. There is no fixed bound on their number or size. A finite expression denoting an infinite mathematical entity is a record; the entity it denotes is not thereby a finite record.

The principal theorem constructs a lossless description and an exact labelled operational interpretation of every independently specified use in this domain. It preserves the same common method across all admitted inputs, the information available before each action, recognition and search, choices, action order and repetition, exports, and resumptions. The construction also produces exact application predicates and supports the qualification and equality criteria that A2/A3 subsequently specify.

There are effective limits. One can construct candidate descriptions and their application formulas, execute supplied effective implementations, find finite counterexamples under stated hypotheses, and decide the finite-state cases. One cannot decide global soundness or behavioral equality for every uniform effective method. Section 13 proves this even for methods that terminate on every finite input. A requirement for a universal total semantic test therefore has a negative answer; a requirement for a mathematically characterized family, with its effective limits identified, has the positive construction given here.

The earlier response's finite-memory restriction and its demand to select a cognitively elementary interface were unnecessary restrictions on A1. Automaticity, the choice of skill equality, and the eventual optimal mastery graph remain the respective questions assigned to A2, A3, and the later project. Validity and computability are not used as proofs of effortless application. See the [research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/charter.md), [A2](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A2-routine-work.md), and [A3](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A3-skills.md).

## 1. Mathematical input and independently grounded uses

### 1.1 Finite consequence theories

A finite consequence theory is

\[
T=(J,C),\qquad C:\mathcal P(J)\to\mathcal P(J),
\]

where \(J\) is a finite set of distinct judgments and \(C\) is extensive, monotone, and idempotent. Write \(K\vdash_Tq\) for \(q\in C(K)\). A finite definite-Horn rule list presents this source when its forward-chaining closure is \(C\).

Judgment identity is retained even if two judgments entail each other. Initially possessing one named judgment and producing another are different states of an argument. A source isomorphism is a bijection \(f:J\to J'\) satisfying

\[
f(C(K))=C'(f(K))\qquad(K\subseteq J).                 \tag{1}
\]

The semantic source is \((J,C)\). A particular rule list, order of judgments, storage layout, query implementation, or proof-search strategy is a realization choice. Each is recorded when used.

### 1.2 Derive mathematical targets before the candidate list

Define

\[
\operatorname{Prime}_T(P,q)\iff
q\notin P\land q\in C(P)
\land\forall P'\subsetneq P\;q\notin C(P').           \tag{2}
\]

These are the minimal-premise rules for new single conclusions. The following specifications use only the source and finite mathematical data. They mention neither skills nor routine work.

| Use | Data and correct result | Independently usable contribution |
|---|---|---|
| Infer | Given \(K,q\), establish \(q\in C(K)\) | Add the judgment to the established premises |
| Check a proposed inference | Given \(K,P,q\), test \(\operatorname{Prime}(P,q)\land P\subseteq K\) | Decide whether this inference is available |
| Find supporting judgments | Given \(K,q\), return a qualifying \(P\subseteq K\) | Retain or use the support without asserting \(q\) |
| Find supporting records | Given indexed premise records, return references whose labels satisfy a support | Supply the actual records needed to perform the inference |
| Find all supports | Return the exact family of qualifying \(P\) | Compare alternative justifications |
| Offer a new move | Return \((P,q)\) with \(\operatorname{Prime}(P,q),P\subseteq K,q\notin K\) | Select, decline, or postpone the inference |
| Propose missing premises | Given a prime rule, return \(P\setminus K\) | Establish explicit subgoals; no missing premise is asserted |
| Test redundancy | Given \(p\in K\), test \(q\in C(K\setminus\{p\})\) | Simplify a proposed justification |
| Export intermediate judgments | Return \(Q\subseteq C(K)\) | Use any selected member in another continuation |
| Certify nonentailment | Return \(F\) with \(K\subseteq F=C(F)\) and \(q\notin F\) | Reject the proposed consequence or revise premises |
| Transfer reasoning | Find, check, or apply a consequence-preserving map between sources | Move an inference to another source, retaining conversion work |

These uses ask for membership, witnesses, alternatives, missing conditions, countercertificates, or structure-preserving transport for the source relation. Their contributions can be consumed without completing a larger argument. Optionality affects whether a client uses a contribution; it does not change its correctness condition.

**Proposition 1.** Every \(q\in C(K)\setminus K\) has a prime support \(P\subseteq K\). Also,

\[
q\notin C(K)
\iff
\exists F\;(K\subseteq F=C(F)\land q\notin F).       \tag{3}
\]

**Proof.** Among the finitely many subsets of \(K\) entailing \(q\), take one minimal under inclusion. It satisfies (2). For (3), take \(F=C(K)\) in the forward direction. Conversely, monotonicity gives \(C(K)\subseteq C(F)=F\). ∎

For a word \(w\) of supplied judgments, record finding has the more precise contract

\[
\begin{split}
\operatorname{Witness}_T(w,P,q,i)\iff{}&
\operatorname{Prime}_T(P,q)\land
i:P\to\{1,\ldots,|w|\}\\
&\land\forall p\in P\;w_{i(p)}=p.                  \tag{4}
\end{split}
\]

The function \(i\) references particular stored records of this input invocation. Index identity is scoped to that invocation, and each record's label is immutable. Different indices can denote the same judgment. Equal judgment labels do not identify their records. Section 9 gives one uniform online method for (4), with a proof for every finite word length.

### 1.3 The initial list does not define coverage

The table motivates classes of questions. Sections 2–4 derive the complete declared specification and procedure families independently of any skill predicate. A later skill definition may reject a candidate, but that rejection does not remove the candidate from the coverage theorem.

The family permits redundant and inefficient procedures: source validity supplies no teaching-priority rule. Excluding arithmetic or bookkeeping merely because its definition does not mention \(C\) would also exclude implementations of the uses above. Conversely, merely requiring a formula to mention \(C\) proves no relevance; a tautology involving \(C\) can be appended to any formula. The grounding is an interpreted source contract and a contribution satisfying it.

## 2. A source-derived universe of data and specifications

### 2.1 Finite records with unbounded size

Let \(H_T=\operatorname{HF}(J)\) be the hereditarily finite sets over tagged urelements indexed by \(J\). A source atom is distinct from every pure set, regardless of the implementation of its name. Use

\[
\mathcal H_T=(H_T,\in,\operatorname{Atom},\operatorname{Ent}_T),
\]

where \(\operatorname{Ent}_T(P,q)\) means \(P\subseteq J\) and \(q\in C(P)\). Pure finite ordinals give natural numbers. Ordered pairs, words, finite maps, formula syntax, proof records, and finite transition descriptions have exact finite-set encodings.

A finite directed record graph is encoded by its vertex identifiers, label map, reference edges, and distinguished vertices. Two references to one vertex name the same identifier. Distinct vertices with equal labels remain distinct. A cycle is expressed by the reference relation; no recursive tree expansion is performed. This preserves record identity and reference structure.

The set \(H_T\) is countably infinite even when \(J\) is empty. Finiteness of the judgment set therefore imposes no finite-memory restriction.

### 2.2 The exact specification language

Fix a full simple-type language \(L_T\). Its base types are \(H_T\) and \(\mathbf2=\{\bot,\top\}\); it has finite products and function types, interpreted as the full sets of functions. Its constants interpret equality, finite-set membership, the atom predicate, \(\operatorname{Ent}_T\), and explicitly recorded finite parameters. Formulas are finite typed expressions with logical operations and quantifiers over the indicated types.

Thus \(H_T\to\mathbf2\) denotes predicates on records, and \((H_T\times H_T)\to\mathbf2\) denotes binary relations. Higher-type quantification expresses sets of execution states, infinite paths, preparations, and the fixed points below. These quantified values are semantic variables; they are not thereby finite runtime data or available oracles.

A runtime type is a subset of \(H_T^k\) specified by a formula. A contract is a specified relation between runtime types. Input and result values remain finite records even when their contract quantifies over infinite sets. Expression identity and equality of denotations are distinct relations. Referring to denotational equality does not grant an algorithm deciding it.

This is an explicit scope choice. We do not identify every relation with a finite formula. There are countably many formulas with finite-record parameters but uncountably many subsets of the pure naturals; every such subset is invariant under source-atom permutations. The finite result “invariant implies definable” therefore does not extend to \(H_T\).

The language does describe every effective transition graph needed here. For machine index \(e\), a finite computation record satisfies

\[
\operatorname{Run}(e,x,y,t)\iff
\operatorname{Initial}_e(t_0,x)\land
\forall k+1<|t|\;\operatorname{Step}_e(t_k,t_{k+1})
\land\operatorname{Return}_e(t_{|t|-1},y).              \tag{5}
\]

The trace is required to be nonempty. A tape configuration is a finite map of used cells, a head position, and a control state. A local transition is a finite disjunction of finite-map updates. Formula (5) is consequently first-order definable over finite records. The graph of a partial computable operation is \(\exists t\,\operatorname{Run}(e,x,y,t)\). This proves the required expressiveness without equating specifications with implementations.

Truth of arbitrary \(L_T\)-formulas is interpreted in the metatheory. No internal universal truth predicate is asserted. To produce a candidate's application formula, its particular finite annotations are substituted into §6's formulas.

### 2.3 Bijective data codes and all alternatives

Choose an enumeration \(\lambda:[n]\to J\), \(n=|J|\). Define

\[
\begin{aligned}
\operatorname{code}_\lambda(\lambda(i))&=i,\quad i<n,\\
\operatorname{code}_\lambda(S)&=n+\sum_{u\in S}2^{\operatorname{code}_\lambda(u)}.
\end{aligned}                                                       \tag{6}
\]

**Proposition 2.** Formula (6) is a computable bijection \(H_T\leftrightarrow\mathbb N\).

**Proof.** Decode \(k<n\) as \(\lambda(k)\). For \(k\ge n\), decode the exponents of the nonzero binary digits of \(k-n\) and form their set. Each exponent is smaller than \(k\), so recursion terminates. Binary expansion and induction prove that both composites are identities. This includes \(n=0\). ∎

Every other computable bijection \(b:H_T\to\mathbb N\) with computable inverse has exactly the form

\[
b=\pi\circ\operatorname{code}_\lambda,\qquad
\pi=b\circ\operatorname{code}_\lambda^{-1},             \tag{7}
\]

for a computable permutation \(\pi\) with computable inverse. All choices are therefore characterized by all \(\lambda\) and all such \(\pi\). The theory supplies that family, not a selected member.

The bijection concerns stored data, not every expression's mathematical denotation. Code conversion executed by a method is recorded work. Using a bijection in a description does not assert that executing it costs nothing.

### 2.4 Relation to the complete finite invariant account

On specified finite source-derived types, every invariant relation is definable. To see this, enumerate the finite source in variables, state its complete relational diagram, and describe a tuple relative to that enumeration. Quantifying over the enumeration describes its automorphism orbit. A finite union of orbit descriptions gives any invariant relation. Definable relations are invariant by induction on formulas. This argument applies to finite interpreted data types; it makes no claim about all subsets of the infinite record universe.

The finite data vocabulary itself can be made complete up to equivariant embedding. Let \(G=\operatorname{Aut}(T)\) and fix an enumeration tuple \(e\) of \(J\). The action on its orbit is free. For a subgroup \(H\le G\), map

\[
gH\longmapsto\{gh\cdot e:h\in H\}.
\]

Freeness makes this an injective equivariant map from \(G/H\) to finite sets of enumeration tuples. Every finite \(G\)-set is a finite disjoint union of such orbits; pure ordinal tags encode the disjoint union. Thus every finite \(G\)-set has an equivariant encoding by records in \(H_T\). Retain all choices of enumeration and orbit encoding, rather than claiming that the source chooses one.

This recovers the brief's complete finite relation account as a special case. Sections 4–8 supply the additional procedural data and preservation results that finite input-output relations alone do not provide.

## 3. All realizations and initial-information choices

### 3.1 A concrete description family

Generate all finite records of the following form from finite formula and program syntax:

\[
\begin{split}
r=(\;&\text{type and contract formulas; finite parameters;}\\
&\text{codes, inverses, and separate denotation relations;}\\
&\text{initial-information map and initialization;}\\
&\text{requests, replies, protocols, and choice owners;}\\
&\text{supplied facilities and implemented operations;}\\
&\text{program, operational semantics, and observations;}\\
&\text{exports, entry adapters, suspension, and resumption}).
\end{split}                                                        \tag{8}
\]

This finite syntax can be generated without a selected method graph. Total inverse properties, semantic typing, and source soundness are conditions on the generated descriptions; they are not all decidable syntax checks.

Keep three declarations distinct. A **specification** states a relation. An **open requirement** states which facility or supplied data an invocation needs. An **implementation** states the procedure performing the work. “Find the premises” supplies only a specification until an implementation or requirement is given. A noncomputable function can be an explicit open requirement; its formula does not implement it. A closure table may be supplied or constructed from a rule presentation. These choices have different starting requirements and work records.

Retain each implemented action's finite operational description. Macro calls retain their implementation and call state; expansion is an admitted refinement with explicit actions. Externally supplied operations remain assumptions at their invocation boundaries. No action is declared cognitively elementary merely because (8) gives it a name.

Call the generated syntax \(\operatorname{Raw}(T)\). A record declares its claimed invocation domain and which progress property, if any, it promises. Let \(\operatorname{Real}(T)\) be the records whose code laws and interface declarations are correct and whose assertions are source-sound on that claimed domain, with any promised progress satisfying §6's exact condition. Explicit refusal or divergence is compatible with a safety-only declaration. A guaranteed-progress declaration must meet its stronger condition.

Every raw description receives the exact guard formulas in §6, including its maximal safe and progress domains. An empty usable domain supplies no usable candidate there. Coding an arbitrary raw program preserves its behavior and guards; it makes that program admissible exactly when its claimed domain satisfies those guards. These distinctions keep semantic admissibility separate from raw syntax enumeration. No semantic filter is presented as an algorithm without proof.

### 3.2 Available information

For complete mathematical inputs \(X\), let \(i:X\to I\) be the initially available observation. Initialization must factor as

\[
x\longmapsto i(x)\longmapsto\operatorname{init}(i(x)).                 \tag{9}
\]

The procedure cannot inspect latent \(x\) through an undeclared route. Each query has a request, reply relation, and implementation or supplied-facility declaration. Replies update local data and the compatible semantic inputs.

Generate all interfaces of this specified form and all admissible implementations. This includes set queries, sequential premise access, indexes, parsing, certificate checking, and conversions with source-expressible contracts. It does not give every facility to every invocation. Comparisons hold the chosen interface and initial information fixed.

Let \(W_h\) be the complete inputs compatible with observed history \(h\). A common export \(y\) satisfies contract \(R\) exactly when

\[
W_h\subseteq\{x:R(x,y)\}.                              \tag{10}
\]

This criterion neither computes \(y\) nor makes recognition effortless.

### 3.3 Finite information interfaces can be compared exactly

For finite \(X\), an observation \(a:X\to A\) induces partition \(\ker a\). If \(Q\) is a finite set of available deterministic stateless queries, define their joint information partition

\[
\rho=\ker i\;\wedge\!\bigwedge_{q\in Q}\ker q.                       \tag{11}
\]

A target observation \(b\) is computable by some finite adaptive query strategy exactly when \(\rho\) refines \(\ker b\).

**Proof.** Inputs with identical initial information and every possible query answer give a causal strategy identical histories, so their results must agree. Conversely, asking all queries identifies a block of \(\rho\), on which \(b\) is constant. ∎

This compares information power, not query order, repetition, stopping, or implementation work. Strategies with equal information power remain distinct procedures.

### 3.4 Invariance need not select a realization

For finite \(G\)-sets \(X,Y\), an invariant relation \(R\subseteq X\times Y\) admits an equivariant selector exactly when each fiber \(R_x\) has a point fixed by

\[
G_x=\{g\in G:g x=x\}.                                      \tag{12}
\]

**Proof.** Equivariance forces the selected point to be fixed by every element fixing \(x\). Conversely, choose such a point at each orbit representative and transport it around the orbit; the stabilizer condition makes the result well-defined. ∎

The stabilizer fixes all supplied parameters, not merely an unparameterized goal. This gives an exact test for a symmetry-respecting choice on this finite domain.

For a general obstruction, let \(|J|\ge3\), \(C(\varnothing)=\varnothing\), and \(C(K)=J\) for nonempty \(K\). Its prime rules are all \(p\to q\) with \(p\ne q\). The permutation group is transitive on these arrows, so an invariant subset is empty or complete. The empty set does not generate the closure; the complete set is not minimal because a directed cycle suffices. No invariant minimal generating family exists. The family of all minimal generating families is nevertheless invariant, finite, and computable.

## 4. Independent target procedures and uniform coverage

### 4.1 Define the target independently

A target use has source-interpreted contracts in \(L_T\), finite-record local states of unbounded size, one finite operational description, initialization satisfying (9), declared interfaces and facilities, explicit choice ownership, and exports with entry/resumption requirements. Its claimed invocation domain is source-sound; any progress guarantee is stated separately. Every semantic annotation used in the analysis—transition law, reply relation, protocol, or declared acceptance condition—is an \(L_T\) formula or an effective program whose graph is expressible by (5). Its behavior is causal: only supplied data, its own computed records, and prior replies determine its next action.

The target may loop, recurse, fail, or run forever. An effective implementation has computable small steps. A calculation that diverges is represented by its evaluation states and continuing steps. It is not converted into a state with no successor merely because a partial evaluator never returns. An external call can instead be an explicit pending request.

These uses are specified by source contracts and ordinary operational semantics before membership in \(\operatorname{Real}(T)\) is considered. A common method has one parameter binder and one law across its inputs. A method uniform across sources takes a descriptor \(\tau\) from a declared class with a fixed uniform source interpretation or evidence relation, and uses one law in \((\tau,x)\). Finite closure-table evaluation is such an interpretation. Arbitrary formula codes are not treated as a uniform truth oracle.

Available named alternatives and a policy selecting them are different data. A fixed causal policy cannot inspect hidden input. The construction retains all admissible policies and all explicitly open decisions; it does not infer a usable strategy from separate successful choices for separate inputs.

### 4.2 Exact realization theorem

**Theorem 3.** Every target above has a realization in \(\operatorname{Real}(T)\) preserving its complete finite description, local states, recorded transitions, initial information, replies, choices, exports, and resumptions. One construction handles all its parameters and finite or infinite runs. It is uniform in the source and target descriptions and requires neither finite memory nor termination.

**Proof.** Encode its formulas, parameters, data conventions, implementations, syntax, operational rules, and observation declarations as finite records, using a code from (6)–(7). Exact decoding gives

\[
\operatorname{Decode}(\operatorname{Encode}(u))=u.        \tag{13}
\]

Let \(c\) encode local states and \(d\) encode recorded event labels and payloads. For an original transition, define

\[
s\xrightarrow{a,\ell}s'
\quad\Longleftrightarrow\quad
c(s)\xrightarrow{a,d(\ell)}c(s'),                       \tag{14}
\]

where \(a\) records a reply or named choice when applicable. Retain branch identity and ownership. The legal encoded states are exactly the image of \(c\). Initialization becomes \(c\circ\operatorname{init}\circ i\), preserving (9).

For an effective target, decoding, taking one implemented local small step, and encoding give one computable law for that step. The same holds for effective protocol steps. Formula (5) expresses their graphs. An explicitly supplied noncomputable facility instead retains its declared semantic reply relation; coding does not make that relation computable. The law accepts all original parameters, including \(\tau\); separate successful runs are not compiled independently.

Induction gives a bijection of finite runs preserving every event's order and multiplicity, every reply, and every exported reference. Applying it to all finite prefixes preserves infinite runs. Yield and resume operations are conjugated by the same map, so every residual is preserved. Decoding preserves the source contracts and the original full descriptor. ∎

The theorem describes the original procedure exactly. It does not equate the physical cost of its implementation with a universal interpreter's cost. If an implementation actually executes decoding or simulation, those are additional recorded actions. The original implementations and every admitted refinement remain recoverable through (13).

### 4.3 History form and uniformity

Let \(H\) be a target's legal finite available histories, with initial parameters included. At each \(h\), its one next-action law determines the next instruction; replies and actions extend \(h\). This defines one transition system on \(H\). Its unfolding is an interaction tree, and the subtree reached after \(h\) is exactly the remaining use.

For an effective law, one program stores \(h\), computes the next instruction, and appends the event. Storage can grow without bound. This supplies a second procedural normal form. It does not infer a common method from successful examples; it preserves the given common law.

For published event-and-continuation semantics of recursive and nonterminating effectful programs, see [Xia et al., *Interaction Trees*](https://arxiv.org/abs/1906.00046). The statements here are proved for the recorded observations just specified; computation events are not silently erased.

### 4.4 What makes this a source-to-procedure result

Source relations generate the specification language and mathematical targets. Exact record types describe their data and references. All justified interfaces are derived as choices. The independent target receives one lossless realization. Sections 6–10 then derive application requirements, usable intermediate contributions, and comparisons. An untyped enumeration of program strings supplies none of those guarantees.

This is completeness on the stated formal domain. It makes no claim that every unspecified human cognitive process has a finite effective description. Symbolic reasoning about infinite or noncomputable entities is covered when its records and operational method meet these hypotheses; evaluating a noncomputable denotation requires an explicit additional facility.

## 5. Work, composition, and independent fragments

The instruction vocabulary distinguishes calculation, query, choice with an owner, assertion, optional offer, witness export, yield with a resume record, return, and explicit refusal. Parameter binding, search, tests, implementation calls, and coordination remain recorded. Naming an operation supplies no proof that its arguments are already found.

Composition connects a typed export to a compatible input port. Relational contracts compose by existentially quantifying the intermediate value. Procedural composition additionally retains the actual record, binding and checking work, choices, call/return boundaries, and continuation. A support finder can export \((P,q,i)\); another client can check freshness and select whether to assert \(q\). Declining the offer leaves the finder's contribution intact.

For each local-state predicate \(A(s)\), generate finite entry adapters \(\alpha\) from supplied data to states. An adapter is a valid independent entry when its result satisfies \(A\) and the residual's application predicate. Its execution is part of the work. The construction retains all such adapters, not just those chosen by one caller.

A public export makes its value available for independent use. A declared interruptible export or yield also exposes a prefix invocation and its residual. For an internal emission without that interface, an explicit wrapper can stop at the selected event and expose a continuation; its added control and state-export work must be retained. Merely observing an event does not grant an unrecorded resume operation.

An internal point yields an independent candidate whenever a valid adapter establishes its required invariant from independently supplied data. An invariant produced only by earlier execution remains an entry requirement. Thus every independently invocable fragment in this domain is accounted for; an arbitrary internal instruction is not automatically a skill.

The free-path factorization theorem from the brief applies after a graph of such invocations has been selected. It identifies that graph's one-edge paths. It does not choose the graph, establish routine application, or recover one recursive method from separate paths. Here contracts, adapters, programs, and all admissible refinements supply the required additional structure.

## 6. Exact application conditions, including partial progress

### 6.1 Fix the procedure before analyzing its choices

Fix a candidate and its causal policy. A verification configuration may pair the complete semantic input \(x\) with local stored state \(s\). This permits checking a contract against the input; it does not give the procedure access to \(x\). Remaining branches are the replies or explicitly open choices admitted by the protocol.

Let \(S\) be these configurations, \(\operatorname{Succ}(s)\) their legal successors, \(V\subseteq S\) the locally valid configurations, and \(N\) the nonterminal configurations. Local validity checks action preconditions and each export's source contract. Let \(G\subseteq V\) specify the successful contribution for the invocation being analyzed.

The goal set may be a valid offer, a support witness, an exported intermediate judgment, a yield with a valid resume record, or a final return. It need not mean completion of the original mathematical problem.

### 6.2 Three different exact predicates

Define

\[
\begin{aligned}
\operatorname{Pre}_{\exists}(Z)
 &=\{s:\operatorname{Succ}(s)\cap Z\ne\varnothing\},\\
\operatorname{Pre}^{+}_{\forall}(Z)
 &=\{s:\operatorname{Succ}(s)\ne\varnothing
             \land\operatorname{Succ}(s)\subseteq Z\}.
\end{aligned}
\]

Then

\[
\begin{aligned}
\operatorname{MayReach}(G)
 &=\mu Z.\bigl(G\cup(V\cap N\cap\operatorname{Pre}_{\exists}(Z))\bigr),\\
\operatorname{MustReach}(G)
 &=\mu Z.\bigl(G\cup(V\cap N\cap\operatorname{Pre}^{+}_{\forall}(Z))\bigr),\\
\operatorname{Safe}
 &=\nu Z.\bigl(V\cap\{s:\operatorname{Succ}(s)\subseteq Z\}\bigr).
\end{aligned}                                                        \tag{15}
\]

**Theorem 4.** `MayReach` means that some finite valid execution reaches the selected contribution. `MustReach` means that every maximal execution reaches it after finitely many valid transitions. `Safe` means that every reachable configuration is locally valid.

**Proof.** A finite path to \(G\) gives a finite inductive derivation of membership in the first least fixed point, and conversely. For safety, the configurations with no reachable invalid state form a postfixed set; membership in any postfixed set preserves validity along every finite path. This characterizes the greatest fixed point.

For `MustReach`, the stages of the least fixed point assign ordinal ranks decreasing at each transition before the first visit to \(G\). No infinite path can decrease ordinals indefinitely. The nonempty-successor condition excludes a nongood dead end. Conversely, if every maximal execution reaches \(G\), unfold executions up to their first visit to \(G\). This tree is well-founded and has no nongood leaf. Its well-founded ranks establish membership in the displayed least fixed point. ∎

With infinite branching, the stages can be transfinite. A node that permits any natural \(n\) and then takes \(n\) deterministic steps to success has no common finite run-length bound. The fixed-point formula remains exact; finite iteration is not an algorithm for that case.

A blocked request can be safe but fail both progress predicates. A yield counts as success when yielding is the selected invocation contract. If the goal is a later final return, the yield is a suspension with continuation requirements. Reaching a valid output does not establish the safety of the subsequent continuation; use `Safe` for that separate claim, or expose a prefix invocation ending at the output.

The protocol must state whether replies or resumptions are guaranteed. If nonresponse is permitted and unconditional completion is being tested, include it as a pending outcome or a wait loop. No fairness assumption silently removes an otherwise legal infinite path. Formulas (15) concern all maximal paths of this local protocol.

If a global acceptance or fairness annotation restricts the admitted complete executions, use it explicitly: quantify over complete paths satisfying that annotation, require validity along each such path, and require a finite visit to \(G\) when progress is promised. Require existence of admitted executions where needed to exclude vacuous guarantees. The simple-type language can express these path predicates, but \(\operatorname{Succ}\) alone does not implement the restriction. Agreement of finite recorded prefixes alone does not compare different global annotations.

### 6.3 Fixed points are finite specifications, not universal algorithms

For a monotone operator \(F\) on predicates over \(S\), the specification language expresses

\[
\begin{aligned}
\mu F(s)&\iff\forall A\;(F(A)\subseteq A\Rightarrow A(s)),\\
\nu F(s)&\iff\exists A\;(A\subseteq F(A)\land A(s)).
\end{aligned}                                                        \tag{16}
\]

For completeness, if \(L\) is the intersection of all prefixed sets, monotonicity gives \(F(L)\subseteq L\). Then \(F(F(L))\subseteq F(L)\), so \(F(L)\) is prefixed and \(L\subseteq F(L)\). Thus \(L\) is the least fixed point. The greatest-fixed-point argument is dual.

For each finite candidate, substitute its transition and contract formulas into (15)–(16). This effectively produces finite formulas for its application requirements. It does not decide their truth. No universal truth predicate is used.

### 6.4 Robust application from the information actually given

Let \(v\) be an initial observation, \(W_v\) its compatible complete inputs, and `Ready` the explicit type, parameter, and supplied-facility requirements. A robust sufficient-and-necessary condition for safe guaranteed progress by this fixed method is

\[
\begin{split}
\operatorname{Applicable}_{M,G}(v)\iff{}&
\operatorname{Ready}(v)\land W_v\ne\varnothing\\
&\land\forall x\in W_v\;
(x,\operatorname{init}(v))
\in\operatorname{Safe}\cap\operatorname{MustReach}(G).
\end{split}                                                        \tag{17}
\]

The same controller occurs under the universal quantifier. The criterion is relative to the declared environment protocol and goal. Existential progress can be stated separately using `MayReach`; it promises a possible successful execution, not a uniform winning strategy.

In particular,

\[
\forall x\;\exists\text{ successful choice}
\quad\text{does not imply}\quad
\exists\text{ one causal policy}\;\forall x\;\text{ success}.
\]

If policy synthesis is required, quantify over the already defined observation-consistent policies, and apply (17) to each. Statewise existential choices over configurations carrying hidden \(x\) would be invalid.

An applicability recognizer is its own procedure. Its positive-result contract is that acceptance supplies sufficient evidence for (17), or for the weaker explicitly chosen application condition. Completeness and termination of that recognizer are additional properties. The candidate family includes all such recognizers and their compositions with execution; it never treats the truth of a guard as effortless recognition.

## 7. Compare accounts on the same source and information

Fix \(T\), the input type, the initial map \(i\), the available queries, and the intended export contract. The accounts below differ in the data they retain about a candidate.

| Account | Retained data | What it can establish directly | What requires additional data |
|---|---|---|---|
| Consequence closure | \(K\mapsto C(K)\) | Entailment and nonentailment | Recognition, premise search, method choice, and procedural work |
| All prime rules | Every \((P,q)\) satisfying (2) | Direct inference once its premises are supplied | Finding actual premise records and coordinating uses |
| One minimal generating family | A selected subset generating \(C\) | The same eventual consequences | Omitted direct uses, selection dependence, and the extra derivation work |
| Terminal input-output relations | The relation on the fixed inputs and terminal results | The specified extensional contract | Order, branching, intermediate exports, and one common implementation |
| Parameter-indexed full recorded prefixes | Every legal finite recorded prefix, with branch identities and exits | Full named-branch behavior at the retained granularity | Program structure or other unrecorded observations |
| Recoverable procedure descriptions | (8), with implementations, semantics, contracts, and refinements | All the preceding formal data, application conditions, and common methods | The substantive A2/A3 choice of what becomes routine or counts as one skill |

These distinctions concern retained data, not the word “relation” or “graph.” A relation whose values explicitly encode full histories and a common program can retain procedural information. It then has the additional data indicated in the last rows. Conversely, a graph quotient that retains only reachability has only the first row's information.

### 7.1 A basis preserves conclusions while changing direct work

Suppose a generating family \(B\) of prime rules omits \((P,q)\). Any \(B\)-derivation of \(q\) from exactly \(P\) must first produce a different new judgment.

**Proof.** If \(q\) were the first new judgment, its producing rule would have premises \(P'\subseteq P\). Minimality in (2) forces \(P'=P\), giving the omitted rule. ∎

Thus a basis can recover the result but cannot identify that direct use with its replacement while preserving every intermediate action. This is an operational distinction on identical starting premises.

There is also an exact statement about the rules common to all minimal generating families. Let \(\mathcal B\) be those families and \(I=\bigcap\mathcal B\). Then \(I\) generates \(C\) exactly when \(\mathcal B\) has one member. Indeed, if \(I\) generates, it has a minimal generating subset \(B_0\subseteq I\). Every \(B\in\mathcal B\) includes \(B_0\); minimality gives \(B=B_0\). The converse is immediate.

### 7.2 Premise search separates methods with the same terminal answer

Consider any source/goal having two distinct prime supports. They are incomparable under inclusion. Give both searchers the same source table and judgment encoding, the same goal, and only membership-query access to the unknown supplied set \(K\). Both are tasked with returning the entire family of available prime supports.

One searcher traverses the first support before the second; the other reverses those two visits. Choose their first membership tests from the respective set differences. Each checks all candidate supports and returns the same family for every \(K\). Their first recorded requests are different, on the same \(K\) and before either has received additional information. If they export each discovered support immediately, those exports can also occur in different orders.

The terminal relation identifies their results. Full work observations distinguish the methods and the contributions available to a client before completion. The difference is derived from source supports and the common information interface; no extra initial knowledge is supplied to one method.

This is a parameterized separation result, not a claim that one order is universally easier. An A2 criterion can credit different steps as routine while holding the preparation fixed.

### 7.3 Exact adequacy and equivalence tests for retained observations

Let \(A(u)\) collect all answers required by a fixed A2/A3 proposal, including its preparation and context parameters. Let \(O(u)\) be what an account retains. That account can determine those answers exactly when

\[
O(u)=O(v)\Longrightarrow A(u)=A(v),
\qquad\text{equivalently}\qquad
\ker O\subseteq\ker A.                                  \tag{18}
\]

**Proof.** If \(A=\bar A\circ O\), the implication follows. Conversely, define \(\bar A(O(u))=A(u)\); the implication makes it well-defined on the image of \(O\). ∎

This is mathematical factorization, not automatically computable factorization. Effective recovery requires an algorithm for \(\bar A\). Recoverable descriptions satisfy the stronger explicit equation (13), so any supplied computable answer procedure remains computable after decoding.

Two accounts agree for the project exactly to the extent that they preserve the required answers at each fixed preparation. A later criterion that distinguishes two methods collapsed by an account supplies a concrete witness that the account is too coarse. Mere agreement on terminal consequences establishes only the corresponding restricted equivalence.

## 8. Behavioral equality and context preservation

### 8.1 Strong equality of recorded work

Consider trees whose nodes record the instruction form, observed action or export, choice owner, and exits. Each named branch selects at most one successor; distinct nondeterministic alternatives receive distinct identities in this recorded account. Initial parameters and input/reply boundaries remain indexed.

Let \(B(R)\) relate two nodes when their recorded labels and enabled named branches agree and corresponding successors belong to \(R\). Define

\[
\operatorname{WorkEq}=\nu R.\,B(R).                       \tag{19}
\]

**Theorem 5.** Strong recorded-work equality is equivalent to equality of the complete labelled finite-prefix trees. It is also equivalent to agreement under all mathematical probes that follow a finite named branch history and inspect its next label or branch availability.

**Proof.** Bisimulation matches every finite prefix by induction. Conversely, equality of finite prefixes gives equal root labels and branch domains; corresponding successors again have equal finite prefixes, so the relation is a bisimulation. If the trees differ, a finite node address witnesses a label or branch-domain difference. ∎

The theorem works with infinite branching because each probe names a branch. It does not use an invalid inference from finite-depth equivalence to bisimulation of arbitrary anonymous nondeterministic systems.

The word “probe” here specifies a mathematical observation of the recorded process. A probe of a private branch does not give an actual caller authority to force that choice. For ordinary caller-context equality, keep ownership restrictions. Strong equality implies substitutability for contexts using the declared interfaces without hidden access to local state. The converse holds when the chosen contexts and observations can realize every distinguishing prefix probe. It holds, for example, for deterministic processes with caller-supplied replies and observable refusal, with all finite-prefix tests admitted. It need not hold for a smaller observer or private nondeterminism.

### 8.2 What stronger or weaker observers change

Terminal-output observation forgets most recorded work. Recording intermediate exports but erasing calculations preserves more, but still may identify different recognition procedures. Erasing order or repeated queries gives further quotients. Declaring two expressions equal by denotation gives another explicit quotient and may change effectiveness.

Program-text observation is stronger in a different direction: two distinct programs can have the same full recorded tree. The complete descriptor retains their syntax and operational rules, so A3 can compare their structure if its criterion requires it. Tree equality is not offered as a replacement for every such criterion.

Global fairness or acceptance annotations on infinite executions are also separate observations. They are retained in the descriptor when declared; finite-prefix equality alone does not classify them.

### 8.3 Full abstraction of the realization, for the declared contexts

Fix a type, admitted contexts \(K\), their allowed information and choices, and an observation \(O\). A context has one typed operation slot, explicit surrounding work, and a rule for refusal or undefined substitution. The maximal context family is generated by the same finite-description grammar (8) with one such slot and the source-soundness conditions for the surrounding work. A proposal may restrict that family by an explicitly stated condition. These families are defined independently of either operation being compared. Encode contexts compositionally with procedures.

Use coherent descriptive codes on connected ports. If the original context and operation use different runtime codes, their explicit conversion adapter is part of composition on both sides; its execution is preserved. The state/event bijections then prove

\[
\operatorname{Encode}(K[u])
\cong
\operatorname{Encode}(K)[\operatorname{Encode}(u)].        \tag{20}
\]

Define the realized context family by these encodings, retaining their decoders, and transport the observations. Then

\[
\forall K\;O(K[u])=O(K[v])
\iff
\forall\widehat K\;
\widehat O(\widehat K[\operatorname{Encode}(u)])
=\widehat O(\widehat K[\operatorname{Encode}(v)]).          \tag{21}
\]

**Proof.** Encode a distinguishing original context for one direction. Decode a distinguishing realized context for the other; (20) preserves its observation. ∎

This result preserves whichever context proposal was actually stated, including its ownership restrictions. It does not equate that proposal with the stronger probe family in §8.1. Enlarging the contexts adds a new comparison obligation.

## 9. One source-derived method that requires unbounded memory

### 9.1 The online premise-record finder

Input consists of a finite closure table, a carried judgment encoding, and a stream of judgment symbols. The final stream length is not supplied. The target is to export every witness in (4), with the premise rule and exact record references. The export is supporting evidence, not an automatic assertion of the conclusion.

One method works for every finite source size and every finite stream length:

1. Derive the prime rules from the closure table, recording the tests and traversal order. For a proposed support, testing one-element deletions suffices by monotonicity.
2. Maintain, for each judgment, the increasing list of indices of previously read records bearing that label.
3. Export the unique empty-map witness for each empty-premise rule before requesting any input record.
4. When judgment \(j\) arrives at newly assigned index \(k\), examine each rule with \(j\in P\). Set \(i(j)=k\). Enumerate the Cartesian product of the earlier index lists for \(p\in P\setminus\{j\}\), exporting each resulting full assignment separately.
5. Append \(k\) to the stored list for \(j\), then request the next record.

The actual implementation is an online generator. A client receives each witness during processing of its greatest selected index, before any later record is requested. It may use the witness, suspend, resume, or stop the generator. The lookup and enumeration work remains explicit.

An index is scoped to this generator/input invocation. The `read_record` events supply its immutable label evidence. A client needing later dereferencing retains those events or uses an explicitly supplied record-log interface; lookup work belongs to that interface. The finder's position lists together with the current record also determine the same index-to-label relation during a suspension. An index alone is not asserted to be a globally unique pointer.

### 9.2 Correctness for every input length

**Theorem 6.** The finder exports exactly all witnesses in (4), with no duplicates. Every nonempty witness is exported while processing its greatest selected index.

**Proof.** Before reading index \(k\), each list is exactly the earlier indices bearing its judgment. Every selected old index therefore has the required label; the current index has label \(j\); and preprocessing verified the prime rule. This proves soundness.

For any nonempty witness \(i\), distinct required judgments have distinct indices, so there is a unique greatest selected index \(k\). Let \(j=w_k\). When index \(k\) is read, every other selected index is already in its appropriate list, and the Cartesian enumeration produces \(i\). It cannot be produced earlier because \(k\) was unavailable, or later because a newly produced witness must select the current index. Each rule is included once in the precomputed rule list, and each Cartesian assignment is enumerated once for its triggering input index. Empty-map witnesses are exported once initially. ∎

A witness remains valid if its conclusion was already supplied. A client seeking a *new* inference additionally checks \(q\notin K\); that check is separate work. Input validation and the closure-table precondition are stated in the code.

### 9.3 This exceeds the finite-memory theorem

Suppose a prime support \(P\) has at least two judgments. Choose \(p\in P\). Compare prefixes consisting of \(n\) copies of \(p\), followed by the same suffix of judgment symbols listing each member of \(P\setminus\{p\}\) once.

Exactly \(n\) witnesses for the target rule become complete during that suffix. Thus the prefixes have pairwise distinct future recorded behavior. This remains true after erasing absolute record identifiers, provided export multiplicity remains observable. The same suffix is legal after every prefix; indices are assigned by the method, not supplied with the symbols.

Any finite-state transducer identifies two of these prefixes at an input boundary. Equal states would then produce equal behavior on the common suffix, contradicting the different numbers of exports. Hence no finite-state transducer preserves this method's full exported behavior. This is a source-grounded premise-finding use, so finite residual index would exclude a warranted use from A1's domain.

The history/state realization in Theorem 3 handles it with one method and unbounded finite records. The all-length proof is Theorem 6; bounded executions alone are not used to infer it.

## 10. What A2 and A3 receive and can test

### 10.1 The application record supplied to A2

For each candidate the construction gives:

| Required judgment | Derived data or exact criterion |
|---|---|
| What is initially given? | Input types, initial observation (9), supplied data and facilities |
| When can this fixed method be used? | Readiness, source contracts, and the selected predicates (15)–(17) |
| What must be recognized or found? | Explicit guard, recognizer/search programs, and any required evidence |
| What is executed after recognition? | The retained program and its recorded small-step semantics |
| What does it accomplish? | Return/export contracts and the selected progress goal |
| Which decisions remain? | Named choice points, their owners, and unbound parameters |
| What can be used independently? | Export/yield boundaries, all valid entry adapters, and residual conditions |
| What does composition add? | Binding, checking, selection, coordination, and retained continuation work |
| What was assumed rather than performed? | Supplied tables, external operations, and open requirements |

A2 can apply a proposed routine-work predicate to these data at a fixed preparation. If it discounts some actions, their identities and contribution contracts remain available so that residual recognition and coordination can be computed or specified. A2 must justify the discount. A1's record does not presume that every source query, instruction, or valid composition is routine.

### 10.2 Qualification under subsequently supplied definitions

Let \(Q(T,u,B)\) be any formal qualification criterion on the full method description and preparation \(B\). It may examine common subprocedures, the uniform schema, recognizers, source requirements, or the work made routine. Define

\[
\widehat Q(T,r,B)=Q(T,\operatorname{Decode}(r),B).          \tag{22}
\]

By (13), \(\widehat Q(T,\operatorname{Encode}(u),B)=Q(T,u,B)\). The same equation holds for a formal equality criterion on two descriptions. Consequently every qualifying target in the declared domain is covered, individually and through its preserved compositions.

This transfer lemma does not select the correct account of automaticity. Its role is exact: A1 has lost none of the formal data required by a subsequently proposed criterion. If the criterion is computable, decoding preserves computability. If it is not, (22) is a mathematical test rather than a total algorithm. The concrete alternatives below do not rely on (22) alone.

### 10.3 Equality by support in derivations

Generate derivations from the declared invocation grammar: source-valid assertions, queries and replies, calculations, offers, choices, exports, composition, and resumption. Record the candidate type invoked at each declared entry and its implemented subcalls. The chosen family states whether prefixes, single invocations, or only complete derivations count. These choices must be fixed before comparing supports.

At a fixed preparation \(B\), let \(\mathcal D_B\) be the admitted derivations, and define

\[
\operatorname{Supp}_B(u)=\{d\in\mathcal D_B:u\text{ is invoked in }d\}.
\]

Support equality is equality of these sets. A derivation that uses \(u\) without \(v\) separates them. A derivation omitting both establishes only their joint absence there. If every type has an admitted invocation with no other candidate type, support equality is discrete: that invocation separates it from every other type.

When well-formed successful derivations are effectively enumerable with checkable source certificates, a separating derivation semidecides inequality. Samples do not certify equality. Exact search requires an independently justified exhaustive finite family or a proof that no separator exists. The occurrence labels and their exact support family are part of the proposal, not recovered from endpoint reachability.

### 10.4 Equality by substitution

For same-typed \(u,v\), fix contexts and observations as in §8.3 and set

\[
u\equiv_{B,O}v
\iff
\forall K\in\mathcal K_B\;O(K[u])=O(K[v]).              \tag{23}
\]

The contexts may consume an offer, an exported witness, or a yielded residual without requesting any later final result. Thus (23) can measure the contribution of a use that remains optional or partial. Refusal and undefined substitutions are observations where the proposal declares them so. The preparation \(B\), context family, and observer remain fixed during each comparison.

Full recorded prefix probes give (19). Terminal observations give a weaker test. Code-sensitive contexts can use the retained descriptors. Equations (20)–(21) preserve whichever proposal is selected; they do not establish that terminal observations capture everything mastery could make easy.

### 10.5 When the two equality partitions agree

Fix the same qualifying set \(U_B\), type map \(\tau\), derivations, and contexts. Support and contextual equality have the same classes exactly when both conditions hold:

1. Equal supports imply equal types.
2. Within each type, a derivation using exactly one of \(u,v\) exists if and only if a permitted context distinguishes \(u,v\).

**Proof.** Each equality is the negation of existence of its corresponding separator. The first condition handles cross-type pairs; the second equates the two separator predicates within a type. ∎

For independently invocable types, support equality is discrete, so agreement further requires contextual separation of every distinct same-typed candidate. This need not hold for terminal-only observations. These conditions are exact mathematical tests; their unrestricted decision problem has the limits in §13.

### 10.6 Common submethods and capability generators

If two routes make the same step routine, their descriptors permit comparison of their residuals, entry adapters, and implementations. Equality on that one step does not identify their other uses. An independently invocable common residual can be represented once under the chosen equality; the validity of crediting its mastery still depends on the fixed A2 proposal.

Likewise, a capability-generator account first needs a specified closure on combinations of routine uses. Once given, its finite join-irreducible calculation can be applied to those capability states. The consequence closure \(C\) is not silently substituted for this routine-work closure. A1 supplies the procedure universe and its uses; it does not prematurely choose the capability model or the graph of skills.

## 11. Presentation invariance, choices, and collections

### 11.1 Exact invariance under source isomorphisms

A source isomorphism \(f\) from (1) extends uniquely to \(\widehat f:H_T\to H_{T'}\): map atoms by \(f\), and map each finite set elementwise. It fixes pure natural numbers. Extend it to products and full function types by

\[
f_{A\to B}(g)=f_B\circ g\circ f_A^{-1}.                  \tag{24}
\]

**Theorem 7.** Transport of finite parameters, source relations, interfaces, implementations, and codes gives an invertible correspondence between \(\operatorname{Real}(T)\) and \(\operatorname{Real}(T')\). It preserves the source contracts, application predicates, recorded work, independent entries and resumptions, and the equality tests when their contexts and observers are transported too.

**Proof.** The extension preserves membership, atom identity, and \(\operatorname{Ent}\). Induction on typed formulas, including quantifiers over the full corresponding function domains, preserves truth. Transport the coding decoder \(b^{-1}\) to \(\widehat f\circ b^{-1}\). The same numerical program then denotes the transported procedure. Equation (14) gives the bijection of recorded executions. Prefixed and postfixed predicates correspond bijectively, so (15)–(17) are preserved. Adapters, contexts, and derivation labels transport by the same maps. Applying \(f^{-1}\) gives the inverse. ∎

No order or method graph was assumed to be selected by \(T\). Every choice in (8) is carried as a choice. Pure changes of code for the same abstract method give conjugate descriptions. Different search strategies or supplied facilities need not give equivalent work; they are compared under §§7–8, rather than identified just because their consequence relation agrees.

Two Horn lists with the same \(J,C\) determine the same semantic family. If a method actually reads one list, its length, order, rules, and parsing operations are explicit realization data. Equality of semantic sources does not erase that work.

### 11.2 Broader equivalences require the right preservation claim

An isomorphism of closed-set lattices does not preserve all judgment-level uses. For any nonempty finite source and integer \(m\ge2\), replace each judgment by \(m\) distinct labelled copies and define

\[
J^{(m)}=J\times[m],\qquad
C^{(m)}(K)=C(\operatorname{pr}_J K)\times[m].             \tag{25}
\]

This is a closure operator. Its closed sets are exactly \(F\times[m]\) for closed \(F\subseteq J\), so its closed-set lattice is isomorphic to the original one. Yet its judgment set has \(m|J|\) members, and a supplied copy of a judgment entails every other copy. The lattice isomorphism does not recover those distinct named inputs or their direct conversions.

More generally, a map identifying distinct observed records cannot preserve their identity test: \(p\ne q\) becomes \(f(p)=f(q)\). A quotient by denotational equality is admissible only for requirements that permit losing that distinction. This is why presentation scope must be justified by the intended answers, as in (18).

A broader equivalence can be used when it supplies translations of data, contracts, methods, initial information, and contexts, with recovery up to the explicitly selected observations. If all recorded work must be preserved, their state/event translations must satisfy the corresponding operational preservation theorem. A proof of equal consequences alone does not supply that result.

External transport of an entire description is also different from a learner invoking a conversion within one presentation. The latter is an actual method with recognition, parameter binding, and conversion work. Its being routine is an A2 judgment.

### 11.3 Collections and relationships between sources

For a finite family \((T_i)_{i\in I}\), use tagged source sorts and the combined specification language. Generate all cross-source contracts in that language. No alignment is silently selected.

In particular, derive every map \(g:J_i\to J_j\) satisfying

\[
g(C_i(K))\subseteq C_j(g(K))\qquad(K\subseteq J_i).       \tag{26}
\]

This family is finite and computable for finite sources: enumerate maps and check all premise subsets. Finding a map, checking a proposed map, and applying it are different procedures. If \(q\in C_i(K)\), condition (26) justifies \(g(q)\in C_j(g(K))\). The data conversion and any transferred premise references remain recorded.

Identity maps satisfy (26). If \(g:T_i\to T_j\) and \(h:T_j\to T_k\) satisfy it, then

\[
hg(C_i(K))\subseteq h(C_j(g(K)))\subseteq C_k(hg(K)),
\]

so their composition does too. Source isomorphisms transport these maps by conjugation and preserve the candidate procedures. Declared commuting diagrams transport with their commutation conditions.

The complete contract language additionally admits partial maps, relations, witnesses of correspondence, and proposals for a useful alignment. A proposal is typed as a proposal until the required preservation contract is established. A bare list of theories determines this admissible family; it does not designate one relationship as the intended one.

## 12. Extension to explicitly presented mathematical theories

The construction is not tied to a fixed finite judgment set. The following extension states exactly what replaces it.

### 12.1 Presented relational sources

Let \(\mathcal S\) be a many-sorted relational source with:

1. a finite or effectively enumerable signature, with computable sorts and arities;
2. source names with exact identity and explicit effective presentations by finite codes;
3. specified interpretations of the source relations;
4. a declared descriptor class with a fixed uniform interpretation or evidence relation when a uniform algorithm is claimed to take the source itself as input.

A countably infinite named sort may be presented by an effective bijection with \(\mathbb N\); a finite sort by an explicitly sized finite code set. Several names may denote the same semantic value. Their denotation-equivalence relation is then a separate source relation, rather than an identification of name records.

Form \(H_{\mathcal S}\) from finite records over the tagged names and use the same simple-type language, adding the interpreted source relations as constants. Operations can be described by functional relations. Relation truth need not be decidable, and a semantic relation symbol is not automatically a callable operation.

For a countably infinite atom enumeration \(a_0,a_1,\ldots\), an exact bijection to natural codes is also available:

\[
\operatorname{code}(a_i)=2i,\qquad
\operatorname{code}(S)=2\sum_{u\in S}2^{\operatorname{code}(u)}+1.        \tag{27}
\]

Even codes decode as atoms; odd codes decode the set of exponents in the binary expansion of \((k-1)/2\). Each recursive exponent is smaller than \(k\), proving the two inverse laws as in Proposition 2. Only name records are encoded, not all denotations of those names.

Theorem 3 now applies unchanged to each fixed source: every effective local state and method description still has a finite code, and the interpreted source contracts remain available for its mathematical correctness conditions. Uniformity across source descriptors additionally uses item 4, such as a fixed closure-table evaluator or a uniform certificate-verifier relation. A finite descriptor by itself does not evaluate arbitrary semantic formulas. Performed source operations require their declared implementations. Loops, unbounded inputs, and recursive syntax introduce no new finite-memory hypothesis.

### 12.2 Deductive theories

An effectively presented deductive theory supplies a judgment syntax and

\[
\operatorname{Ent}(\Gamma,q),
\]

with finite premise records \(\Gamma\). If its consequence relation is recursively enumerable, a decidable finite certificate verifier can be supplied so that

\[
\operatorname{Ent}(\Gamma,q)
\iff
\exists w\;\operatorname{Check}(\Gamma,q,w).              \tag{28}
\]

For example, a witness can give a finite accepting computation of the consequence enumerator; checking every step is decidable. The existence of such a presentation does not decide nonentailment. With recursively enumerable axioms, axiom-use certificates can include the finite enumeration record establishing each cited axiom.

Syntax constructors, substitution, and binding belong to the mathematical input when the specified theory includes them. They can otherwise be retained as presentation choices with their decoders. Proof checking, proof search, recognition of a pattern, proposing a substitution, and applying it then have distinct source-derived contracts and procedure descriptions.

All sound complete certificate presentations can be characterized as choices satisfying (28). For a general semantic consequence relation, there need not be any effective verifier satisfying it. The construction does not pretend to derive one from an arbitrary relation oracle. Its effective claims use the supplied effective presentation; its semantic family retains the exact assumption.

### 12.3 Exact invariance scope for the extension

Any abstract source isomorphism preserves the record/specification structures by (24). For effective procedures in **independently fixed presentations**, effective transport additionally requires a computable bijection of names with computable inverse that preserves the interpreted source relations. This is the admitted correspondence for the effective extension. Such translations preserve the uniformly encoded procedure and can be carried in its descriptor.

An arbitrary abstract isomorphism need not be computable between fixed naming schemes. Merely transporting an abstract naming convention is not an algorithm translating independently supplied names. Actual conversions performed by a method retain their work. These distinctions are automatic for finite maps but material for countable sources.

The extension therefore covers a specified mathematical class, not all theories merely because they are called theories. It also covers finite symbolic reasoning about infinite entities through the supplied syntax and denotation relations. It does not assert finite names for every member of an uncountable semantic domain.

## 13. Effective construction and its exact limits

### 13.1 What can be obtained from the stated inputs

From a finite Horn presentation, forward chaining computes \(C(K)\) for each of the finitely many \(K\). From the resulting finite table one can compute prime rules, minimal generating families, closed-set countercertificates, source automorphisms, and the maps in (26) by finite enumeration and exact checks.

From a presented source and the specified syntax one can generate all finite type formulas, contracts, program proposals, interfaces, and codec proposals. For each fixed proposal, substituting its finite annotations mechanically constructs its readiness, safety, and progress formulas.

For an entire derivation or context family, finite formula generation additionally requires fixed uniform definitions of admission, operational interpretation, and observation in \(L_T\). Effective program families can use the uniform computation relation (5). Individually finite descriptions of every family member do not by themselves supply a universal interpretation of arbitrary \(L_T\) formula codes. For arbitrary externally specified families, support and contextual equality remain exact metatheoretic criteria; no internal truth predicate or automatic finite \(L_T\) formula is promised. Totality of a proposed codec, soundness of arbitrary programs, and truth of generated application formulas remain separate semantic questions.

Provided legal initial records are effectively enumerable, branch admissibility is decidable, recorded small steps are productive and computable, and equality of recorded values is decidable, inequality under the strong prefix observer is semidecidable. Enumerate initial records and finite probes and compare their observations. Theorem 5 ensures a finite witness for every unequal pair. If local validity checks are also decidable, unsafety is semidecidable by enumerating a finite bad execution prefix. These claims concern the local protocols of (15); global acceptance filters require separate effective analysis of whether a finite prefix extends to an admitted complete execution.

An arbitrary formula for a domain does not prove it enumerable. An opaque partially computable next-action function does not prove productive observation. Undecidable denotational equality and non-effective facilities can invalidate these semidecision claims. In those cases the exact formulas remain, with their stated requirements.

Finite proof certificates give another positive method. A supplied sound proof system can certify an invariant, progress argument, or bisimulation. Proof checking is distinct from deciding the formula it proves. Certificates verified before execution need not be counted as runtime actions unless the method itself performs those checks.

### 13.2 Decidable finite cases

For an explicit finite transition graph with decidable or already evaluated local-validity, goal, and observation predicates, reachable-state search decides safety and finds bad prefixes. Fixed-point iteration decides the finite forms of (15). Product-state comparison decides deterministic full recorded behavior; finite relation refinement decides the corresponding strong finite bisimulation. Finite state alone does not decide arbitrary \(L_T\) annotations at those states. Syntactic program equality, or an explicitly finite graph-isomorphism comparison, is decidable independently of semantic equality.

A useful finite normal form also remains valid. Suppose the initial input set is finite, branching is finite, and every maximal legal run terminates, with no fairness rule discarding infinite paths. Each execution tree is finite: an infinite finitely branching tree would have an infinite path. The finite union over initial inputs is therefore finite. Use its **available histories**, not hidden input values, as controller states. Equal available histories have the same next instruction by causality. This gives one finite controller preserving the recorded behavior on all those inputs. Effective extraction requires an enumerated finite initial family, computable complete finite successor lists, and decidable terminal status.

For streams over finite \(J\), finite-state procedures whose contracts factor through an explicit finite monitor can be checked on **all finite word lengths** without enumerating the words. For entailment, prime-rule availability, and final-closure contracts, track controller state, supplied judgments \(S\), and established judgments \(K\). A read adds its judgment to both; a valid assertion adds only to \(K\). The invariant is

\[
S\subseteq K\subseteq C(S),\qquad C(K)=C(S).             \tag{29}
\]

The product of the finite controller, protocol, and \(\mathcal P(J)^2\) is finite. Complete exploration checks every assertion, offer, and final output against those finite-monitor contracts. It verifies all lengths because every finite input gives a path in this product. Contracts depending on additional word order, lengths, or record identities need a monitor retaining those distinctions; this product does not verify arbitrary \(L_T\) contracts. Nor does every source-derived method have finite state; §9.3 proves otherwise.

### 13.3 Global safety is not generally decidable or semidecidable

Fix the one-judgment identity closure, so \(q\notin C(\varnothing)\). Given a machine index \(e\), construct one method with natural-number parameter \(n\): simulate \(e\) for at most \(n\) steps, emit the unsupported judgment \(q\) if halting was seen, and then return. Every invocation terminates. The method is safe on every input exactly when \(e\) never halts.

Halting is semidecidable by simulation but undecidable: a purported total halting decider would allow a program to halt on its own code exactly when the decider predicts that it does not halt. If nonhalting were also semidecidable, dovetailing the two semidecision procedures would decide halting. Hence nonhalting is not semidecidable.

The construction above therefore rules out a total global safety decider and even an enumeration of exactly all globally safe programs in this unrestricted class. It also rules out a sound effective proof system certifying every such true safety claim: enumeration of its proofs would semidecide nonhalting. This argument concerns uniform program families even though every individual invocation terminates. The underlying computability obstruction is the one developed in [Turing's 1936 paper](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf); the reduction to this A1 domain is given here.

### 13.4 Global behavioral equality is undecidable even for total methods

Given \(e\), let two methods perform the same bounded simulation on input \(n\) and inspect the same halting flag. If the flag is false, both return \(y_0\). If true, the first returns \(y_1\ne y_0\), while the second returns \(y_0\). Both values can be valid values of the same source-record contract.

Choose the behavioral observer to record the executed simulation steps and condition check, but not unexecuted program text. The traces agree whenever the flag is false. Thus the methods agree on every input exactly when \(e\) never halts. Their all-input behavioral equality is undecidable. Literal program-text equality remains a different, decidable question.

This also proves undecidability for terminal-output equality. Choosing a richer observer that simply exposes every full source descriptor can make equality syntactic; it does not solve the behavioral problem under the observer just defined.

### 13.5 What the negative results settle

There are three distinct kinds of test:

| Test | General status here |
|---|---|
| Exact mathematical condition | Constructed for admissibility, application, progress, support equality, and contextual equality |
| Effective evidence procedure | Execution, finite counterexamples under §13.1's hypotheses, and proof certificates in a stated proof system |
| Total semantic decision algorithm | Available for the stated finite/decidable fragments; impossible for the unrestricted uniform classes above |

If “A3 can test” is interpreted as requiring the last row for every possible semantic criterion, that demand is false. If it means supplying exact criteria, their mathematical inputs, effective evidence methods, and proven decision boundaries, the construction supplies them. This is a resolved negative effectiveness result, not an unexplained remaining task.

## 14. Verification and requirement closure

### 14.1 Executable verification

The two accompanying programs are complete and use the Python standard library. The unbounded finder is an online implementation, not a template. Run from their directory:

```bash
python3 verify_a1_finite.py
python3 verify_a1_unbounded.py
```

The finite verifier checks the previously established finite results. The new verifier compares the online method with independently generated supports and witness assignments. Its finite bounds are explicit; Theorem 6 supplies the unbounded proof.

| Check | Range | Observed result |
|---|---|---:|
| Closure operators | Judgment-set sizes 0–3 | Counts 1, 2, 7, 61 |
| Entailment and closed-set countercertificates | Every premise set and judgment in those sources | 1,524 cases |
| New-consequence support existence | Every applicable case in those sources | 289 cases |
| Prime rules | Those sources | 147 rules |
| Finite partition refinement | Every partition pair for sizes 1–4 | 255 pairs |
| Observation quotient factorization | All stated finite functions through size 4 | 396 functions |
| Adaptive query information | All tested protocol/initial/target combinations through size 3 | 818 cases |
| Equivariant selection | All stated \(C_2,C_3,S_3\) actions and invariant relations through size 3 | 4,358 cases |
| Finite-state stream safety | Every closure source through size 3 and every scan order; complete product exploration | 383 source/order pairs; 19,220 states; 27,273 transitions |
| Stream final-output correctness | All reachable legal `End` states in those products | 4,063 checks |
| Online indexed-support finder | Every closure source through size 3 and every word of length at most 5 | 71 sources; 22,658 source/word cases; 74,958 witnesses |
| Strictly growing residual families | Every prime rule of support size at least 2 in those sources; repetition counts 0–8 | 21 target rules; 189 cases |

Targeted delivery checks additionally verify that an empty-support witness is available before any input pull, a nonempty witness is available before an unread suffix is requested, and suspension followed by resumption preserves the results. The recorded operational counts for the bounded online checks are 379,020 source lookups, 22,974 position-list lookups, 161,559 assignment states, and 85,557 index-scheduling events. These are the declared event granularity, not measurements of cognitive effort or every Python interpreter instruction.

### 14.2 Every A1 obligation has an explicit disposition

| Obligation in the issued brief | Resolution |
|---|---|
| State what constitutes a theory | §1 defines finite consequence sources; §12 states the presented relational extension |
| Ground uses independently of a skill list | §§1–2 derive mathematical targets and the specified contract language before procedures or skill predicates |
| Include recognition, finding, optional choice, and partial progress | §§3, 5–6 give information disciplines, recognizers, offers, exports, and exact progress conditions |
| Derive extra choices and compare them on the original source | §§2–3 characterize codes and interfaces; §7 compares their retained work; §11 proves transport without selecting a preferred member |
| Preserve actual work and independent intermediate contributions | Theorem 3 and §5 preserve implementations, recorded actions, adapters, exports, and resumptions |
| Recover one common method across a family | Theorem 3 retains one parameterized law; §9 gives an explicit source-uniform method requiring unbounded memory |
| Compare rival accounts on identical information | §7 holds source, initial observation, queries, and task fixed and proves the losses of coarser accounts |
| Give A2 application requirements | §6 constructs exact guards; §10.1 gives the complete application record |
| Let A3 test qualification and equality | §10 gives exact support/context tests and lossless transfer of any subsequently supplied formal criterion; §13 states their effective boundaries |
| Justify presentation scope | Theorem 7, (25), and §12.3 distinguish exact transport from lossy quotients and non-effective name changes |
| Account for relationships in collections | §11.3 derives cross-source contracts and every consequence-preserving map |
| Establish effective construction and limits | §13 gives symbolic generation, executable and finite decisions, semidecisions, and explicit impossibility reductions |
| Identify equivalent accounts and a later discriminator | Equations (18)–(23) characterize equivalence for fixed answers, observers, contexts, and preparations |

The resolved statement is a complete candidate-generation and preservation account **on the declared domain**, with exact negative answers to stronger universal decision demands. No remaining A1 obligation on that domain is deferred to an assumed finite-memory theorem or an unchosen elementary-method graph. Determining which candidates actually become routine, which resulting skills should be identified, and which finite mastery representation is optimal remains the substantive work assigned to the other project questions.

## References

### Issued problem and project sources

- Attached **A1-source-equivalence(6).md**, the governing brief.
- [Research charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/charter.md).
- [A2: What mathematical work can become routine?](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A2-routine-work.md).
- [A3: What mathematical object is one skill?](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A3-skills.md).
- [Minimal premises and transfer between uses](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-theory-derived-work-review.md).
- [Generating families, search, and transfer](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-comparative-review.md).
- [Factorization of methods and the work of applying them](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-heuristic-review.md).
- [Derived uses and remaining work](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-residual-work-review.md).

### Primary mathematical background

- Li-yao Xia et al., [*Interaction Trees: Representing Recursive and Impure Programs in Coq*](https://arxiv.org/abs/1906.00046). Background for event/continuation semantics; the exact preservation and strong recorded-observation claims used here are proved in the text.
- A. M. Turing, [*On Computable Numbers, with an Application to the Entscheidungsproblem*](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf), 1936. Background for the computability obstruction; §13 gives the reductions for the present candidate family.

All numbered propositions and theorems are proved in this response. The executable checks corroborate the explicitly bounded claims and the implemented methods; they do not replace the general proofs or establish an account of automaticity.
