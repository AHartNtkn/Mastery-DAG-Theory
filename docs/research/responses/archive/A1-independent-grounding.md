# A1: Independent grounding, presentation universality, and the exact obstruction

> **Archived.** This comes from the first investigations into deriving skills from bare theories. The parts that were settled are summarized in [modeling boundaries](../../results/modeling-boundaries.md) and [preservation and prerequisites](../../results/preservation-and-prerequisites.md). Do not resume the investigation from this file.

## 0. Status and scope

This is a corrective continuation of `A1-source-equivalence-response.md`, version 1. Its encoding theorem and its soundness and undecidability results are retained at their original scope. Its declaration of completion is withdrawn. In particular, a realization of an already specified method is not a derivation of the mathematical grounds for examining that method.

The issued question is `A1-source-equivalence(6).md`, especially paragraphs 3–7. It explicitly permits a class of theories, alternative accounts, choice-indexed families, and nonenumerative characterizations, but requires grounds for the target uses independent of the proposed candidate family and skill definitions. See also the [charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/charter.md), [A2](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A2-routine-work.md), [A3](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/main/docs/research/open/A3-skills.md), and the [review of the earlier residual-work result](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/320750a55406b8cf4e5f4b42975ba3a78d546d4c/docs/research/responses/A1-A2-residual-work-review.md).

The new results address two distinct questions.

1. For finite source-derived relational tasks, classify *all deterministic information interfaces*, not just a supplied basis of queries, and compute the exact remaining acquisition work at each possible starting information state. This is a complete classification of the specified mathematical access problem, not a claim that acquiring information is the entirety of mathematical work.
2. Prove that unrestricted denotationally faithful presentation choices force the maximal candidate family to include arbitrary computational and relational search problems, even for one fixed nontrivial finite theory. This supplies an independent grounding theorem for the maximal family: a fixed use of the source, selected without reference to a candidate language, is universal under these choices. It also establishes a sharp obstruction to treating mathematical equivalence of presentations as equivalence of work.

Neither result assumes a graph of heuristics, a mastery state, a list of skills, or a cost function for human effort. Both apply before A2 and A3 make their judgments. The results below distinguish what is fully settled from the remaining issue of which choices warrant consideration in the project. They do not establish impossibility of A1 as a whole: the brief permits retaining a family of alternatives, and the negative theorem is not a theorem against such a family.

## 1. Separate three decisions

Let a *semantic source* be a mathematical structure together with its interpretation of assertions. A *use* has a correctness condition expressible in mathematical terms about that structure. An *access regime* specifies what data are supplied, what information can subsequently be obtained, and the relation between replies and the mathematical input. An *implementation* specifies the actual procedure, including operations on local records. These are separate mathematical data.

An isomorphism of semantic sources transports assertions and their validity. That says nothing yet about whether a particular reply is supplied or must be computed. An isomorphism of access regimes transports reply relations as well. A work-preserving isomorphism must additionally transport the actions or their justified observations. These implications only go one way without further hypotheses.

The distinction matters before assigning any routine work: when two legal executions require different information to be acquired, a theory of routine work must at least have enough information to express this difference. It may subsequently declare both acquisition procedures routine, neither routine, or just one routine. The argument below does not choose among these alternatives.

## 2. Ground the semantic target independently of procedures

Let T=(J,C) be a finite consequence theory: J is a finite set of distinct judgments, and C is an extensive, monotone, idempotent operator on its powerset. Define K entails q by q in C(K).

A nontrivial prime support is a pair (P,q) with q not in P, q in C(P), and no proper subset of P entailing q. Every newly entailed judgment has such a support inside the given premises, by finiteness and inclusion minimality. When P is supplied, the inference is justified. When evidence is not supplied as the actual premise records, finding those records is a separate mathematical task. This target is independently warranted: the returned reference supplies an actual premise for an already valid inference. It can be consumed by a subsequent inference, retained, or declined. It is not necessary to complete the larger argument.

For an arbitrary index set Y, let E be a subset of Y and let each y in E index an available record labelled p. Other indices do not supply p. The task of locating one p record has the exact answer relation

    W(E) = E,                 if E is nonempty,
           {None},            if E is empty,

where None is disjoint from Y. Returning None in the second case certifies absence of such a record in the input; it does not certify nonentailment in arbitrary other theories or from other premises. Reporting all records has the exact output E. If a chosen index y is returned, its identity, not just the label p, is supplied for independent use.

For the universality result it suffices that T admits distinct p and q such that q is in C({p}) but not C(empty). The mathematical need for an actual premise is then explicit. The entire theorem works for every such T; no peculiarities of a benchmark theory are required. The prime support can be fixed for the entire proof. More general prime supports permit the same construction on one of their required premises while supplying the others.

This target was specified without enumerating implementations, imposing an operational language, or defining a skill. Section 6 uses it to prove a general fact about the extent of the candidate family.

## 3. A complete classification of deterministic information interfaces

### 3.1 Inputs

For this theorem take a finite set X of possible semantic inputs, a map I:X→G specifying exactly the initially available observation, and a relation R ⊆ X×Y specifying correct contributions. Assume Y is finite and R_x is nonempty for all x; a disjoint refusal or negative result can be included when mathematically justified. When a chosen initial observation is g, the possible input set is S=I^{-1}(g), assumed nonempty.

These inputs can be derived for finite questions about a finite relational source by taking its possible typed input values, the stipulated initially supplied data, and its mathematically defined correctness relation. For example, for witness finding take X to be the possible premise-record sets and R=W. A method is not an input to the classification. The choices I and R are semantic data; the theorem does not assert that T alone selects the intended question or initial observation.

A deterministic question about x has an answer map a:X→A. Its information content is the partition of X into the nonempty fibers of a. Conversely every partition π of X is realized by the answer map x↦[x]_π. Two answer maps have the same partition exactly when their images admit a bijection preserving the answer at every x. Thus partitions classify all deterministic information observations, up to renaming their replies. This theorem is about information; it does not identify implementations of a map.

A static deterministic access interface is any set U of partitions of X whose answers are externally obtainable on request. The complete choice family is the powerset of the finite set of partitions. If G0 is a specified group of source automorphisms acting on X, an unparameterized interface is invariant precisely when U is a union of G0-orbits of partitions. For a parameterized interface apply that condition to the stabilizer of the supplied parameters. To prove the classification, note that invariance requires the entire orbit of every member, and every such union is invariant. No invariant privileged interface is required.

The family includes the empty interface, so initially supplied data are not confused with data obtainable later. An answer partition is a semantic choice of external observation, not a license to count computation of the answer as one elementary act.

### 3.2 Exact criterion for sufficient observations

For any nonempty S⊆X define

    A_R(S) = ⋂_{x∈S} R_x.

A return is correct for every input consistent with the current information if and only if its value belongs to A_R(S). This is necessary and sufficient directly from the quantified correctness condition. In particular, an independent choice of a value is not legitimate merely because a suitable value exists separately for each possible input.

Let π_U be the common refinement of all partitions in U, with the indiscrete partition when U is empty. Equivalently x and x' are equivalent when all replies in U agree. There is a guaranteed-correct deterministic strategy using U if and only if

    A_R(S ∩ B) ≠ ∅

for every block B of π_U meeting S.

Necessity: no sequence of adaptive questions from U distinguishes inputs in the same block. Induction on the common transcript shows that any deterministic strategy makes the same next request and receives the same reply. If it eventually returns, its single return must be correct for all inputs in the block. Sufficiency: ask all questions in U, compute the resulting block intersection, and return an element of the nonempty intersection. No question count or cost is inferred from the word 'routine'.

Consequently all sufficient partitions can be enumerated directly from R and I. A partition π is sufficient exactly when each of its blocks, intersected with each initial-information fiber, has a common legal answer. The minimal required-information alternatives are the maximal sufficient partitions in the coarsening order. They exist because the discrete partition is sufficient and the poset is finite. For a single-valued task f:X→Y and fixed S, the unique coarsest sufficient partition of S is ker(f|S). For multivalued R there can be several incomparable coarsest sufficient partitions. The test uses R rather than a selected candidate strategy.

This classifies which distinctions in the input must be made for correctness. It does not say which method should acquire them, how hard they are to recognize, or how difficult it is to return a common answer.

### 3.3 The exact adaptive acquisition problem

Define d_U(S) to be the minimum, over deterministic guaranteed-correct strategies, of the worst-case number of externally requested answers still needed, with infinity if no such strategy exists. This is a count of information acquisitions, not a human-effort score. The protocol gives the mathematical unit being counted.

For π∈U write π|S for its nonempty intersections with S. Define recursively on |S|:

    d_U(S) = 0                                      if A_R(S) ≠ ∅;
    d_U(S) = min_{π∈U, number_of_blocks(π|S)≥2} (1+max_{B∈π|S}d_U(B)) otherwise.

An empty minimum is infinity. Every B in a genuine split is smaller than S, so the recurrence is well-founded. To establish the lower bound, a correct strategy cannot return at a state with empty common-answer intersection. Any query that does not split S supplies no new information there; its fixed reply can be simulated, and removing it cannot increase the number of requests. A first splitting query leaves one of the nonempty proper blocks. Its worst-case residual cost is at least the maximum of their optimal costs, by induction. For the upper bound choose a minimizing split and use a minimizing strategy in each residual block. The base case is a direct return of a common answer. This proves the recurrence including the infinite cases.

The recurrence constructs an optimal query tree, not a unique human method. Choosing the tree may itself require work. At every edge the reply, previous information, new information, and query identity are recorded. An independently usable intermediate answer is therefore available, not reconstructed from only the terminal value.

We can enumerate *every* reduced correct query tree: at a nonempty S, include each return in A_R(S) and each genuine split whose branches are all reduced correct subtrees. This is finite recursion on |S|. Redundant queries and extra computation are not prohibited; the enumeration is of reduced acquisition trees only. They can differ in retained actions even if they have the same number of acquisitions. A2 may distinguish decision coordination from query execution, and A3 may distinguish the tree from a method producing an individual query answer.

### 3.4 General finite nondeterministic protocols (and the limit of the partition account)

A deterministic partition does not describe noisy, nondeterministic, or history-dependent access. For a finite protocol, define a finite set Z of verification states with an observation map o:Z→O, legal actions, transition relations, reply observations, and correctness predicates. The verification state can retain a hidden input; a method does not receive it merely because it appears in Z. A belief B is a nonempty subset of Z consistent with the history. A method chooses only actions legal for every state in B. The successors are all nonempty sets of states reached by that action and a common received reply.

Let W0 be beliefs admitting a universally correct return. Iteratively let W_{k+1} be W_k together with every belief admitting a legal action with a nonempty successor family all of whose members are in W_k. A belief in W_k has a strategy returning correctly within k further requests or actions, by induction. Conversely any such bounded strategy has its first action satisfying this condition, so its belief is in W_k. The process stabilizes after finitely many additions, and its union consists exactly of beliefs admitting a bounded successful strategy. For this finite finitely branching model, a strategy all of whose legal executions terminate has a finite bound: otherwise its tree of prefixes would admit an infinite branch by the elementary finitely-branching-tree argument. Thus the same fixed point also characterizes sure termination. A strategy with permitted divergence or merely possible progress is a different property; it can be examined separately without conflation.

This extends the information classification to a specified finite protocol. It does not derive the protocol or internal calculation steps from the bare source. An arbitrary history-dependent protocol can be treated as a relation on histories, but finiteness and decidability no longer follow.

### 3.5 Transport

Let f:X→X' and h:Y→Y' be bijections satisfying R'_{f(x)}=h(R_x), and transport I and every answer partition. Then A_{R'}(f(S))=h(A_R(S)). A split of S maps bijectively to the transported split of f(S). Induction in the recurrence gives d_{f(U)}(f(S))=d_U(S). The same transport maps every reduced query tree, every intermediate reply, and every independently available return. It also maps the entire finite belief construction when verification states, action labels, reply labels, and transitions are transported bijectively.

Source isomorphism supplies these bijections for source-interpreted relations. It supplies the transported access interface *if the choice is carried*. It does not imply invariance under replacing one interface by a different one that recovers the same input eventually.

## 4. A same-source separation with no arbitrary choice of coordinate frame

**Claim.** Equal information-recovery power, identical initial semantic information, and naturality under source isomorphisms do not determine even the necessary number of information acquisitions.

Take the class of finite vector spaces V over F₂, of dimension n≥1. Their mathematical source includes vector addition, scalar multiplication, and the field. Let a nonzero linear functional ℓ:V→F₂ be supplied, let v∈V be hidden, and ask for ℓ(v). The initially possible inputs are all of V. The two following interfaces are each derived using mathematical operations on V, with no selected basis:

* Linear observations: evaluate any covector a∈V* on v.
* Point observations: test equality of v with any w∈V.

Both interfaces separate every pair of distinct vectors. For the linear case, extend the nonzero difference of two vectors to a basis and define a covector taking value 1 on that difference; this proof establishes existence without choosing a persistent basis. For the point case, test equality to one of the vectors. Both therefore have the same common refinement: the discrete partition. Every linear isomorphism transports the full linear family by pullback and the full point family by image; it transports ℓ likewise. Each interface is natural under the same source correspondences.

The first interface needs exactly one request: ask for ℓ(v). Zero requests are impossible because ℓ is nonzero and takes both values.

The second interface needs exactly 2^{n-1} requests in the worst case. A nonzero functional partitions V into two equal sets of that size: addition by any vector on which ℓ=1 exchanges the fibers. After k<2^{n-1} distinct negative equality replies, both fibers still have a possible vector, so the correct bit is not determined. The replies are realizable by a remaining vector. This gives the lower bound for adaptive strategies, including those whose next point depends on previous replies. For the upper bound test all points in ℓ^{-1}(0); a positive reply proves 0, and all negative replies prove 1. The scan can be specified uniformly for every finite input space by carrying an enumeration of that fiber; generating or selecting that enumeration is separate mathematical work, not assumed routine.

There are additionally different intermediate contributions: a positive equality reply identifies v itself, permitting use of every covector on the identified vector, whereas the direct ℓ observation alone need not identify v. For n≥2, both fibers contain at least two vectors, and other independent covectors can distinguish them. A negative point reply rules out one vector, which is a different information state from knowing the target bit. Thus there is no substitution preserving all acquisition records or all independently usable information, even though the final bit agrees.

No claim about ease of evaluating a covector follows from this comparison. If the external facility supplies the bit, its acquisition count is one. If the candidate instead evaluates a covector using a coordinate expansion, that implementation has its own input and intermediate computations. A1 must not equate those situations. The source establishes linearity, so one can also reason with ℓ(v+w)=ℓ(v)+ℓ(w) given the mathematical parameters without knowing either numerical value. This is a different target from numerical evaluation, not a cheaper implementation of the same target.

The result is a concrete obstruction to extracting a unique work profile from mathematical source, task, and initial semantic information alone. It is not an obstruction to supplying a family indexed by access interfaces.

## 5. Complete classification of faithful encodings of a supplied Boolean premise

Return to the independently grounded premise recognition task of §2. Let X be any set of auxiliary mathematical data, and consider semantic input D=X×{0,1}, with b=1 meaning that the required p record is present. The target is b, or equivalently to offer that record when present and certify its absence otherwise. Nothing in this target depends on a candidate procedure.

A faithful encoding that leaves x unchanged and represents b by one bit is a bijection c:D→D with first coordinate x. Every such encoding has the form

    c_f(x,b) = (x, b XOR f(x))

for exactly one function f:X→{0,1}. Indeed, on the two-element fiber over x a permutation is either the identity or the transposition. The value f(x) records which. Conversely every f defines such a bijection, and c_f is its own inverse. This classifies *all* encodings satisfying those two mathematical conditions, not just selected examples.

The semantic input, truth of the premise, and conclusion justified by the premise are unchanged. Only their stored presentation changes. In particular the source entailment relation does not impose any condition on f. If X has an effective representation and f is total computable, both c_f and its inverse are total computable. Conversely effective access to c_f determines f by evaluating c_f(x,0) and reading the second coordinate. Thus the faithful effective fiberwise encodings correspond exactly to total computable Boolean predicates.

We distinguish the assertion that a code is faithful from the assertion that it is a justified access convention for a given use of the theory. The first is completely determined here. The second is not proved merely by the first.

## 6. Universality theorem: an independently grounded use forces arbitrary recognition problems

### 6.1 Decision version

**Theorem.** Fix any T satisfying the condition in §2 and the one premise-recognition task just defined. Under all faithful effective fiberwise encodings, its recognition problems are universal for total computable Boolean predicates, up to uniform elementary pre- and post-processing. Neither the theory nor the correctness condition varies with the predicate.

**Proof.** Under c_f the given stored input is (x,t), where t=b XOR f(x). Correct recognition is therefore

    Rec_f(x,t) = t XOR f(x).

To compute f(x), call the recognizer on the valid stored input (x,0); its answer is f(x). Conversely to recognize the premise compute f(x) and XOR with t. The two reductions are uniform in x and use one invocation of the corresponding problem. The original semantic task remains recognition of the same required premise for the same valid inference. ∎

Consequences:

* A family of computational problem types covering this single target under every such choice cannot exclude any total computable Boolean predicate, provided coverage is closed under the elementary adaptations above.
* Given any particular effective implementation of f, it yields an implementation of this recognition by invoking it and then doing the final XOR. Its actual work, not just the extensional result, may be retained. This shows why a universal procedure family is relevant to the maximal presentation account; the reason is a reduction from an independently grounded target, not an encoding theorem for a candidate list.
* The theorem does **not** assert that every implementation of f is a plausible skill, that f must be implemented by one particular procedure, or that arbitrary encodings are pedagogically warranted. These are different judgments.

The result does not depend on finite-memory or finite-formula restrictions. Without the effectiveness qualifier, the classification and reductions hold for every set-theoretic Boolean function. The mathematical presentation is then a bijection, not necessarily an implementable decoder. A noncomputable decoding relation cannot be counted as a supplied oracle unless such a facility is actually part of the access regime.

### 6.2 Relational search version

**Theorem.** Fix the witness-finding target W of §2. Let X,Y be arbitrary sets and R⊆X×Y any relation. For semantic data (x,E)∈X×P(Y), define

    c_R(x,E) = (x, E △ R_x),
    R_x = { y∈Y : (x,y)∈R },

where △ is symmetric difference. Then c_R is a bijection and its own inverse. On supplied code (x,∅), the exact correct witness outputs are the elements of R_x, or None when R_x is empty. The exact report-all output is R_x.

**Proof.** For every pair of sets E,A, (E△A)△A=E, by membership truth tables. This proves the bijection. Decoding the supplied empty-set record gives E=R_x. Substitute in W. ∎

This is a universality theorem for arbitrary set-sized relational selection, including optional proposals and negative results. It is not a theorem that every set-sized relation is computable. If every R_x is finite, the construction restricts to finite subsets of Y. Thus deterministic functions with arbitrary outputs, and partial single-valued functions with empty fibers, already fit the finite-subset version. When the finite row R_x can be effectively computed from x, finite sets can be encoded and symmetric difference evaluated, so the corresponding code and inverse are effective. Partial computability alone does not give total effective decoding of empty fibers.

In the general family, all fiber-preserving faithful encodings are exactly families of permutations π_x of P(Y): the restriction to each fiber must be bijective, and any such family gives a bijection. The translations above are a subfamily sufficient for universality. No distinguished permutation follows from T.

The output y is not made relevant merely by adding a tautology involving T to a specification. Under this representation y is the actual name of an available premise record and can be used in the fixed valid inference. This is a real, independently specified mathematical consumption of the output. It establishes possible relevance under faithful encodings, not relevance under the intended encoding of a particular subject.

### 6.3 Operational extension and its precise force

An arbitrary set-sized mathematical procedure may have an arbitrary set S of local states and a relation Δ⊆S×(L×S) of labeled transitions. Replies, external choices, and exports may be included as labels, with their ownership retained. In the relational theorem take X=S and Y=L×S and R=Δ. Witness selection at a known state then has exactly the permitted labeled next transitions as its valid answers, including every alternative. This places no restriction on the cardinality of S or on definability of Δ. For a causal implementation, the verification state need not be supplied to the implementation; the witness relation is a correctness condition on its actual outputs. Giving hidden verification state as an input would change the access regime and is not part of the theorem.

For a single method across a family, use its common state and label types and common transition law; the construction uses one encoding c_Δ, not one encoding per successful execution. If the method has set-sized input and state families, this construction is set-sized. Class-sized uniform laws may be treated schematically over set-sized instances, but the result here does not claim a set of all class-sized procedures or a truth oracle for their specifications.

When a procedure actually exports values, the relation of possible exported values at the given input can likewise be used for R. Every legal export is then a valid premise reference in the chosen semantic input. The procedure's internal calculations, calls, choices, and records remain separate and can be carried unchanged in its operational description. The existence of the mathematical witness interpretation does not provide a free implementation, free construction of a trace record, or free resumption operation. Any added wrapper operations must be recorded.

These constructions establish that restricting candidate *problem kinds* by computational expressiveness alone cannot be justified if the maximal presentation family is adopted. They do not prove that every execution step in an arbitrary implementation is an independently usable heuristic in its original mathematical context. That would require a separate interface or a proof of independent availability; the previous response correctly distinguished internal states from callable entry points.

### 6.4 The exact invariance dichotomy, including naturality on genuine source records

The Boolean encoding family is a group: c_f composed with c_g is c_{f XOR g}. Its action on the family of encodings by composition is simply transitive. For any f and h, c_{f XOR h} sends c_f to c_h. This proves the following precise assertion.

**Corollary.** Any nonempty set of faithful fiberwise encoding choices invariant under *all* faithful fiberwise changes of presentation is the entire encoding family. The assertion remains true within the effective family, since the XOR of two total computable predicates is total computable. Therefore no restriction of problem kinds can be obtained from an invariant selection of those choices under that full group.

The hypothesis about the group is essential. Source automorphisms alone are not the full group of faithful data encodings. A1 permits carrying choices and restricting the correspondence, if justified. The corollary identifies exactly what a restrictive correspondence would need to avoid; it is not an assumption that the charter requires invariance under the full group.

There is a version with no unrelated auxiliary mathematical type X. Consider the class of finite consequence sources with distinct judgments p,q,r,s, where q is entailed by p but is not entailed by {r,s}. Fix these four labels as supplied parameters of the use. Let the actual premise input consist of a finite word in r,s and an optional p record. The word is a sequence of actual source-labeled evidence records. The word alone does not entail q, by monotonicity. The independently grounded target is whether the extra p record is available for the valid inference to q. Identify the r/s word with its binary pattern, using the supplied ordered pair (r,s). For every Boolean predicate f on finite bit words, c_f uses that pattern in exactly the construction of §5. No additional mathematical subject or externally supplied input domain is needed. All choices are natural under source isomorphisms carrying the four supplied labels: the binary pattern is preserved and so is the permutation of the optional-record bit. Naturality of these parameterized encodings holds for arbitrary f, effective or not. It therefore cannot by itself justify excluding the arbitrary computational recognition problems of §6.1.

This removes two weaker possible explanations of the universality result. It does not depend on auxiliary data unrelated to the source records, and it does not depend on choosing a preferred coordinate labeling that violates the specified source correspondences. It still depends on admitting faithful encoding choices of the indicated kind. Calling such an encoding faithful does not yet supply an independent teaching-related reason to examine it. A distinction between source-grounded and artificially engineered presentations, if required, must do more than check invertibility, effective invertibility, or the naturality just proved.

## 7. Why denotational equivalence cannot be unrestricted work equivalence

The preceding results are about mathematical presentations. They can be strengthened to an exact work obstruction in one fixed acquisition protocol, without unproved computational complexity assumptions.

Let X consist of all finite bit strings, supplied by a length and a read-at-index facility. Fix the semantic premise bit b and its code t as in §5. Compare f₀(x)=0 with f₁(x)=the parity of the bits of x. Both give faithful, total computable, uniform encodings. For each length n, the semantic input data are the same; only their representation of b differs. The initial supplied records in both conventions contain n and t, and the same facility for reading x. Their mathematical meanings are interpreted through the carried code choice.

For f₀, recognizing the premise requires no bit reads: the answer is t. For f₁, every correct deterministic recognition procedure must read each of the n bits in the worst case, in fact on every complete input when no other information about x is supplied. If bit i is unread, change only that bit while keeping t fixed. The complete reply transcript and deterministic decisions remain identical, but the correct b changes. This contradicts correctness. Reading all bits and accumulating XOR attains the bound. The argument handles all lengths with one method and one choice of encoding.

This is a difference in actual required information acquisition, not a claim that XOR or bit reads have a particular mental cost. It follows that treating both encodings as interchangeable *without carrying their conversions* cannot preserve the independent work required for the same semantic use. If the conversion is supplied as an already completed act, that is a different starting point. If it must be performed, the conversion's operations remain work to account for.

The result supplies an independently justified reason for retaining presentation-access choices in the input to A2. It does not say that the original theory chooses one of those encodings. All f are admissible as denotational presentations, but the theory does not thereby select a pedagogically useful presentation.

Transport along an isomorphism of sources carries p, q, and the correctness relation. Transport along a bijection of auxiliary input or witness names conjugates f or R and the fiberwise encoding, and preserves the semantic task. A transport of the complete operational interface additionally carries the individual read actions and their replies. This is the correspondence under which the acquisition bounds and intermediate work are preserved. Computing a nontrivial conversion is an action, not an identification of two stored records.

## 8. Compare rival candidate accounts and the A2/A3 handoff

The independently required comparisons are about applicability, recognition, independently usable outputs, and work. The vector-space example of §4 fixes the mathematical source, target, and initially available semantic information; it changes only the justified mathematical access alternatives. The premise task of §§5–7 fixes the theory and semantic target while comparing faithful encodings; the supplied code is interpreted through the carried choice. Neither comparison treats different access conditions as the same operational starting point.

### 8.1 Extensional and operational accounts

| Account | What is determined | What fails if the account is the only retained data |
| --- | --- | --- |
| Mathematical relation or proof closure | Correct target values, valid implications, existence of witnesses | Cannot recover how hidden evidence is found or which intermediate replies become available |
| Complete partition family | Every possible deterministic distinction of a finite input; exact sufficient-information criterion | Cannot identify a particular implementation of a question or distinguish its internal calculations |
| Query trees and finite belief protocols | Every reduced acquisition strategy, its branch choices, exact intermediate information, and residual acquisition counts | Does not establish the work of evaluating a supplied query, computing a choice of strategy, or carrying an internal invariant |
| Maximal faithful encoding family | All representation-relative recognition and witness problem kinds, including arbitrary computations | Gives no nontrivial filter of potential computational problem kinds; arbitrary encodings can be artificial for the intended subject |
| Operational descriptions with justified inputs (previous response) | Actual recorded calculations, branching, exports, independent entries, uniform law and equality observations | Depends on the independently justified scope of the inputs, access regimes, and work observations |

The partition and decision-tree accounts are not equivalent on the same finite task: partitions specify information, whereas trees distinguish which questions are requested. The two complete information interfaces in §4 have the same common refinement and different exact acquisition depths. A query tree determines its semantic output relation; the converse fails for the same reason. Operational descriptions recover query trees by hiding other actions when the protocol is specified and deterministic. Equality of those projected trees need not preserve internal computation. The maximal encoding theorem explains why broad operational expressiveness is necessary if the maximal presentation policy is used. It is not a proof that policy should be preferred for teaching.

### 8.2 What A2 can infer without a definition of effort

At a belief S with A_R(S)=∅, a method that has no further information facility cannot guarantee a correct return. No degree of mastery of operations on the existing data can by itself distinguish two inputs with identical available observations. This is an unconditional information constraint. It follows directly from the necessity proof of §3.2 and does not assume that a query is expensive.

There are at least two mathematically different prospective accounts for what prior mastery supplies in this setting:

1. Mastery supplies execution of an already selected question. Then the question's reply becomes available when requested. Which question to select, when to stop, and which common answer to return remain separate requirements unless another routine supplies those decisions. The query tree specifies these requirements.
2. Mastery supplies an entire feedback policy, including the next-action law and stopping condition. In this case an invocation of the policy produces the task result from the given initial observation, with the required underlying acquisitions still performed. The choice to invoke the policy remains outside it.

The accounts agree when the given information already fixes the required return and no independent calculation of the return is assumed; they can differ when queries must be coordinated. The distinction is not an argument that a terminating policy can become effortless. A2 must justify that further implication, or retain it as a conditional account. A1 supplies the policy and all its residual requirements in either case. For a fixed query set, §3 determines precisely the acquisition problem; it does not determine the human effort of recognizing a query, performing it, or coordinating it.

In §4, a learner supplied the value ℓ(v) has completed the relevant acquisition; a learner supplied only point checks has not. Mastery of point checks can discharge each selected check without discharging the choice of scan or stopping rule. Under the composite-policy account, the scan may additionally supply that coordination. Under both accounts, the lower bound on distinct information acquisition is unchanged. This is the exact claim available independent of an effort metric.

### 8.3 What A3 can test, and which identification fails

For fixed finite query types, take the admitted derivations to be all successful reduced query trees with their root input domain and labeled query edges. Each root-to-leaf execution is a legal acquisition derivation for its consistent inputs; tree identities and chosen domain can also be retained. Query labels distinguish mathematical observations, not arbitrary names. The support of a label is the set of admitted derivations that invoke it. The recurrence gives the complete finite collection, so equality of such supports is decidable. For types that occur, equal-support classes are exactly the coarsest partition whose classes are whole in every support set: if one derivation separates two types they cannot lie in the same class; conversely equal supports satisfy the condition.

For substitution, take contexts to be well-typed continuations consuming returned values or intermediate replies under the same initial-information and access conditions. Two choices of observation family with identical terminal target bit may be interchangeable to a context that receives only that bit. A context retaining which point has been ruled out, or whether v has been identified, separates the actual executions of the two strategies in §4. The complete observation family is an independent mathematical reason for considering those contexts: those facts answer further questions about the same source. Hiding them by fiat loses potentially usable mathematical information. If only acquisition counts are observed, the two strategies are separated for n≥2; if replies and their availability are observed, the separation is stronger.

For an individual callable question, a reduced query tree using that label alone whenever its return is independently permitted separates it from another label absent from that invocation. This is why the derivation family must include optional standalone contributions, rather than only derivations reaching a chosen final goal. It is not a proof that every such label is itself a skill.

Qualification is a different judgment. The current results give necessary constraints on any account that promises correct work from the actually available information, and exact query-level capability profiles. They do not supply an independently justified universal account of automaticity. Thus they permit exact tests for the finite observation models and conditional tests for the two prospective routine-work accounts above; they do not prove complete coverage of every use qualifying under every independently justified future A3 definition.

## 9. Collections of theories

For finite consequence sources T_i=(J_i,C_i) and T_j, the set of maps f:J_i→J_j satisfying f(C_i(K))⊆C_j(f(K)) for every K is determined by the two closure operators and can be enumerated. A cross-source semantic task of finding a map satisfying those conditions, checking one, or applying it to an entailment is independently grounded by the preservation condition. For relational structures the analogous set is defined by preservation of the stipulated relations. Specifying what must be preserved matters; a bijection of carrier sets need not preserve consequence or other structure.

Once the two sources and the desired relation-preservation question are fixed, its finite input and output relations fit §3, including partial or initially unknown evidence about a map. Transport under source isomorphisms acts on maps by conjugation, and transports the information interfaces and query strategies if they are carried. This gives exact finite acquisition coverage for these cross-source uses. An encoding can hide a required witness record here just as in §6; a source-preserving transformation is not automatically an effortlessly usable transfer.

A collection does not by itself specify whether a particular cross-source map is supplied, must be found, or is allowed as an access primitive. The classification compares those alternatives rather than treating the mere existence of a map as a free procedure to find or apply it. Nor does this cover every possible way of mathematically combining theories: the proof covers the stated structural preservation tasks, not an arbitrary claim that all inter-theory reasoning reduces to maps of the chosen kind.

## 10. Effective construction and exact scope

For explicit finite X,Y,I,R:

* Enumerate every partition of X; enumerate every access family, or every invariant family by partition orbits.
* Test sufficiency by common intersections, and compute every optimal residual acquisition count and a witnessing tree by the recurrence.
* Enumerate every reduced correct acquisition tree, with its recorded reply distinctions and independent output values.
* For a finite protocol compute the finite belief fixed point; transport it under the specified isomorphisms.

These are exact terminating algorithms. They can be large. Their mathematical input includes the correctness relation and the initial-information choice; source-defined finite correctness relations can be constructed from the source. None is a procedure for deciding the operational equivalence of arbitrary effective methods. The earlier response proves undecidability of that stronger problem even for total invocations, by bounded simulations of arbitrary machines. The present universality theorem explains why an unrestricted effective presentation family already reaches arbitrary computation at the recognition stage.

For a fixed finite theory with the premise target of §2, the classifications in §§5–6 are exact descriptions of the faithful encoding families even on arbitrary set-sized data. The Boolean effective subfamily is precisely the total computable Boolean functions on the chosen effective type; there is no effective enumeration containing exactly all total computable functions with a uniform total evaluator. To see this on natural numbers, suppose e(n,x) were a total computable Boolean evaluator whose rows included all total computable Boolean functions. Then g(x)=1−e(x,x) would be total computable and differ from row x on input x for every x, contradiction. Enumerating program descriptions with a semantic totality condition is different from effectively enumerating a uniformly total evaluator.

The mathematical grounding theorem applies to the maximal faithful presentation policy; the finite query classification applies to all finite relational tasks with the specified static deterministic access model, and its protocol extension applies to all specified finite belief protocols. Neither says that every theory has a finite domain of all relevant uses. The universality theorem in fact shows why a finite judgment set alone cannot impose such a bound. The new proof does not depend on choosing one formal language as the definition of the target methods.

## 11. Requirement audit: what would justify declaring A1 closed?

The following results are now unconditional mathematical statements at their stated scope:

1. The independently grounded witness target exists for every theory in the stated class, including a fixed nontrivial finite theory. Its positive output is independently usable in an optional inference.
2. For every finite semantic relational task, all static deterministic observation interfaces are classified, and correctness and acquisition requirements are computed exactly. For the specified finite protocol model all sure-termination conditions are computed by a fixed point.
3. The theory, semantic task, initially available semantic information, and naturality do not determine a unique work-access profile, even when two interfaces eventually recover exactly the same information. This is proved by the exact linear-versus-point acquisition bounds.
4. All faithful bit-fiber encodings are classified. Under them, one fixed premise-recognition task realizes every total computable Boolean predicate (and every set-theoretic Boolean predicate without an effectiveness assumption). Faithful subset encodings realize every set-sized relational witness problem. This proves that the maximal account cannot have a nontrivial computational-kind restriction.
5. Even uniform effective invertible changes of presentation can alter required acquisition work. The proof uses a zero-versus-n lower bound, not an assumed complexity conjecture or a cost assigned to mastery.
6. The transport and A2/A3 comparisons identify exactly which distinctions survive the extensional, information, query-strategy, and operational accounts. They also give concrete information-theoretic conditions that any sound account of routine work must respect.

These results defeat two possible shortcuts to A1: declaring a sufficiently expressive language complete by definition, and declaring all denotationally faithful presentation changes to be work equivalences. They establish a complete maximality theorem for *problem kinds under unrestricted faithful presentation choices*. That theorem is genuinely broader than the earlier finite-record encoding result.

**The remaining issue must not be hidden behind that maximality theorem.** A1 asks for mathematical grounds for the target uses the project should investigate, rather than merely for a catalogue of possible procedures. The universality theorem proves that if every faithful code is counted as a warranted use, even one elementary theory admits every computational problem type. It does not prove that every faithful code is warranted for this purpose, nor that all admissible uses in the intended subject can be generated by a particular narrower natural-access policy. An unrestricted family is allowed by the wording of A1, so the non-identifiability theorem cannot be promoted to an impossibility proof of A1 itself.

The precise missing theorem is an independent **use-admissibility characterization**: starting with the mathematical source, distinguish presentation/access choices and independently usable contributions that warrant examination for mastery from choices that merely manufacture arbitrary problems. Prove that this characterization covers the relevant uses on the claimed theory class, including independently invocable fragments and uniform methods; then show that the supplied operational data let A2/A3 test the proposed definitions of routine work and skill. Alternatively, prove that the project's own requirements necessarily entail the maximal faithful presentation policy or necessarily preclude any such characterization. No argument in this submission establishes either alternative. The fact that an arbitrary method can be made into a witness problem is not an argument that the method is mathematically relevant in the original intended use.

The resulting research boundary is narrower and sharper than the previous one: the question is no longer whether a finite operational language is expressive enough. It is what independently warrants the mathematical uses and their access choices in the first place. Neither finite-state nor general-program universality answers that normative and structural part of the brief. In particular, a claim that no nontrivial source-based rule could ever be devised would be stronger than the proved impossibility of a unique actual work profile and stronger than the maximality theorem. That stronger claim is not made here.

**Verdict:** the new classification, lower bounds, and maximality theorem are complete as mathematical results. A1 itself remains open on its independent relevance/coverage obligation. Do not mark the issued brief resolved on the strength of this document alone.

## 12. Verification

`verify_a1_grounding.py` independently checks the finite partition and acquisition results against brute-force strategy existence, verifies the vector-space example, and exhaustively checks the finite encoding classifications and relational reductions. The mathematical proofs above, not the finite check bounds, establish the general theorems. The script uses only the Python standard library. Executed results:

| Verification | Count |
| --- | ---: |
| Partitions for input sizes 1, 2, 3, 4 | 1, 2, 5, 15 |
| Finite task/interface instances (all interfaces through size 3; empty, full, singleton and two-query interfaces at size 4) | 10,788 |
| Residual belief states checked against independent bounded-policy reachability | 154,392 |
| Nonzero covector targets in dimensions 1–4 | 26 |
| Boolean fiberwise encoding classifications (sizes 0–4) | 31 |
| Relations on at most 3 inputs and 3 witness names | 685 |
| Relational encoding/decoding cases | 14,362 |
| Parity indistinguishability pairs with a missing coordinate | 8,194 |

All assertions passed.
