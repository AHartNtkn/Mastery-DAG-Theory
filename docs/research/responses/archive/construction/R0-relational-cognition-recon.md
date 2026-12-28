# Draft Recon — pending orchestrator review

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.
>
> The model of a skill in this note is a source for the one now being restored. [What is being replaced, and why](../../../results/ink-cognitive-control.md#this-model-is-being-replaced).

## 1. Relational calculi and the boundary of their use

Use relations to specify tasks and compose semantic contracts. A separate
resource-bounded machine executes them. A skill is a repeatable way to change a
represented state with a sound contract and a feasible schedule. A box with a
mathematical denotation alone guarantees no feasible execution. The candidates below derive a
skill library that can feed a finite mastery DAG under explicit cost parameters.

**Cartesian bicategories and Graphical Conjunctive Queries.** In the free calculus
on a relational signature, wiring shares variables, tensor combines constraints,
composition hides witnesses, and converse exchanges boundary roles. Bonchi, Seeber
and Sobociński prove equivalence with conjunctive queries with equality and
completeness for inclusion over sets and relations. This hits exactly the regular
logic wall. All expressions are monotone in the primitive relations, so they
cannot uniformly express the absence of a divisor witness. Regular formulas are
also preserved by products. $P \lor Q$ fails on the product of two singleton
models satisfying only $P$ and only $Q$ respectively. Concrete Rel has operations
outside the free calculus. Adding a prime box merely stipulates a denotation.
[Carboni–Walters (1987)](https://doi.org/10.1016/0022-4049(87)90121-6),
[Bonchi–Seeber–Sobociński, CSL 2018, Thm. 17](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CSL.2018.13).

**Union and complement.** Distributive allegories add finite joins preserved by
composition. Boolean allegories add homwise Boolean structure, with complement
relative to the typed universe $X\times Y$ in Rel. Tape diagrams add a separate
additive structure for union and give a complete inclusion calculus for the
positive fragment of Tarski’s relational algebra. Union specifies alternative
cases. Complement specifies the alternatives left after an exclusion, given a
defined universe. Neither operation supplies a search policy.
[Freyd–Scedrov, *Categories, Allegories* (1990)](https://books.google.com/books?id=fCSJRegkKdoC),
[Freyd on Boolean allegories](https://www2.math.upenn.edu/~pjf/amplifications.pdf#page=12),
[Bonchi–Di Giorgio–Santamaria, POPL 2023](https://arxiv.org/abs/2210.09950).

**Peircean cuts.** Haydon and Sobociński relate the negation-free part of Peirce’s
beta existential graphs to cartesian bicategories. Identity lines encode variable
sharing and existential binding. Cuts express negation. The later neo-Peircean
calculus combines cartesian and linear bicategories and gives a complete
diagrammatic inclusion calculus for first-order logic with equality. Use it to
check scope, factorization and refutation contracts. Executing the axiom
applications as cognitive moves would reintroduce proof microsteps.
[Haydon–Sobociński, Diagrams 2020](https://doi.org/10.1007/978-3-030-54249-8_32),
[Bonchi–Di Giorgio–Haydon–Sobociński, LICS 2024, Thm. 3.2](https://arxiv.org/abs/2401.07055).

**Iteration and feedback.** In relational Kleene algebra, union is choice and
$R^*$ describes paths of any finite length, including zero. Kleene algebra with
tests complements Boolean subidentities. Full relation complement is a separate
operation. Joyal–Street–Verity trace on disjoint-union Rel models direct passage
or a finite excursion through the feedback states. Trace on product Rel equates
and hides a wire, $\exists u\,R((x,u),(y,u))$. Use $\bigcup_{i=0}^kR^i$ for a
denotational length cap. The actual loop still needs a policy, a stopping
argument, and paid workspace and steps.
[Kozen (1994)](https://www.cs.cornell.edu/~kozen/Papers/ka.pdf),
[Kozen, *Kleene Algebra with Tests*](https://www.cs.cornell.edu/~kozen/Papers/kat.pdf),
[Joyal–Street–Verity (1996), §6](https://doi.org/10.1017/S0305004100074338),
[Bonchi–Di Giorgio–Di Lavore, FoSSaCS 2025](https://arxiv.org/abs/2410.03561).

**Graphical Linear Algebra.** Interacting Hopf algebras present the PROP of linear
relations (subspaces over the fraction field of a PID). Its diagrams expose
shared interfaces for subspace elimination with ports that need no fixed input
direction. General union and complement leave the subspace class. Adding order
yields a calculus of polyhedral cones. Use these identities where the object
fits. Choosing pivots, tracking coefficient sizes and executing the schedule
still cost work. Keep the diagrams as a specification and factorization language.
[Bonchi–Sobociński–Zanasi, Thm. 6.4](https://arxiv.org/abs/1403.7048),
[Bonchi–Di Giorgio–Sobociński, *Diagrammatic Polyhedral Algebra*](https://arxiv.org/abs/2105.10946).

## 2. Narrowing and cognitive admissibility

Fix a prompt and let `Ω` be all completions satisfying its givens and the mathematical constraints.
For a symbolic prompt, a completion includes a model and an assignment. Let `γ(s)` be the
possibilities represented by the current paper and attention state. The representation may retain
intervals, finite sets, equalities, or compact symbolic correlations. Start with all of `Ω`
covered. A narrowing step requires `γ(s′) ⊆ γ(s)` and `Ω ∩ γ(s′) = Ω ∩ γ(s)`. An exhaustive case split has children
contained in the parent whose union covers `Ω ∩ γ(s)`. Refutation requires a sound reason that
a branch has empty intersection with `Ω`. A stalled scheduler or expired budget leaves the
branch unresolved. Erasing a note may lose information and can be modeled as weakening the
representation. Any later use of that fact pays for rereading or rederiving it.

Termination depends on the task. A unique-answer prompt can stop when the remaining possibilities
agree on a valid answer and existence is established. A construction may return any certified
witness. A complete-list task needs both validity of each entry and exclusion of all omissions.
A sound output contract can be certified offline. Charge a written justification during execution
when the task asks the learner to produce it.

- **Propagator networks.** Radul and Sussman put partial information in cells and use autonomous
  propagators to contribute to nearby cells. Idempotent, associative, commutative merge and
  operators monotone in the information order support incremental refinement. Several directional
  propagators can implement one relation. Their system also illustrates tracking contingent
  contradictions and the assumptions supporting them. The model permits expensive callbacks
  and scheduling, so it supplies the execution pattern while resource checks govern admission.
  [Radul and Sussman, 2009](https://dspace.mit.edu/entities/publication/295b4ade-7ab5-4787-b5d1-417905fe7ab0).
- **CSPs and CHR.** A generalized arc-consistency filter keeps values with a supporting tuple in
  each incident factor under the current neighboring domains. On finite domain lattices, fair
  iteration of monotone, information-increasing filters reaches a common fixed point. A triangle
  of Boolean disequalities retains both values everywhere and has no solution. CHR offers guarded,
  multi-headed propagation and simplification rules. Apt and Monfroy derive such rules from
  explicit small finite tables, with inclusion rules capturing arc consistency. The generation
  theorem presupposes the tables. Charge guards, matching, and scheduling when running the rules.
  [Mackworth, 1977](https://www.cs.ubc.ca/~mack/Publications/b2hd-AI77.html),
  [Apt, 1999](https://arxiv.org/abs/cs/9811024),
  [Frühwirth, 1998](https://doi.org/10.1016/S0743-1066(98)10005-5),
  [Apt and Monfroy, 1999](https://arxiv.org/abs/cs/9909010).
- **Factor graphs and elimination.** Use indicator factors and the Boolean OR/AND semiring to
  pass existence-of-support messages. Finite factor trees give exact marginals. On cycles, exact
  elimination can pay for larger separator tables. With domain size at most `d`, a primal graph
  decomposition with bags of size at most `w+1` permits at most `d^(w+1)` assignments per bag.
  Charge the actual factor evaluations, the choice of elimination order, and the tables live
  together. A one-wire state with exponentially many values can defeat a width-only criterion.
  [Kschischang, Frey, and Loeliger, 2001](https://www.isiweb.ee.ethz.ch/papers/arch/aloe-2001-1.pdf),
  [Dechter, 1999](https://ics.uci.edu/~dechter/publications/r76A.pdf).
- **Relational programming and lenses.** miniKanren uses unification and interleaved search to
  support multiple patterns of known arguments. Give each pattern its own termination and
  resource obligations. A relational lens computes a view and uses the old source with the edited
  view to update according to a policy. This is useful for consistent edits with retained context.
  It supplies no general procedure to enumerate the answers to an arbitrary relational query.
  [Byrd, 2009](https://scholarworks.iu.edu/dspace/items/450e1b65-70da-4a38-8e73-c182818de110),
  [Bohannon, Pierce, and Vaughan, 2006](https://doi.org/10.1145/1142351.1142399).

**Two stores and a clock.** Give a run at most `A` simultaneously accessible items of bounded
width, `P` writable paper cells over a fixed finite alphabet, and aggregate cost at most `T`.
Use a bounded transition vocabulary and charge locating input, reading and writing cells,
manipulating addresses, retrieval, branching, restoring or recomputing state, and emitting output.
Account for live control stacks, pending cases, indexes, and any retained output. Specify whether
the prompt and output have their own storage or share paper. A reusable library, learned tables,
and candidate descriptions have a separate finite budget `L`. Setup done during the task
consumes run resources. A finite tape or paper grid with small read/write windows provides a
baseline. Red-blue pebbling models transfers for a given computation DAG with limited fast
storage. Cap blue storage and charge computation to adapt it here. Black-white pebbling assigns colors to
computed values and guesses pending verification. The distinction here concerns access costs.
[Turing, 1936, §9](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf),
[Hong and Kung, 1981](https://www.eecs.harvard.edu/~htk/publication/1981-stoc-hong-kung.pdf),
[Nordström, 2013, §2.3](https://arxiv.org/abs/1307.3913).

ACT-R offers limited buffers and serial production selection. Cowan's roughly four chunks
estimate depends on test conditions and the availability of recoding. Chunk boundaries and
retrieval costs need calibration for the learner and representation. Paper can make visually
co-located information easier to find. The access model should reflect that advantage while
charging the reads, navigation, and marks used by a specific method.
[Anderson et al., 2004](https://www.cs.utexas.edu/~dana/ACT-R.pdf),
[Cowan, 2001](https://doi.org/10.1017/S0140525X01003922),
[Zhang and Norman, 1994](https://doi.org/10.1207/s15516709COG1801_3),
[Larkin and Simon, 1987](https://doi.org/10.1111/j.1551-6708.1987.tb00863.x).

**Admission test.** Require a bounded-arity, bounded-bandwidth local transition, small audited
table, or composition of those under an explicit access policy. Name each supported pattern of
known arguments and show soundness, progress or coverage as claimed, and worst-case `A,P,T` on its
slice. Charge stored entries and all indexes to `L`. Use explicit cell access for large data behind
a handle. Keep semantic predicates and answer checks outside the execution interface. Cap
per-invocation cost for automatic skills and separately verify the full strategy budget. With a
fixed interpreter there are fewer than `2^(L+1)` descriptions of at most `L` bits combining
code and tables, versus `2^(2^n)` functions from `n` input bits to one answer bit. Every finite task admits a truth table. Uniform storage
limits and actual access costs prevent declaring every bounded task a single lookup skill. This argument gives an expressiveness limit, while human executability
still depends on calibrated operations and evidence of reusable factoring.

## 3. Size-bounded coverage and regime shifts

Restrict the task relation to admitted prompts with size at most $b$ under a declared
measure, such as magnitude, digit width or graph encoding size. Each such prompt
must yield an accepted answer within $A,P,T$ with a library of size at most $L$.
Decision, witness construction, exhaustive listing and refutation have different costs.
An exact list requires a stopping justification and space or time to emit every item.
For symbolic geometry, an encoding can stand for continuously many realizations.
Coverage then quantifies over those realizations using the task's symbolic semantics.

- **Retrieval.** A finite digit-fact table exchanges stored associations for quick execution.
  Charge its learned payload and retrieval in each supported cue direction. Recall of
  $7+8=15$ from two addends supplies no measured latency for recalling a missing addend.
  Siegler and Shrager observed strategy variation among retrieval, fingers, and counting
  in elementary arithmetic. This motivates comparing costs across tasks and preparations.
  [Siegler and Shrager, *Strategy Choices in Addition and Subtraction* (1984)](https://siegler.tc.columbia.edu/wp-content/uploads/2019/11/1984-Siegler-Shrager.pdf)
- **Paper state.** A sieve stores elimination marks persistently and revisits them with a
  few active cues. A grid for $2,\ldots,N$ uses $N-1$ mark positions plus labels and
  control state. A preprinted grid occupies paper. A grid made during the task also
  costs construction time. Charge locating cells, marking them and emitting survivors.
- **Composition.** Carries, digit products, and division with remainder use bounded
  local relations repeatedly. Long input, partial results, and output stay on paper as
  needed. Time grows with those repetitions and accesses, even when the attended
  frontier stays small. Inverse modes can require different schedules and larger frontiers.

A binary-encoded bound $N$ takes $\Theta(\log N)$ bits and a full sieve grid still uses
$\Theta(N)$ mark positions. The familiar $\Theta(N\log\log N)$ strike count assumes
unit-cost crossings in the usual implementation. A paper model attaches costs to motion,
addressing, and arithmetic. Compare methods on the same prompt and include setup and reuse.
[O’Neill, *The Genuine Sieve of Eratosthenes*, §§2–2.1 (2009)](https://doi.org/10.1017/S0956796808007004)

Small alphabets can favor established recall, a batch query can amortize a grid, and a
single decision can favor a compact serial method. These are budget-dependent comparisons.
Compare feasible schedules at each size and query mode, including the setup cost.
A finite encoding range permits offline exhaustive validation where feasible.

## 4. Four litmus tests

### (a) Multi-directional decimal arithmetic

Let digits $a_i,b_i,s_i$ range over $0,\ldots,9$, with $c_0=0$ and carries in
$\{0,1\}$. The place-value equation factors into local relations
$a_i+b_i+c_i=s_i+10c_{i+1}$. Align operands by zero extension. Require no overflow
or emit the terminal carry as a leading digit. Summing with weights $10^i$ telescopes
the internal carries. Conversely, successive quotient and remainder modulo ten construct
a carry sequence for any valid sum. Carry annotations are internal witnesses.

- $47+58$ gives $7+8=15$, then $4+5+1=10$, hence $105$.
- $47+?=105$ forces the units pair $(8,1)$ for the missing digit and outgoing
  carry. The tens equation $4+b_1+1=0+10c_2$ forces $(b_1,c_2)=(5,1)$, hence $58$.
- $42-18$ is $18+x=42$. The units force $x_0=4,c_1=1$. The tens force
  $x_1=2,c_2=0$, hence $24$.
- $12\cdot13$ yields digit partial products $12\cdot3=36$ and $12\cdot10=120$.
  Add to get $156$. Distributivity and digit shifts justify the paper rows.

Aligned paper keeps only a few digits and one carry live per addition column. Pay to locate
the column and write its result. Product rows use additional workspace. Several unknown
operands can leave correlated alternatives, and inverse multiplication can have multiple
completions. Show execution and coverage for each requested mode.

### (b) Primality and all positive divisors through 100

For the batch of primes through $100$, write $2,\ldots,100$. Cross off multiples
from $p^2$ for the next unmarked $p$, successively $2,3,5,7$. The next unmarked
$p=11$ gives $p^2>100$. There are $49+31+16+8=104$ crossing attempts including
repeats, eliminating 74 distinct composites and leaving 25 primes. A crossing witnesses
compositeness, and any composite has a least prime divisor at most its square root,
so its cell must be struck. This proves the exhaustive guarantee at the stopping point.
[O’Neill, §§2–2.1](https://www.cs.hmc.edu/~oneill/papers/Sieve-JFP.pdf)

For a single decision at $97$, trial division by $2,3,5,7$ produces remainders
$1,1,2,6$ with no sieve grid. For all positive divisors of $1\le n\le100$, test
every integer $1\le d$ with $d^2\le n$, and emit both $d$ and $n/d$ when the
remainder is zero, once if equal. At $84$ the pairs are
$(1,84),(2,42),(3,28),(4,21),(6,14),(7,12)$. The smaller divisor in any pair is within
the scan, including the singleton square pair at $n=1$. Sieve strike marks encode
composite status. A complete divisor list requires every pair, including composite divisors.

### (c) Euclidean construction and refutation

In I.1, start with $A\ne B$. Construct two radius-$AB$ circles centered at $A$
and $B$, choose either intersection $C$, and join the points. Both radius constraints
give $AC=BC=AB$. A sound intersection operation needs a warranted existence condition.
Here the radii and center separation are all the same positive length, so the circles
cross twice in the real plane. The formal reconstruction checks the circle-circle axiom
hypotheses. Charge drawing, locating and storing the marks or symbolic construction terms.
A pixel crossing alone cannot warrant exact incidence.
[Euclid I.1](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI1.html), [Beeson, Narboux, and Wiedijk, Appendix A.1](https://arxiv.org/abs/1710.00787)

In I.27, hypothesize that two lines making equal alternate angles with a transversal
meet. Split the hypothetical intersection into the two sides of the transversal. In each
case I.16 makes the exterior angle strictly greater than the opposite interior angle,
contradicting their equality. Close both branches and discharge the assumed intersection.
Paper must track the assumptions in scope. A drawing licenses only relations valid there.
[Euclid I.27](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI27.html), [Avigad, Dean, and Mumma, system E](https://arxiv.org/abs/0810.4315)

### (d) ZX diagram equivalence

With a fixed boundary and finitely encoded exact phases, two one-input one-output green spiders of phases
$\pi/2$ and $3\pi/2$ on one wire fuse to phase zero modulo $2\pi$, then to the
identity wire. Equality of the represented complex linear maps is the task relation.
The move shortens the encoding while preserving the map. It reduces the cost of the
representation without eliminating possible worlds. Charge adjacency inspection, phase
arithmetic and edits even at bounded graph radius.
[van de Wetering, *ZX-calculus for the working quantum computer scientist*](https://arxiv.org/abs/2012.13966)

Boolean support breaks composition. Every entry of the normalized Hadamard $H$ is
nonzero, so relational composition of its supports gives the total relation on bit values.
$H^2=I$ has diagonal support because off-diagonal amplitudes cancel. Specify exact
equality or the scalar quotient in the task. Local complementation and pivoting yield a
scoped simplifier. Complementing a neighborhood can change quadratically many edges.
Sound local simplification alone gives no general bounded equivalence decision procedure.
[Backens and Duman, §2.2](https://arxiv.org/abs/1411.1618), [Duncan, Kissinger, Perdrix, and van de Wetering](https://arxiv.org/abs/1902.03178)

## 5. Two architectures worth testing

Both use the semantic and resource contracts above. They differ in where the
factorization is discovered and what certifies a skill. A common input firewall
checks the provenance of semantic primitives, notation and admitted tool actions
against the independently posed subject. Equivalent semantics alone cannot
distinguish a legitimate public object from an auxiliary field encoding a
solution. Candidate execution sees the prompt and its own working state. An
offline checker can see the task relation, verify proposed contracts and score
coverage. Its verdicts and tables are unavailable to the learner.
Audit by changing a hidden acceptance condition while holding the program, public
prompt and observed machine state fixed. The same local action must yield the same
observation. This catches runtime verdict channels. Provenance excludes
preloaded answer-bearing annotations that would survive that test.

### A. Synthesize bounded relational transducers against a verifier

- **Inputs.** An intended model with a decidable finite-slice verifier, public
  representation grammars and their denotations, enumerators for admitted prompts
  and bounded answer spellings, task relations and their known-port masks, and
  the common machine and cost profile. A fixed grammar supplies local reads,
  tests, edits, bounded tables, branches, loops and calls. Only the generator may
  introduce task-specific tables, auxiliary fields or schedules, all with costs.
- **Skill.** A transducer with a recognizable represented entry condition and a
  sound relational transfer contract, possibly partial or multivalued. Generate
  bounded bodies and verify transfers over finite interfaces. Share recurring
  subgraphs across verified executions and compare policies for different modes.
  Syntax-guided synthesis and library learning are precedents for search and
  sharing. [Alur et al. (2013)](https://escholarship.org/uc/item/1g67m7hp),
  [Ellis et al., *DreamCoder* (2021)](https://doi.org/10.1145/3453483.3454080).
- **Resources and fit.** Instrument candidate replays, including failed matches,
  retrieval, paper edits and nested calls. With bounded descriptions, finite
  enumerators, and a fixed decidable objective, exhaustive search can certify a
  relative coverage optimum or infeasibility. Exact finite slices allow direct
  comparison of lookup, streaming columns and paper crossing-out.
- **Main risk and falsifier.** Exact search may be intractable and tiny slices can
  favor accidental tables. Freeze the grammar, resource and offline search
  limits. Discover on two-digit addition and missing-addend prompts, then verify
  the frozen library with further repetitions of its routines on all three-digit
  inputs in those modes, allowing enough paper for a streaming schedule. Require
  a common column contract, fewer stored bits than whole-prompt lookup and
  feasible charged replay. Any failure falsifies the proposed discovery procedure
  on this benchmark at the frozen limits.

### B. Discover symbolic factorizations and synthesize their schedules

- **Inputs.** A finite semantic presentation with independently justified
  primitives and model or axiom semantics, public representations and denotations,
  tasks, size bounds, the common machine profile, and a fixed offline certificate
  language. The latter can use equations, quantifiers, complement and invariants.
  Given representations expose only public structure. Auxiliary factors, join
  order, case trees and construction plans must be generated.
- **Skill.** A certified bounded-interface factor with at least one executable
  local transfer or witness policy. Search for identities, separators and state
  summaries, then synthesize schedules with explicit case coverage. A semantic
  certificate proves equivalence after projecting the internal ports, or proves
  the claimed one-sided narrowing. A separate execution check covers observable
  guards, the schedule and the budget for each mode. Diagrams can shorten the
  semantic certificate.
- **Resources and fit.** Charge live separators, paper layout and navigation,
  branch state and recomputation. Reuse can occur before any finite table is
  materialized. Parameterized carry and small diagram rewrites fit. Geometry
  requires an exact construction interface or a sound symbolic witness. A sieve
  needs a loop invariant and an executable stop test.
- **Main risk and falsifier.** Equivalent specifications can expose very different
  useful separators, and a certificate language can conceal a supplied solution.
  Provide place value and addition in two independently justified equivalent
  presentations, one by powers of ten and one by digit fold. Freeze operators,
  auxiliary state size, search and checking budgets. Require discovery in both
  presentations of a reusable bounded-interface summary with verified forward
  and missing-addend schedules on the same slices. Failure on either presentation
  falsifies robustness on the pair. A supplied carry plan fails the input audit.

**Consequence for the mastery DAG.** Preserve mode, entry conditions, observable
effect and resource-sensitive reuse. Measure prerequisite value by replaying
with and without the prepared skill under the same cost model. Different
schedules can realize the same relation and can admit alternative preparations.
Keep those preparation sets until there is a criterion for when a DAG can
collapse them. A finite relative optimum depends on the objective and candidate
universe. Human automaticity and offline scalability require separate evidence.
[Settled modeling boundaries](../../../results/modeling-boundaries.md), [Completion standard](../../../completion.md).
