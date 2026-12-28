**Tentative baseline for C2 (audited by orchestrator · Revision 2) · Baseline 4466efe**

# C1. Semantic relational input

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

A prompt fixes some ports of a mathematical relation. The question determines what must be established about the remaining tuples.
The learner receives a public inscription. Truth is evaluated on its meanings across all compatible realizations.

## 1. One input signature

Write $I=(D,P,Q)$ for a finitely specified domain, public notation and finite nonempty family of tasks.
A finite mathematical description need imply neither a finite extension nor an effective test.

**Domain $D$.** Give sorts, named relations on finite ordered port sets and a nonempty class $\mathcal M$ of interpretations.
Each $M\in\mathcal M$ supplies carriers $D_s^M$ and, for each relation with port sorts $s_i$,

$$
R^M\subseteq\prod_{i\in J_R} D_{s_i}^M.
$$

Equality is actual equality in the chosen carrier. Relations are arbitrary subsets, with the usual mathematics of negation,
disjunction, quantification, finite sets, lists and other objects available in their definitions.
An intended structure is the singleton case. Axioms can instead specify all allowed structures.
A realization $w=(M,\rho)$ assigns the prompt's typed names to objects of $M$. Distinct names may denote the same object.

**Public notation $P$.** Specify the raw medium, typed formats and denotations.
Use finite labelled incidence structures with fixed finite vocabularies of labels, entry points and named link slots.
Require every occurrence reachable from an entry. Encode variable-length labels and ports explicitly, e.g. as chains.
A word, a tree, a rectangular grid and an open graph
can respectively expose successor, child, compass and wire links. Only incidences actually in the public medium are present.
A format specifies well-formed inscriptions in a name context, including binding, layout and spelling conventions.
Each has an unambiguous reading and a possibly partial denotation $\llbracket u\rrbracket_w$ of the declared sort.
Names denote their assignments. Tuples and lists denote componentwise. Grids of inscriptions denote arrays indexed by their displayed positions.
A well-formed intersection term may be undefined in a particular realization. Forming the term confers no existence guarantee.
Many inscriptions can denote one object. Even the parse of a printed string is observable only to the extent supplied by the medium.

**Tasks $Q$.** Write each task as

$$
q=(R,\ G\mid U,\ k,\ S,\ \mu\le b,\ F).
$$

- $G\sqcup U=J_R$ partitions given and open ports. The kind $k$ specifies the response to the open tuple.
- $S$ gives the public prompt template, typed names, input formats, displayed givens $H$, and the reading $g$ of the given ports.
  Each component of $g$ is the denotation of a designated displayed field, name or public template constant.
  It also states any mathematical promise restricting the question. A promise restricts the slice offline and supplies no witness.
- $\mu$ is a declared size measure with finite bound $b$, possibly componentwise. Require finitely many public prompts up to
  structural renaming, counting every allowed spelling. A bounded symbolic schema may have infinitely many realizations.
- $F$ specifies the response format, including any requested structural comparison with the prompt, such as fewer symbols.
  Its names must be in scope. Kind, roles and any printed task parameters belong to the public question.

For an instance $p$ of $S$, take $W_p$ to be **all** realizations of its names satisfying $H$.
Satisfaction requires every displayed term in $H$ to denote and the assertions on those values to hold.
The slice $B_q$ consists of exactly the well-formed instances in bound satisfying the declared promise on $(p,W_p)$.
The promise accepts or excludes a whole prompt. It never filters individual realizations.
Require $B_q\ne\varnothing$ and, for every member, $W_p\ne\varnothing$ with $g_w(p)$ defined throughout.
An ill-defined given port cannot silently narrow $W_p$. An assumption under challenge belongs in the query.
For each $w=(M,\rho)\in W_p$ form the fiber

$$
X_w(p)=\{u\in\prod_{i\in U}D_{s_i}^M\mid (g_w(p),u)_{G,U}\in R^M\},
$$

where subscripts restore port order. Identify a one-port tuple with its value.
The empty product is $\{()\}$, so a fully supplied relation has a singleton or empty fiber.

## 2. Answers and coverage

An inscription $a$ answers $p\in B_q$ iff it meets $F$ and in **every** $w\in W_p$ its meaning $v=\llbracket a\rrbracket_w$
is defined and meets the indicated condition.

| Kind $k$ | Condition in $w$ |
| --- | --- |
| Unique | $X_w(p)=\{v\}$ |
| Witness | $v\in X_w(p)$ |
| Exhaustive list | $v$ is a finite sequence without repetitions and its range equals $X_w(p)$ |
| Decision | $v$ is Boolean and $(v=\mathrm{yes}\iff X_w(p)\ne\varnothing)$ |

Equivalence-preserving simplification uses Unique on equality ($X_w(p)=\{g_w(p)\}$) with the representation goal in $F$.
Test refutation by Decision on a slice with both yes and no instances, or by Witness on a domain-specific relation of valid refutations.

The literal no requires $X_w(p)=\varnothing$ in every realization. A one-bit constant covers any singleton or constant-answer
slice of bare yes/no questions, so such a slice cannot test proof reasoning. Mixed answers defeat both constants but establish no proof method.
To require justification, request a public certificate as the witness and check its semantic validity offline in every $w\in W_p$.
C1 imposes no common proof calculus.

Require $\forall p\in B_q\;\exists a\;\forall w\in W_p$ with the conditions above.
The same symbolic spelling may denote different objects across realizations. Separate choices of spelling after seeing $w$ do not suffice.
For instance a yes/no question whose truth varies across realizations has no uniform literal answer.
These are admission obligations. A response rule covers $q$ exactly when it returns an accepted answer on every $p\in B_q$.
This is full coverage at $b$. A proper sample alone cannot establish it. No larger bound or resource guarantee follows.

## 3. Firewall

**Runtime No-Verdict-Channel Theorem.** Fix the public medium, raw prompt including givens, and local access actions.
Arbitrary changes to hidden acceptance predicates, domain or size membership verdicts and offline verifier tables
leave the entire observation trace identical up to consistent renaming of opaque handles, even on raw inputs outside the slice.

Access exposes only public inscriptions and learner constructions. Denotations, assignments, semantic declarations and verifier tables stay offline.
Start with handles to the public entries.
Read one displayed label, follow one specified link to a handle or absence, or compare handles for occurrence identity.
Construct fresh labelled occurrences and connect or edit explicit slots of one's own inscriptions.
The only responses are those data, fresh handles, and structural success or failure determined by explicit operands and slots.
Handles reveal no addresses or semantic sharing. A link back to the same public node preserves identity.
No action tests format, evaluates meaning or invokes a task predicate. Submission provides no grading feedback.
Every observation, including failure, timing, action availability and termination signals, is fixed up to fresh renaming
by the action and the indicated local structural data alone.

**Proof.** Compare two runs even if one hidden predicate would disallow the prompt. Start both on the raw data without an admission signal.
The identity on public occurrences relates their initial structures and entry handles.
Given corresponding actions, related occurrences have equal labels, equal slot occupancy and corresponding neighbors.
Identity comparisons and structural failures agree. An edit preserves the correspondence and allocation extends it by pairing the fresh occurrences.
Induction gives the claim for every finite prefix. A fixed adaptive learner with the same initial state and choices consequently
selects corresponding actions by induction on its observations. Changing the learner or the delivered prompt is outside this comparison.

**Admission by provenance.** Noninterference cannot detect a hint already printed on the page.
Fix an independent statement of the subject, question and presentation conventions before accepting a proposed encoding.
Require the following evidence outside $I$, in addition to the typing, realizability and totality obligations above.

1. Justify each sort, relation, interpretation and denotation from the subject or requested result.
   Audit expanded definitions, including intermediate objects. Admit only the mathematical extensions in their declared roles.
   No executable definitions, supplied factorization, preferred derivation, skill, ordering of work or verifier payload enters through that description.
2. Exhibit a faithful correspondence both ways between authorized public instances and delivered structures, preserving exactly the
   displayed occurrences, links, labels, givens and roles up to opaque renaming. Include layout, order, sharing, names and metadata.
   For fixed source data and independently chosen presentation, rendering must be fixed up to this correspondence.
   Selection among legal variants by an answer, intermediate calculation or verifier result fails this condition.
3. Prove exact agreement of formats, promises, bounds and accepted responses with the independent question in both directions.
   No favorable subfamily, hidden auxiliary requirement or extra given qualifies. Check actual delivery and access against the boundary.

These are relative mathematical and source audits. Identical data can be the stated subject of one question and a covert solution to another.
No intrinsic test of $I$ alone establishes origin. In particular, neither equivalent final answers nor a successful runtime comparison suffice.

- A decimal carry field adds unauthorized occurrences. Encoding its bits in operand spacing fails the fixed rendering condition.
  A supplied recurrence of carry states as the presentation of addition fails the audit of intermediate work even with the correct projected sums.
- A prime-marked number table or pre-crossed sieve grid adds facts absent from the question. A blank labelled grid is legitimate only if supplied independently.
- A query returning whether a trial answer passes, even via an edit failure or an admission-dependent pause, distinguishes two hidden verdicts on the same raw data.

## 4. Instantiations

In the following instances the displayed templates specify $S$. Givens and promises default to true, with no names unless indicated.
Words expose their written symbols in order. Decision literals yes and no denote true and false in every realization.

### Decimal arithmetic

On the naturals including zero take $\mathrm{Add}(x,y,z)\iff x+y=z$ and $\mathrm{Mul}(x,y,z)\iff xy=z$.
A nonempty digit word $d_m\ldots d_0$ denotes $\sum_i d_i10^i$. Canonical words have no leading zero except the word `0`.
Expression trees with these leaves and binary $+,\times$ denote the corresponding operations applied to child meanings.
Thus the tree `47+58` denotes $105$ while its visible nodes contain no result field.

Use Unique with canonical inputs and output. For each $b\in\{2,3\}$ bound the maximum given numeral width by $b$.

| Prompt | Relation | $G$ | $U$ | Promise | Instance at $b=3$ |
| --- | --- | --- | --- | --- | --- |
| $x+y={?}$ | $\mathrm{Add}$ | $x,y$ | $z$ | true | `47+58=?` gives $105$ |
| $x+{?}=z$ | $\mathrm{Add}$ | $x,z$ | $y$ | $x\le z$ | `47+?=105` gives $58$ |
| $z-y={?}$ | $\mathrm{Add}$ | $y,z$ | $x$ | $y\le z$ | `42-18=?` gives $24$ |
| $x\times y={?}$ | $\mathrm{Mul}$ | $x,y$ | $z$ | true | `12×13=?` gives $156$ |

Existence and uniqueness follow from natural operations and additive cancellation under the promises.
Output width is unrestricted, so two-digit inputs include $99\times99=9801$.
For canonicalization use Unique on equality with any digit word of length one to three and canonical output, e.g. `007` to `7`.

### Primes and positive divisors

In the same arithmetic let $\mathrm{Div}(n,d)\iff d>0\land\exists t\in\mathbb N\;(dt=n)$,
$\mathrm{Prime}(n)\iff n\ge2\land\neg\exists d\;(1<d<n\land\mathrm{Div}(n,d))$ and
$\mathrm{PrimeUpTo}(h,n)\iff n\le h\land\mathrm{Prime}(n)$.

Use canonical numerals and bracketed comma-separated lists of them, allowing the empty list.

| Question | Relation | $G$ | $U$ | Kind and slice |
| --- | --- | --- | --- | --- |
| All primes through $h$ | $\mathrm{PrimeUpTo}$ | $h$ | $n$ | Exhaustive list, one batch at $h=100$ |
| Is $n$ prime? | $\mathrm{Prime}$ | $n$ | $\varnothing$ | Decision for each $0\le n\le100$ |
| All positive divisors of $n$ | $\mathrm{Div}$ | $n$ | $d$ | Exhaustive list for each $1\le n\le100$ |

Both list fibers lie in $[1,100]$ since a positive divisor of a positive integer is at most that integer.
The batch needs all primes together. A decision at $97$ is yes since any composite there has a prime factor at most $9$ and none of $2,3,5,7$ divides it.
At $84=2^2\cdot3\cdot7$ the exact range is $\{1,2,3,4,6,7,12,14,21,28,42,84\}$.
At $1$ it is $\{1\}$. The positivity promise matters because every positive integer divides zero.

### Euclidean geometry

Take all oriented planes $K^2$ over ordered fields $K$ in which every positive element has a square root.
Use the ordinary dot product, norm $\|x\|=\sqrt{x\cdot x}$, determinant and lines $\ell(X,Y)=\{X+t(Y-X):t\in K\}$ for $X\ne Y$.
Public figures are symbolic trees of named points, lines through two points, circles specified by center and through-point,
and the displayed assertions below, with their indicated meanings. Bound each schema by its number of given point names.
Each is one prompt up to renaming. No coordinates are supplied.

**I.1.** Give $A,B$ with $A\ne B$, bound two. Request a witness $C$ for
$R(A,B,C)\iff\|C-A\|=\|C-B\|=\|B-A\|$.
Answers are finite point terms generated by the given names and $I_\pm(c(P,Q),c(S,T))$ over point terms $P,Q,S,T$.
Here $c(P,Q)$ is the circle centered at $P$ through $Q$. Require defined arguments, positive radii and distinct centers.
$I_\pm$ denotes the unique common point on the indicated strict side of the directed line from $P$ to $S$.
The term is undefined if any requirement or uniqueness fails.
For circles centered at $A,B$ through $B,A$ respectively, write $d=B-A$ and $J(x,y)=(-y,x)$.
The two intersections are $A+d/2\pm\sqrt3\,Jd/2$. Indeed, equal distances fix the projection along $d$ at $d/2$,
and the squared radius fixes the perpendicular coefficient squared at $3/4$.
Both signs work uniformly, with opposite nonzero determinants. A learner can memorize the construction term
$I_+(c(A,B),c(B,A))$ for this singleton schema. Testing transfer requires a multi-task geometry slice.

**I.27.** Give $A,B,X,Y$ with transversal $\ell(A,B)$, lines $\ell(A,X),\ell(B,Y)$ and bound four.
Display only symbolic givens $A\ne B$, $A\ne X$, $B\ne Y$, $X,Y$ on opposite sides of $\ell(A,B)$ and $\angle XAB=\angle ABY$.
For their offline interpretation put $e=(B-A)/\|B-A\|$, $u=(X-A)/\|X-A\|$, $v=(Y-B)/\|Y-B\|$.
Opposite sides means $\det(e,u)\det(e,v)<0$ and equal alternate angles means $e\cdot u=-e\cdot v$.
These givens hold e.g. at $(0,0),(1,0),(0,1),(1,-1)$ respectively.

Request a Witness refuting intersection by separating projections. The sole open port of $\mathrm{Sep}(A,B,X,Y,C)$
is a finite list $C$ of region–vector pairs $(H,n)$. Region labels denote the plane or $H_\pm=\{Z:\pm\det(B-A,Z-A)\ge0\}$.
Vector terms use differences of named points, addition and quarter-turn $J$. Require offline in every $w\in W_p$
that the regions cover $K^2$ and each pair satisfies $n\cdot(Q-P)\ne0$ for all $P\in\ell(A,X)\cap H$
and $Q\in\ell(B,Y)\cap H$. These conditions define $\mathrm{Sep}$, taken false for degenerate lines.
Each test includes $P=A,Q=B$. Any common point lies in some region, where taking $P=Q$ contradicts separation.
The literal `no` fails the format and any argument covering only one side fails coverage.

For example, use $n=J(X-A)$ on each closed half-plane. In the orthonormal basis $e,Je$ the first components of $u,v$ are opposite.
Their second components have equal squares by unit length and opposite signs by the side condition, so $v=-u$.
Thus $Q-P$ differs from $B-A$ by a multiple of $u$, giving $n\cdot(Q-P)=\det(X-A,B-A)\ne0$ on both sides.
This certificate also admits memorization on the singleton schema.

### ZX diagrams

Use the intended carrier of exact complex linear maps $\mathbb C^2\to\mathbb C^2$ and equality $R(f,g)$.
Use finite directed acyclic open graphs with one input and one output, each port wired exactly once, allowing a bare wire.
Display the boundary and a list of all vertices with explicit wire links, including disconnected components.
All list orders count and the order is part of the original inscription.
Vertices have at most three inputs and three outputs. Allow unary Hadamards and green or red spiders
of phase $\alpha\in\{0,\pi/2,\pi,3\pi/2\}$. For $m$ inputs and $n$ outputs use

$$
H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
Z_{m,n}(\alpha)=\sum_{j=0}^1 e^{ij\alpha}|j\rangle^{\otimes n}\langle j|^{\otimes m},
\qquad X_{m,n}(\alpha)=H^{\otimes n}Z_{m,n}(\alpha)H^{\otimes m}.
$$

A wire identifies basis indices. Multiply vertex entries and sum over internal indices for each boundary entry, retaining every scalar.
Bound each given graph by $12$ vertices. Bounded arities and finite labels give finitely many graphs up to occurrence renaming.

- Decision gives both diagrams, $U=\varnothing$, over every bounded pair.
- Unique gives the first diagram and requests an equal diagram in the same format with strictly fewer vertices.
  The promise is existence of a smaller equal diagram. It is an offline restriction on the slice, with no displayed reduction or oracle.

Two successive unary green spiders of phases $\pi/2,3\pi/2$ give $\operatorname{diag}(1,i)\operatorname{diag}(1,-i)=I$.
The bare wire answers the simplification. Likewise $H^2=I$ by cancellation of opposite off-diagonal contributions.
Composing the Boolean supports instead gives full support. A disconnected zero-leg green spider contributes $1+e^{i\alpha}$,
so phase zero doubles the map and phase $\pi$ annihilates it. Equality here retains these distinctions.

C1 supplies truth conditions and the observation boundary. It supplies no procedure for deciding them, executing a solution within resources,
discovering reusable skills or selecting prerequisites.
