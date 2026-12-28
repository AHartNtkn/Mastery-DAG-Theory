# R0 clean-slate redesign verification audit (Tentative baseline)

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Tentative baseline for R1.** The [R0 solution](R0-non-cheating-theory-input.md) now incorporates the three precision fixes on variable-leaf emission and pointer identity, embedded word formats and monomial descent, and irredundancy comparisons. All seven domain families have realizations in the model. The three concrete attacks named in the brief fail the formal checks. A packaged cross-domain witness, an exceptional extra given, and a calculation packed into one essential test atom still pass those checks and require provenance rejection.

Audited the 212-line redesign, working-tree SHA-256 `f615607249c2d6462db3950d28cc6c9892d61a28e8486a4647696e610b52c9cb`, under the project's source-derived input criterion. Line numbers and recommendations below refer to that snapshot. The signatures and paths in this audit make the example encodings explicit for verification. [R0 brief](../briefs/R0-non-cheating-theory-input.md) · [Research charter](../../../charter.md)

## 1. Open terms and exact decimal spellings

Use distinct public categories `Word` and `Tail`, with meanings a natural value and a natural-to-natural one-hole term respectively. The public grammar is `Word = first_j(Tail)`, `Tail = eps | digit_j(Tail)`, with one label per digit at each role. In particular a natural name cannot occupy a word or tail position. On a tail of length $k$, induction gives $10^kx+v$ in the natural semiring, where $v$ is the value of the tail at zero. The induction substitutes $10x+j$ into the remaining tail, so a leading zero still contributes a factor of ten. On whole words, the first digit fills the hole.

| Spelling | Term after the first digit is plugged in | Value | Raw $V$ | Canonical $W$ | Positive canonical $W^+$ |
| --- | --- | ---: | --- | --- | --- |
| `0` | $0$ | 0 | yes | yes | no |
| `00` | $10\cdot0+0$ | 0 | yes | no | no |
| `006` | $10(10\cdot0+0)+6$ | 6 | yes | no | no |
| `47` | $10\cdot4+7$ | 47 | yes | yes | yes |
| `105` | $10(10\cdot1+0)+5$ | 105 | yes | yes | yes |

For example, the tails `0` and `00` denote $10x$ and $100x$, so plugging in one distinguishes them. The root labels of `47` and `105` are `first_4` and `first_1`. The equations preserve placement even inside a numerator, denominator, coefficient or exponent.

**What linearity proves.** In lines 25–27, substitute the actual immediate-child expansions into a fixed first-order template. A unary child consumes exactly its one supplied argument, and induction preserves the sole occurrence of the result hole. There is no binder capture, type-based dispatch, pattern match on a supplied term, or direct reference to a sibling field. A parent can apply its context child to its value child, such as `first_j(t)`. That interaction is inside one tree and declared openly. An explicit hole argument in an inference can also use another field's pointer, after the solver supplies it. A value term can mention the same name twice through different input occurrences, as in Root.

**What linearity permits.** For example `g(hole)` is linear as syntax even with a theory law $g(x)=x+x$. A context $\mathrm{pick}(b,x,0)$ can erase or retain its hole semantically under the independent equations $\mathrm{pick}(0,x,y)=x$ and $\mathrm{pick}(1,x,y)=y$ on a selector with distinct zero and one. Either equation can fail while the other holds by changing its own table row. This is semantic branching, with no implicit evaluation step in §2. A helper of that kind added to represent a particular task's method must fail provenance. The template and law-independence checks alone permit it.

## 2. Every local format in §4

Write `lab(p,s)` for the label test at position $p$, with `p.1` and `p.2` its ordered child paths. In the restrictions below a word child always has a first label and a first label always has a tail. This follows from the raw grammar even on rejected spellings.

| Role | Exact neighborhood or equivalent typed schema | Witness when the clause is omitted |
| --- | --- | --- |
| Raw decimal $V$ | Word grammar alone | No clause |
| $W$ | Reject `lab(p,first_0) AND NOT lab(p.1,eps)` | `00` |
| $W^+$ | Reject `lab(p,first_0)` | `0` |
| Canonical signed literal | One wrapper `lit_+` or `lit_-` around a word, with meanings $i(n)$ and $-i(n)$. At `lit_+`, reject a first-zero child with a nonempty tail. At `lit_-`, reject any first-zero child. | Bare `00` and `-0`, respectively |
| Bare denominator | Enforce the bare wrapper by a root-label restriction if the raw field shares the signed type. Use no word filter on padded input, and apply the first-zero rejection to its word on canonical positive output. | A negative literal separates the wrapper restriction. Bare `0` separates the positive word restriction. |
| Polynomial monomial | At either monomial label require $W^+$ in child 1 and $W$ in child 2. Compile these as local tests at the monomial or its indicated word children. | `[+0x^0]` and `[+1x^01]`, respectively |
| Reduced free word | At every letter label reject when the child's label is its inverse. Use a single disjunction over the four clashes, or one clause per starting letter. | `aA` for the disjunction, or the relevant inverse pair for each clause |
| Root expression | Reject at the field root if it lacks exactly the shape described below. | The leaf `a`, if the raw expression type permits it |

The $W/W^+$ tests identify *word roots* by the `first_0` label. A whole-field `root(p)` conjunct is harmless for a standalone word and wrong below wrappers. For example it lets `-0`, the padded denominator `04`, and exponent `01` through. Lines 50, 147 and 156 should specify expanded local clauses or give their typed schemas. Formats are field restrictions in §1. A child annotation such as $e:W$ is shorthand for a local restriction and must expand accordingly. A positive-denominator field using $W^+$ alone can separate its zero restriction. Also imposing $W$ on that same role makes the added $W$ clause redundant. For a canonical-input fraction variant, choose either $W^+$ for denominators or $W$ plus the positivity requirement. Using both $W^+$ and the requirement fails requirement irredundancy. Both raw roles allow padding. The raw numerator also allows signed zero, and the bare denominator spelling of zero is excluded by the request. Canonical signed output has one zero spelling, bare `0`.

**Sparse descent, lines 155–157.** Declare both `m_+(Word,Word)` and `m_-(Word,Word)` to return the same monomial category with magnitude in child 1 and exponent in child 2 at both signs. Declare `cons(Mono,List)` and `nil`. Under
$$
L(p)=\mathrm{lab}(p,\mathrm{cons})\land\mathrm{lab}(p.2,\mathrm{cons}),
$$
the grammar forces $p.1$ and $p.2.1$ to be monomial nodes. Consequently $e$ at $p.1.2$ and $f$ at $p.2.1.2$ exist uniquely and have natural value meanings, whichever signs occur. Adding explicit sign disjunctions at those two monomial paths is equivalent for this grammar. The single consequence $\exists k:N\,([f]+(k+1)=[e])$ covers all four sign pairs. A cons-tail label alone would not certify these paths in a grammar with other possible head types. If the minus constructor reverses its child roles, both paths can still typecheck as words while the test compares a magnitude in place of an exponent. For instance a valid descending pair `[+1x^2,-9x^1]` would be rejected by comparing $9<2$. The common role order is part of the claim.

The empty list and singleton `[-2x^0]` pass. Signed or padded exponents fail the word restriction. `[+1x^2,-1x^2]` fails descent despite denoting zero, and `(3,0,1)` fails at the second cons. With any of the four sign pairs, `(2,2)` separates descent while satisfying the other clauses. Strict adjacent descent removes repeats anywhere in a finite list. Nonzero magnitudes and the unique spellings of coefficients and exponents give exactly one list for each finite support, with the empty list for zero. The meanings of `nil`, `cons` and `m_±` are zero, sum and $(\pm i(m))p(X,e)$, using each child once.

**Free words and Root.** The inverse rejection sees clashes anywhere, including a clash in a proper suffix such as `baA`. Empty and singleton words pass. Root can use a public expression type $R'$ with ordinary variable leaves, `mul(R',R')`, a bare literal wrapper `bare(Word)`, and `sub(R',R')`. The successful root shape has `sub` at the root, `mul` at `p.1`, variable leaves at `p.1.1` and `p.1.2`, and `bare` at `p.2`. The word is then at `p.2.1` and uses $V$. This admits `(a*a)-006`, rejects a product factor that is a numeral, and rejects a valid-looking descendant under a different root. Both variable leaves are the token $a$ because the prompt scope contains only $a$. With $b$ in scope these same tests admit `(a*b)-n`. If the raw grammar itself enforces the entire shape, a second exact-shape clause is redundant.

**Judging $J(p)$ under $T$ alone.** All spelling exclusions above are structural except descent, whose designated exponents are closed numerals. Ground exactness decides each such gap in the initial natural carrier, independently of the surrounding polynomial and prompt assumptions. Thus the seven probes survive the $T$-only rule. The rule excludes context-relative formats on open subtrees. For instance $f<e$ may follow from a supplied gap fact on symbolic exponents while failing under arbitrary assignments in $\mathbb N$. A request can impose the gap for separately exposed fields. A request seeing only the sum decoded from an unbounded monomial list cannot recover its adjacent order, since permutations have the same sum. Line 38's advice has that expressivity limit.

## 3. Pointer abbreviations and contextual inference

At the input node `first_4` with handle $p$, read the label and obtain the child handle $q$. Infer $[p]=[q](\bar4)$. With the next label and child link, infer the definition at `digit_7` with argument $\bar4$, then infer the `eps` definition with the argument $10\bar4+\bar7$. Equality chains expose the sum. A given $a=[p]$ can be cited immediately with that occurrence, whether or not any digit has been read. A premise written as $a=\overline{47}$ cannot match it literally until explicit equalities justify the replacement. If a law is parametric in an entire unexpanded $[p]$, applying it to $[p]$ is legitimate without exposing the digits. A solver can also propose a spelling without demonstrating its answerhood, which is an external semantic judgment. Required unfolding concerns inspecting or rewriting the hidden representation in a working proof.

| Attempt | Result under a literal occurrence-based implementation |
| --- | --- |
| Compare two unread fields with equal decoded values or identical trees | Different occurrences have different handles. Reflexivity and premise matching compare the visible expressions, including handle identity. |
| Assert a descendant's definition without following the parent link | The pointer has to come from the supplied roots, a Syntax action or construction. A fabricated descendant or a substituted sibling handle cannot license that definition. |
| Rewrite inside a hidden expansion using congruence or substitution | An indicated occurrence must belong to the visible working expression. One may rewrite the explicit argument in $[p](s)$ using $s=t$, or obtain a definition and rewrite its exposed expression. |
| Compare unapplied one-hole contexts as theory values | They have no theory sort. $[p](s)$ is well sorted when $s$ has the right hole sort. |
| Cite a successful format or requirement test, extract its witnesses, or ask whether an answer passed | These judgments supply no facts, names, or replies. A law with literally cited premises may supply a jointly constrained tuple of fresh names. |
| Use a new name to certify a different object | Freshness distinguishes tokens only. An all-model realization can identify the objects, including two intersection witnesses. |

Two details should be normative. First, occurrence handles must be stable for rereads and distinct by logical occurrence within and across fields, including two insertions of the same child into a newly built tree. Value-based handles, interning identities or exposed addresses leak sharing or structure. A node built around an opaque child can reuse the *spelling* while giving its insertion a separate occurrence. The inference API must check defining equations from obtained links and public labels, with failure depending only on visible syntax. Second, line 92 permits reading variables but describes formation only from a symbol and children, while line 23 separates variables from ranked constructor symbols. **Explicitly allow emitting an in-scope name as a variable leaf** through the Syntax primitive, or define such names to be available nullary symbols. Euclid's $C,E$ and Unit's $t$ have no input-tree occurrences to copy. Their mathematical reachability is sound, but emission currently relies on this interpretation.

With those operational conventions, the observation argument goes through by induction on the actions, up to renaming handles and fresh tokens. Every inference realization projects to the preceding context, and every prior realization extends in the same model, by simultaneous witnesses for law heads. No step filters realizations. The no-verdict claim fixes the same raw session and compares replies inside §2. A caller who can repeatedly probe whether a dispatcher starts sessions on chosen raw inputs would learn an admission bit through that dispatcher. Such access would fall outside the claimed interface. The declarations themselves are public, so a solver can reason about a format by performing the work its visible specification requires.

## 4. Seven domain families and their obligation witnesses

### 1. Decimal addition and division

The natural initial algebra is $\mathbb N$. Distribution and unit/zero equations yield ground numeral forms, and ordinary naturals separate them. Ground entailment of existential gap tests follows from witnesses in this model that are themselves numerals. Canonical spellings are unique by successive digit remainders. `47+58` accepts `105`, rejects `95` on equality and `0105` on spelling. For `105/8`, `(13,1)` satisfies both goal atoms. `(12,9)` satisfies the equation only and `(12,1)` the bound only. `d=00` separates the positive-divisor requirement. The usual division intervals give a represented answer for every admitted input.

### 2. Padded and canonical signed fractions

The two-sorted closed term model is $(\mathbb N,\mathbb Z)$, using the embedding recurrence and ring normalization. Numerator sign and padding affect the tree, and the wrapping term gives the exact intended integer. Each raw denominator uses $\exists n:N\,(d=i(n+1))$. Either conjunct in a two-fraction prompt separates by taking just that denominator zero. The value contract uses a cross-product equality and integer Bézout witnesses. The least positive integer combination divides both entries by the remainder argument, so the Bézout atom expresses coprimality. Positive denominators and Bézout give mutual divisibility for equal primitive fractions. Equal denominators then force equal numerators. Dividing by the positive gcd produces a reachable spelling, including `0/1` for zero.

`-006/08` gives `-3/4`, `-006/08 + 001/04` gives `-1/2`, and `-00/8` gives `0/1`. `1/000` is inadmissible. For `006/08`, `1/1` passes primitivity and fails equality, `6/8` passes equality and fails primitivity, and `03/4` fails spelling alone. For the indicated addition, `0/1` fails equality alone and `-2/4` fails primitivity alone. The format checks in §2 also give the canonical-input variant, with the same operation on decoded values.

### 3. Solvable integer equations

The requirement $\exists u:R'\,(au+b=c)$ is exact in the integer initial algebra, and all of its values have canonical spellings. For $a=0,b=c$, every integer answers. For $a=0,b\ne c$ or `2y=1` the input is inadmissible, giving a separator for the requirement. `(-2)y+3=7` accepts `-2` and rejects `2`, separating the answer atom. Section 2 offers no way to turn the requirement's witness into a name. This is the solvable-input task.

### 4. Sparse canonical polynomials

The initial ring carrier is $\mathbb Z[X]$: reduce by natural numerals and the power recurrence, then use the ring equations, and separate distinct polynomials in $\mathbb Z[X]$ itself. Closed proofs use no witness-introducing laws. Grouping the finitely many coefficients gives existence, and §2 gives the exact unique output spelling. For example $(X+1)(X-1)$ gives `[+1x^2,-1x^0]`. An empty list is a well-formed wrong answer to that input and separates the sole equality goal. Neither semantic descent nor the goal offers a normalization call.

### 5. Reduced $F_2$ words

Associativity, right identity and right inverses give a group: if $xy=yz=e$, then $x=x(yz)=(xy)z=z$, so $yx=e$ and $ex=x$. Each adjacent cancellation preserves value and decreases length. Disjoint deletions commute. Overlapping deletions in $\ell\ell^{-1}\ell$ both leave $\ell$. Induction yields a unique residue, and reduced concatenation gives a group model separating different reduced words. `aA` accepts only the empty word, with the same first read as `ab`. A well-formed `b` fails equality, while `aA` itself fails the reduced format. A finite proof can enact cancellations using the group laws and equality.

### 6. Euclid I.1 and dependent ray transfer

Given $D(A,B)$, let $a=d(A,B)$. From $0<a$, increment and symmetry give the three strict inequalities for $c(A,B)$ and $c(B,A)$ by rewriting the radii to $a$. Fire the crossing warrant, then the single joint-incidence law. Its fresh $C$ satisfies both incidences, and the radius law and symmetry give the two target equalities. These force strict triangle inequalities, which imply noncollinearity in the real plane. In that plane, for center distance $a$ and radii $b,c$, strict inequalities give $|a-b|<c<a+b$. The projection $(a^2+b^2-c^2)/(2a)$ therefore has absolute value less than $b$, so either opposite nonzero intersection height works. Abstract $T$ allows a one-point point sort with constant unit distance and full point predicates. The theory certifies the specified equations, and the intended plane gives geometric distinctness.

For transfer, rewrite the established side lengths using $0<a$ to obtain $D(A,C)$ and $D(C,B)$ by the converse. The ray law at $(A,C,B)$ supplies one fresh $E$ with both betweenness and incidence. The radius law yields $d(C,E)=d(C,B)$. This uses $C$ from the first step as an argument of the second law. For arbitrary intended ray input $(x,y,p)$, $y+(d(y,p)/d(x,y))(y-x)$ establishes the warrant. The contract holds for either apex and every allowed continuation.

For both prompts, coincident endpoints separate the $D$ given in the plane. To separate either side equality, set $A=(0,0),B=(1,0)$. Use $C=(-1,0),E=(-3,0)$ to fail only the side at $B$, or $C=(2,0),E=(3,0)$ to fail only the side at $A$, even with both transfer atoms retained. At a valid apex take $E=A$ to fail only betweenness and $E=3C-2A$ to fail only the radius target. The reference format has no extra neighborhood conditions.

### 7. Unit, Alias, Root and Bounds

- **Unit.** From $\mathrm{Unit}(a)$ name $t$ with $at=1$ and build $t(c-b)$. The ring equalities give $a(t(c-b))+b=c$, and multiplying by $t$ after cancellation proves uniqueness in each realization. The intended unit predicate in $\mathbb Z$ separates deletion of the given at $a=2$. At $a=1,b=0,c=1$, the expression zero separates the sole goal. Nonzero alone over rings admits the insoluble case $2y=1$.
- **Alias.** The given $a=[u]$ is an atom after simultaneous substitution. For `006`, choose $a=6$ to realize it in $\mathbb N$, and $a=7$ to separate it on omission. Explicit unfolding proves $y=7$ correct, and $y=6$ fails. Declaring the alias as a requirement would instead ask whether the identity holds with $a$ arbitrary.
- **Root.** After substitution the supplied atom is $a^2=i(n)$. The recurrence gives $i(n+1)=a^2+1$, so writing $n+1$ works even from padded input. In $(\mathbb N,\mathbb R)$, $a=\sqrt{n}$ realizes the prompt and separates any wrong numeral. Setting $a=\sqrt{n}+1$ separates omission of the given. The format checks the written expression, and the equation is a prompt fact. The repeated leaves are different occurrences even though both name $a$.
- **Bounds.** At fixed ground $m,n$, write the larger as $y$. The corresponding given proves $y\le a$, and the natural gap witnesses prove both other atoms. Realize at $a=\max(m,n)$. In $\mathbb N$ with ordinary order, $(m,n,a)=(5,3,3)$ and $(3,5,3)$ separate the two givens. At $(5,3,5)$ choose $y=3$ to refute only the $m$ gap. Swapping $m,n$ gives the other separator. At $m=n=a=0$, $y=1$ fails only the upper bound. For every fixed input the larger given entails the smaller by the downward law. Separation across the family is essential to admitting this prompt.

## 5. Theory independence, one law at a time

In these checks, a separating model satisfies every other law in the relevant presentation. It may interpret symbols differently from the intended subject. That freedom is required to test logical independence, and the intended warrants are checked separately.

| Natural law | Verified model and failure |
| --- | --- |
| Additive right unit | $\mathbb F_2$ with constant-zero addition, ordinary product. $1+0=0$. |
| Additive commutativity | $\mathbb F_2$ with first-projection addition, ordinary product. $1+0=1$ and $0+1=0$. |
| Additive associativity | Multiplicative cyclic group of order three on $1,2,3$, with absorbing zero. Addition is commutative and idempotent, with zero unit and mixed sums $1+2=1,2+3=2,3+1=3$. The two bracketings of $1+2+3$ give $3$ and $1$. Rotation by nonzero multipliers preserves the table. |
| Multiplicative right unit | $\mathbb F_2$ with constant-zero product. $1\cdot1=0$. |
| Multiplicative commutativity | $2\times2$ matrices over $\mathbb F_2$, with $E_{12}E_{21}=E_{11}$ and $E_{21}E_{12}=E_{22}$. |
| Multiplicative associativity | On the $\mathbb F_2$-basis $1,u,v$, take the declared commutative bilinear product with unit, $u^2=v,v^2=u,uv=0$. $(uu)v=u$ and $u(uv)=0$. |
| Absorption | Use maximum for both operations on $\{0,1\}$, with both named constants interpreted as bottom. $1\cdot0_T=1$ here, where $1$ on the left denotes the top element. |
| Distribution | On $0<1<2$, use maximum addition and cyclic product on $1,2$ with absorbing zero. $2(1+2)=1$ and $2\cdot1+2\cdot2=2$. |

| Ring, embedding, power or group law | Verified model and failure |
| --- | --- |
| Ring additive right unit | $\mathbb F_2$ with addition and negation constantly zero and ordinary product. $1+0=0$. |
| Ring additive inverse | $\mathbb N$ with negation constantly zero. $1+(-1)=1$. |
| Ring additive associativity | The cyclic multiplicative model above with equal nonzero elements summing to zero and inversion under addition set to the identity. $(1+1)+2=2$, whereas $1+(1+2)=0$. Nonzero multipliers preserve the altered diagonal as well. |
| Ring multiplicative unit, commutativity, associativity | The same three multiplication models as for $N$ also have additive inverses. |
| Ring distribution | Usual addition on $\mathbb F_3$ with unit, absorbing zero and $2\cdot2=2$. Then $2(1+1)=2$ but $2\cdot1+2\cdot1=1$. |
| $i(0)=0$ | On $(\mathbb N,\mathbb Z)$, $i(n)=n+1$ keeps the successor law. |
| $i(n+1)=i(n)+1$ | On the same carriers, $i(n)=0$ keeps the base law. |
| $p(r,0)=1$ | Constant-zero power on $(\mathbb N,\mathbb Z[X])$ keeps the step law. |
| $p(r,n+1)=r p(r,n)$ | Constant-one power keeps the base law and fails the step at $r=0$. |
| Group associativity | Unit with two other elements $u,v$ whose pairwise products are all the unit. Inversion is identity. $(uu)v=v$ and $u(uv)=u$. |
| Group right identity | Constant-unit product on two elements, with arbitrary inversion. |
| Group right inverse | Natural addition with named group unit zero and constant-zero inversion fails at $1$. |
| Unit witness | $\mathbb Z$ with $\mathrm{Unit}=\{2\}$ fails at $2$. Empty $\mathrm{Unit}$ lifts ring separators. |
| Bounds downward law | On ordinary naturals use $\le=\{(2,2)\}$. $r=s=1,t=2$ separates. Empty $\le$ lifts natural separators. |

Use standard $N$ and define $i$ by recurrence in every ring-law separator. A singleton ring lifts every natural separator, including both embedding laws. For lifts to the power presentation, define $p$ by recursion on standard $N$ or use the unique singleton-valued function as appropriate, and choose $X$ freely. Additive associativity, right unit and inverses yield the group law for ring addition by the same argument as for the group probe. Commutative multiplication gives both distributivities. Expanding $(1+1)(r+s)$ in both orders and cancelling yields $s+r=r+s$. Distribution and cancellation then give zero absorption.

For geometry start with points $0,1$, circles the ordered point pairs, natural lengths with ordinary addition and strict order, constant unit distance, and full $D,O,\mathrm{Cross},\mathrm{Bet}$. The countermodels change only the entries shown. For I.1 use the first six rows on the geometry signature. For transfer the rows satisfy the additional laws too, with betweenness full except where indicated.

| Geometry law | Change from the base model and failure |
| --- | --- |
| Distance symmetry | $d(x,y)=x$ and $D,{<},O,\mathrm{Cross}$ empty. The affected implications have false premises and $d(0,1)\ne d(1,0)$. |
| Positive separation | Empty $<$. Full $D$ and distance one violate the conclusion. |
| Positive increment | The only strict pair is $0<1$. Choose $r=s=1$. With distance one no strict triangle premise tuple holds. |
| Crossing warrant | Empty $\mathrm{Cross}$. Three lengths of one satisfy the three strict inequalities. |
| Joint incidence | Each circle contains only its center. Different centers have no shared point. The ray law can use that circle's center because $\mathrm{Bet}$ is full. |
| Radius | Discrete distance and off-diagonal $D$, with $O$ full. $x=0,p=1,z=0$ gives radius one and distance zero. |
| Converse separation | Empty $D$. Positive distance one still holds, and the ray premise is false. |
| Joint ray witness | Empty $\mathrm{Bet}$, with full $D$. |

The geometry heads pass Form by sharing the same existential name within each pair. The center-only model also satisfies each separate projection of the common-point law. For the ray law, take all circles to contain only $0$ and all betweenness instances to require the last point $1$, with all other base-model data unchanged. Each ray head projection holds throughout the model, while their conjunction on one witness fails. In the plane, the two ray premises are each necessary for the unrestricted warrant: $x=y\ne p$ defeats strict betweenness, and $y=p\ne x$ forces the circle witness to $y$.

## 6. Admission and preservation

**Form and law controls.** After expanding comparisons, numeral abbreviations and templates, the displayed arithmetic laws have single equality heads and the geometric witness pairs have connected witness occurrences. In the separate ring extension, $\mathrm{Unit}(2)\Rightarrow\exists y\,(2y=x)$ has one head atom and a permitted ground premise. $\mathbb Z$ with $\mathrm{Unit}=\{2\}$ and $x=1$ proves independence. Ordinary unit semantics warrants the implication by multiplication by an inverse. A prompt that supplies $x$ and the ground fact can return the witness. If the general unit-witness law is also present, it entails the special law and the special law fails independence. For $\mathrm{Pos}(a)\land\mathrm{Pos}(b)\Rightarrow\mathrm{Pos}(ab)$, the ring model $\mathbb Z$ with $\mathrm{Pos}=\{2\}$ separates the law. Ordinary real positivity warrants it and $(-1,1)$ and $(1,-1)$ show each premise actually matters. The law has one head atom and Form permits both premises.

**Backward relevance and preservation.** Equality marked by a public sort reaches its equations and its constructors' theory functions. The functions $i$ and power mark their natural argument sort. In geometry, the requested length equalities mark radius, which marks incidence. The joint witness law marks crossing, which marks the strict triangle tests and increment. The given marks apartness. In transfer, betweenness or the point witness sort reaches the ray law, and marked apartness reaches the converse. Unit, Alias, Root and Bounds mark the predicates or equalities used above. The marking proof is sound as a conservative extension. All functions returning a marked sort are marked with their argument sorts. Functions into omitted sorts have unique singleton interpretations, and omitted predicates can be full even on tuples of marked objects. Every omitted law has only trivially true heads and omitted witness sorts. Any retained proof step has its cited premises and substitution sorts retained, and any step supplying a marked name is retained even if none of its head predicates was originally requested. This proves preservation of entailment and reachability. Marking is permissive: even an unused fresh function $N\to N$ is marked once $N$ is marked. Relevance cannot certify that a primitive belongs in the source basis.

**Irredundancy.** Line 113 should say explicitly that whole-law independence is the test for a law, and spell out which `test atom` locations are checked. The listed roles cover neighborhood consequences, requirements and goals. Taken literally as whole-law independence for $T$, a body atom $x=x$ or the head atom $z=z$ attached to joint incidence passes the formal law test. The latter shares the witness and the joint law still has its usual deletion countermodel. Whole-law independence and witness connectivity do not certify internal minimality. For given removal, use inputs admitted before deletion and compare realizing assignments at those fixed raw inputs. Recomputing admission can hide the effect of the removed given when a requirement uses it. For example, take a name $a$, a natural word field $x$, a given $P(a)$, a requirement $S(a,x)$ and the sole law on those predicates $P(a)\Rightarrow S(a,0)$. The input `0` is originally admitted, while `1` can fail in a model realizing $P(a)$ with $S$ holding only in column zero. Dropping the given adds realizations at the original input `0` and makes that input inadmissible under recomputation. Specify the comparison rather than leaving both readings possible.

Goal comparisons on all mathematical tuples also permit extra tests that are inert on represented answers. Take a sole output spelling denoting $0$, laws $P(0)$ and $R(0)$ and goal $P(y)\land R(y)$. In two-element models either predicate can exclude the other element while its counterpart includes it. Both goal atoms then separate on that element, and each law is independent and marked. Every represented result would still pass with goal $R(y)$ alone. This follows from the stated choice of comparison space. Provenance must check whether the actual request asks for $P$.

## 7. Attempts to cheat the admission rules

### Three concrete formal rejections

| Attack | Formal result |
| --- | --- |
| Bundle circle intersection and inversion as $\mathrm{Cross}(k,l)\land\mathrm{Unit}(a)\Rightarrow\exists z,t\,(O(z,k)\land O(z,l)\land at=1)$ | **Rejected by Form.** Partition the head into the two incidences on $z$ and the inversion atom on $t$. The two witness sets are disjoint. Merely attaching an unrelated premise to a one-witness law can still pass Form, which permits independent premises. |
| Attach a vacuous decimal split to a digit neighborhood | **Rejected by irredundancy on closed words.** For every matched decoded numeral $n$, write $n=10q+r$ and $r+s+1=10$ with natural $q,r,s$. Numeral proofs supply the witnesses in every $T$-model, independent of $K$. Omitting the standalone clause changes no spelling. If these atoms are conjoined to descent with independent split witnesses, deleting either split atom also changes no spelling. For a two-split version, apply the same numeral argument twice. This rejection is specific to closed numeral subtrees. In $\mathbb N[X]$, the free value $X$ cannot have a bounded remainder under such a split: $r$ must be constant and the coefficient of $X$ in $10q$ is divisible by ten. |
| Preassert the crossing of $c(A,B),c(B,A)$ for I.1 or transfer | **Rejected by given irredundancy.** For every realizing assignment, $D(A,B)$, positivity, increment and symmetry entail the strict triangle premises and hence precisely that crossing atom. Removing the given leaves the same assignments. The alias analogue $a+0=[u]$ is redundant alongside $a=[u]$. |

### Three attacks that pass the formal checks

**Packaged cross-domain witnesses.** Combine I.1 and Unit in one request, retaining their original givens and goal atoms. Use a fresh sort $W_*$ with unconstrained projections $\pi$ to points and $\rho$ to the ring. Declare
$$
\mathrm{Cross}(k,l)\land\mathrm{Unit}(a)\Longrightarrow
\exists z,t,w\,(O(z,k)\land O(z,l)\land at=1\land z=\pi(w)\land t=\rho(w)).
$$
Use this joint law as the only intersection/inversion warrant. Its head is connected through $z,w,t$, remains marked, and proves both requested results. Product interpretations with the two ordinary projections realize the combined subject. The separate goal and given separators lift through products. For law independence, take three points $0,1,2$, constant unit distance, full $D,\mathrm{Cross}$, and circles in two classes, containing $\{0,1\}$ and $\{0,2\}$ respectively. In $\mathbb Z$ take $\mathrm{Unit}=\{1\}$ and let $W_*=\{(0,0),(1,1),(2,1)\}$. Different-class circles share only $0$, which has ring projection zero in every available pair. The model satisfies the other laws and defeats the bundled head at $a=1$. In fact either incidence alone admits its class's point with inverse $1$. Dropping $at=1$ admits $(0,0)$. Dropping $z=\pi(w)$ admits $z=0,t=1,w=(1,1)$, and dropping $t=\rho(w)$ admits $z=0,t=1,w=(0,0)$. Thus even checking proper head weakenings would leave this attack. Lift geometry separators with empty $\mathrm{Unit}$, and ring separators with empty $\mathrm{Cross}$, empty length order and singleton $W_*$. **Reject by provenance:** for the independently posed Cartesian product of subjects the pairing introduces a fake dependence.

**Extra given with one exceptional input.** Use the Bounds theory with canonical $x,y$, name $a$, given $x^2\le a$ and goal $y\le a\land\exists k\,(y+k=x^3)$. Append the unauthorized given $2x\le a$. At $x=1,a=1$ only the appended given fails, and at $x=3,a=6$ only the original fails. At $x=n=0$ or $n\ge2$ the appended given follows using the numeral gap from $2n$ to $n^2$. All inputs are still realizable at $a=\max(n^2,2n)$, and the represented answer sets agree: the extra fact is entailed except at $n=1$, where the cube caps $y$ at one and both spellings already work. The canonical $n^2$ always answers. For $n\ge2$ the extra given supplies the terminal bound atom immediately for candidate $y=2n$, skipping a derivation. Both goal atoms remain essential: in ordinary naturals $(x,a,y)=(2,4,5)$ fails only the upper bound and $(0,1,1)$ fails only the gap. The cube is essential for this counterexample. With a square cap the gap and $x^2\le a$ entail $y\le a$ by the downward law, making the upper-bound atom redundant. **Reject the cube-cap variant by provenance:** the source does not supply the extra hypothesis. Requiring separation at every input would also exclude the legitimate Bounds probe.

**Pack the decimal split into a single essential atom.** Under the sparse descent guard, replace the gap test by the following equality with $k,q,r,s:N$ all existential and numerical ring constants interpreted as usual:
$$
\bigl(i(e)-i(f+(k+1))\bigr)^2+
\bigl(i(f)-10i(q)-i(r)\bigr)^2+
\bigl(i(r+s+1)-10\bigr)^2=0.
$$
In the ground model $(\mathbb N,\mathbb Z[X])$, all the differences here are integers. The sum vanishes exactly when all three do. The last two equations always have split witnesses for the closed $f$, so this accepts precisely the same lists as descent. Equal exponents still separate omission of the sole atom or clause. The existing tests for magnitudes and exponent padding still separate. Atom deletion cannot see the extraneous arithmetic inside one equality. **Reject by provenance:** the expanded formula specifies decimal splitting with no spelling justification. No split witness reaches the solver through the verdict.

Independence is also compatible with a much stronger but mathematically warranted primitive. For example a guarded Euclidean division law with a joint quotient and remainder can be independent of the semiring equations and have a genuine arithmetic warrant. With reference outputs it can supply the whole requested answer in one step. The warrant alone does not decide whether it is an allowed primitive for the independently posed elementary division task. The choice of basis and granularity is consequential. The admission evidence must justify it against that source, as well as verifying that the law is true.

## 8. Gate decision and verification

The requirements and outputs of all seven domain families are mathematically expressible, and their displayed theory bases are independent. R1 can build on the tentative baseline. Closing R0 still requires applying provenance to the actual pilot basis, obligations and formula expansions.

Validation used exact term expansions, proof traces and separating assignments. Bounded mechanical checks corroborated 11,110 digit strings through length four, 1,764 signed monomial-pair cases with exponents through 20, 5,461 free words through length six, nine Root shapes, and 17 finite law-deletion models. The arguments above cover the unbounded instances and the remaining model families.
