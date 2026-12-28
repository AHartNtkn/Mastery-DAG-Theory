# R0. Non-cheating theory input

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Tentative solution (unapproved working baseline for R1; audited by orchestrator and Sol)** · Baseline [`9888b93`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/9888b93)

The [R0 input](../briefs/R0-non-cheating-theory-input.md) is exactly $I=(T,R,Q)$. The theory says what follows, the representation says how an object is written and what it means, and a request says what is given and what would count as an answer.
All declarations are finite. Spellings and finite derivations have no fixed size bound. [R1](../briefs/R1-deriving-skills-from-theory.md) gets these declarations and the fixed actions of §2. Skills, dependencies, effort and optimizer parameters have no input fields.

## 1. Three declarations

### Theory $T$

Use a finite many-sorted signature $\Sigma$ of total functions (including constants) and relations, with actual equality and nonempty carriers. Atoms are equations and relation applications on sorted terms. Take $T=(\Sigma,A)$ with $A$ a finite set of laws in the conjunctive fragment of coherent logic.

$$
\forall\vec x\;\bigl(\bigwedge F(\vec x)\ \Longrightarrow\ \exists\vec z\;\bigwedge H(\vec x,\vec z)\bigr).
$$

Empty premises mean true. All conclusions hold for **one** tuple of witnesses. Equations have no preferred direction. A *test* is an existentially quantified conjunction of atoms, possibly true.
A context $K$ consists of local names with sorts and assumed or established atoms over them. Write $K\models_T P$ for truth in every $T$-model under every assignment realizing $K$. Distinct tokens may denote the same object. No semantics for a symbol is supplied by code.

### Representation $R$ — open terms with spelling constraints

Public spellings are finite typed terms over a ranked alphabet and the variables in scope. A public type may be a theory sort (interpreted identically) or a syntax category such as words. Its meaning is a term of sort $s$, optionally with one hole of sort $r$. A name of sort $s$ is an ordinary variable of public type $s$ and denotes itself. Only types with value meanings can be fields.

Each constructor has one public type signature and one **linear term** for its meaning. Write $[t]$ for an ordinary meaning and $[t](x)$ for a context with hole $x$.
For $c(t_1,\ldots,t_k)$ its defining equation has left side $[c(t_1,\ldots,t_k)]$ or $[c(t_1,\ldots,t_k)](x)$ according to result type. The right side is a sorted $\Sigma$-term with each child placeholder occurring once and $x$ occurring once if present. A value placeholder is nullary, a context placeholder unary. There are no other variables.
This is ordinary substitution of finite terms. Induction on the spelling gives a unique expansion, linear in any remaining hole. Plugging a hole creates no binding or stored state. Only immediate children supply placeholders.

A format is a public field type with a finite conjunction of constraints of the following form.

$$
\forall p\text{ in the spelling},\qquad L(p)\Longrightarrow J(p).
$$

The neighborhood $L(p)$ combines Boolean tests for root, variable occurrence, path existence and public label at fixed finite downward paths from $p$ (including the empty path). A missing path satisfies no label or variable test.
$J(p)$ is either structural rejection or a theory test on the meanings of designated value subtrees at paths guaranteed present and typed by the neighborhood.
Require the test to follow from $T$ alone, with free names arbitrary. Structural rejection forbids that neighborhood outright. Write $t:F$ for satisfaction on a well-scoped spelling.
Thus a format can compare adjacent written exponents of unbounded size. It cannot use assumptions to certify its own input, inspect another field, assign auxiliary states or prescribe a traversal. Context-dependent mathematical requirements belong in the request.

**Place value.** With natural numerals $\bar j$ and $0\le j\le9$, let a word start with digit $j$ and a tail. A tail is empty or another digit followed by a tail. Declare

$$
[\mathrm{first}_j(t)]=[t](\bar j),\qquad
[\mathrm{digit}_j(t)](x)=[t](\overline{10}x+\bar j),\qquad
[\epsilon](x)=x.
$$

A tail $w$ denotes $10^{|w|}x+\operatorname{value}(w)$ by induction. Thus `47` has **4 at the root** and expands to $10\cdot4+7$.
The ordinary numeric value of a suffix alone cannot support prepending. Prepending `1` must distinguish `0` and `00` although both have value zero. Their open terms are equivalent to $10x$ and $100x$ respectively. No length query is needed.
Raw $V$ accepts every word. At the word root $p$, canonical $W$ rejects a $\mathrm{first}_0$ label with a nonempty tail. Positive canonical $W^+$ rejects every $\mathrm{first}_0$ label there.
Both clauses test the constructor label at the word root and use no whole-field $\operatorname{root}(p)$ test. The same clauses apply to standalone words and word children in signed literals, fractions and monomials.

### Requests $Q$ — contextual sequents

A finite nonempty set of requests uses the notation

$$
\Gamma\quad\vdash\quad y_1:Y_1,\ldots,y_k:Y_k\ \mid\ B.
$$

The prompt $\Gamma$ declares sorted names, input fields $x:F$, **given** atoms and **required** tests. Givens and requirements use only prompt names and input values. The test $B$ may also mention the answer values. These declarations are simultaneous. A name is supplied symbolically, a field by a spelling, and a given as a fact.

For raw input spellings $u$ over the prompt names, let $K_u$ consist of those names and exactly the given atoms with $[u]$ substituted simultaneously for the fields. Meanings exist on all raw terms. Use the following judgments.

$$
\begin{aligned}
u\text{ is admitted}
 &\iff u:F\ \land\ (K_u\models_T \textstyle\bigwedge\mathrm{requirements}([u])),\\
v\text{ answers }u\text{ in }K
 &\iff v:Y\ \land\ (K\models_T B([u],[v])).
\end{aligned}
$$

Formats apply componentwise. Answerhood presupposes an admitted input. $K$ must be reached from $K_u$ by §2 and $v$ may use just the names then in scope. Neither judgment adds facts or extracts test witnesses. For example, giving $a=[u]$ constrains the interpretation of $a$. Requiring it would ask whether it already follows.
Each prompt must admit some instance and every admitted instance must have a reachable represented answer. These are proof obligations, with no method or bound supplied. Realizability in the intended subject matters separately (§3). Singleton carriers and full relations always satisfy the positive fragment.

### Exact ground case

Take no names or given atoms, a closed term of each sort and no existential law heads. By §3 these are single-conclusion definite Horn laws. For every closed test $P$,

$$
\varnothing\models_T P\quad\Longleftrightarrow\quad M_T\models P.
$$

Close ground atoms under ground law instances and equality rules. Quotient closed terms by the resulting congruence and interpret relations by membership in the closure. Substitution makes this well defined. Every valuation has term representatives, so closure makes $M_T$ a model.
Evaluation in any model respects every inference and induces a homomorphism from $M_T$, preserving atoms, conjunctions and existential witnesses. The converse uses $M_T$ itself. Finitary closure gives each generated atom a finite proof.
All spelling, domain and answer tests therefore have exactly their initial-model meanings after expansion. No step in this case adds names or changes consequences.

## 2. The generated one-step interface

Give the solver the static declarations, the public inputs and the givens. In working formulas write an unexpanded field as $[p]$ where $p$ points to its actual root. Use the same notation for any subtree, with an explicit argument for a one-hole meaning. These are abbreviations for §1 terms, never fresh object names.

- **Syntax.** Read one public symbol or variable, follow one child link of a read node to an opaque pointer, form one node from a symbol and available children, or emit an in-scope name as a variable leaf. Only public typing, arity and scope govern construction. A noncanonical spelling is buildable.
- **Inference.** Instantiate one law on explicit working terms with cited, literally matching premises. Assert its head using fresh names for all its witnesses together. Alternatively apply one equality rule with explicit data (reflexivity, symmetry, transitivity, congruence or substitution at one indicated occurrence). The defining equation at a read node with its obtained child pointers and any explicit hole argument is an equality instance, e.g. $[p]=[p.1](\bar4)$ at `first₄`. At a variable it is $[p]=a$ for the token read there.

Pointers are stable on reread and distinct for different logical occurrences, including across fields and at two insertions of the same child. Pointer identity exposes no value-based interning or underlying sharing.
Matching sees explicit syntax and pointer identities, even on failure. For the same prompt and actions, inputs agreeing at every node read so far therefore give identical observations up to pointer renaming. No implicit unfolding, evaluation, matching search or comparison of hidden trees occurs. In particular a given $a=[p]$ is usable immediately. Exposing its numerical meaning takes explicit equalities. Unfolding by induction recovers exactly §1.

**Soundness.** Every realization before an inference extends in the same model. The law gives simultaneous witnesses and freshness permits assigning them. Equalities preserve every realization. Restriction gives the converse projection. By induction no run filters the original realizations. Success must hold for every allowed choice of the introduced objects. Naming a second intersection need not give a different point.

**No verdict channel.** Fix the public constructors and meanings, theory, names, raw fields and givens. Vary spelling constraints, requirements and goals. The same working actions on the same raw data have identical replies and failures up to fresh renaming. Induct on the run. Syntax depends only on public nodes and inference only on explicit terms, definitions and cited facts. Neither consults any varied condition.
A strategy may inspect the different static specifications. It cannot ask about a trial field, proof consequence, partial answer or final success. R0 promises neither complete proof search nor a decision procedure for the judgments.

## 3. Admission

**Form.** Check finite signatures, sorts, scope, occurrence of bound variables, linearity and path typing. Require that every format be used and every constructor be reachable in the raw grammar from a requested field type. Expand abbreviations. Treat sets as unordered, bound names up to renaming and equations up to reversal.
Require a nonempty head with no partition into two nonempty groups using disjoint sets of existential witnesses. This is a finite occurrence check. Such a partition distributes the existential quantifier over two independent conclusions. Without witnesses only a single atom qualifies. Two incidences of one witness qualify together. A common point and an unrelated inverse fail.
Premises can be independent or ground, as in $\mathrm{Unit}(2)\Rightarrow\exists y\,(2y=x)$.

**Backward relevance.** Seed with the symbols and sorts occurring in requests and $R$, including constraints and hole sorts. Mark argument and result sorts of marked symbols. For each marked sort mark its equality and all functions returning it. Mark a whole law, including all its symbols and sorts, if any head predicate (including sorted equality) or witness sort is marked. Iterate to stability and require the whole theory reached. A witness can supply a usable name even if its predicate is never queried.

**Preservation.** Restricting a full model gives a marked model. Expand any marked model by singleton carriers elsewhere, full unmarked relations and the unique functions into singleton sorts. Every unmarked law concludes only full relations or singleton equalities, with simultaneous singleton witnesses. Thus entailment on marked data agrees both ways.
Every term of marked sort uses only marked symbols and names, by the function rule. Keep the steps establishing marked facts or introducing marked names. Their premises and substitutions survive, and any needed public syntax can be rebuilt. Every omitted fact holds in the expansion with the omitted names assigned singleton values. Conversely marked runs replay in full. Thus domains and reachable answers agree, without a cost claim.

**Irredundancy.** The formal check in $T$ is whole-law independence. Each law must have a countermodel satisfying the others.
Omitting any one given, neighborhood constraint or test atom must change the set defined in its role, keeping the others fixed and test witnesses existential. Test atoms are checked in neighborhood consequences, requirements and goals.
Compare formats on scoped raw spellings, requirements on the input domain, and goals on mathematical answer tuples in models realizing admitted inputs.
For each given, fix the originally admitted raw inputs before omission and compare realizing assignments on those same inputs. Different inputs may separate different givens. No assumption may serve as evidence for itself.
For instance a universally available decimal split adds nothing to a spelling condition. A consequence of the other givens on every admitted input adds no assumption. These are proof obligations beyond parsing.

**Provenance.** Check the actual basis, public syntax and meanings, formula expansions, assumptions and requested outputs against the independently posed subject. Require a mathematical warrant for each primitive law independent of the task and notation. Justify one faithful public parse per spelling, exact constraints in both directions and joint realizability of each admitted prompt in the intended interpretation. Reject hidden work, auxiliary annotations and extra givens even when the answers agree. Audit evidence stays outside $I$.
Independence cannot certify origin. An auxiliary pairing sort can tie unrelated witnesses together, one exceptional input can distinguish an unauthorized bound, and a sum of squares can pack a decimal split into an essential equation. A recursive carry predicate $H$ can even present the right sums while dictating the intermediates. See [Sol's probes](R0-domain-stress-test.md#7-attempts-to-cheat-the-admission-rules). The identical triple could be a study of $H$ or a covert method for ordinary addition. No test of the triple distinguishes those sources.

## 4. Checks against the domains

The following are separate presentations using just the indicated symbols. Examples and existence proofs are audit evidence. None is a field of $I$.

### Decimal arithmetic

Use $N$ with $0,1,+,\cdot$, the commutative monoid equations for each operation (right identity, commutativity, associativity), $x\cdot0=0$ and $x(y+z)=xy+xz$. Write $\bar n$ for the sum of $n$ ones, empty sum zero. Distribution and identities reduce every closed term to a numeral and $\mathbb N$ separates numerals. Hence $M_T=\mathbb N$ up to isomorphism. Write $s<t$ for $\exists k:N\,(s+(k+1)=t)$ here.

| Prompt | Answer | Goal |
| --- | --- | --- |
| $x,y:V$ | $z:W$ | $x+y=z$ |
| $n,d:V$ requiring $0<d$ | $q,r:W$ | $n=dq+r\land r<d$ |

Successive unique remainders modulo ten determine exactly one canonical spelling, including `0`. Thus `47 + 58` accepts `105`, rejects `95` by value and `0105` by spelling. For $d>0$ the intervals $[dq,d(q+1))$ partition the naturals. For `105` and `8` the answer is `(13,1)`. The pair `(12,9)` violates only the bound and `(12,1)` only the equation.

#### Independence check for the example

On $\mathbb F_2$ change only addition to constant zero or first projection to separate its identity or commutativity respectively. For additive associativity adjoin absorbing zero to the multiplicative cyclic group $1,2,3$ generated by $2$. Use commutative idempotent addition with identity zero and $1+2=1,2+3=2,3+1=3$. Multiplication rotates these choices, but the bracketings of $1+2+3$ differ.
For multiplicative identity use constant-zero product on $\mathbb F_2$, for commutativity use $2\times2$ matrices over $\mathbb F_2$, and for associativity use commutative bilinear product on basis $1,u,v$ with unit $1$, $u^2=v,v^2=u,uv=0$ (compare $(uu)v$ and $u(uv)$). For absorption use maximum for both operations on two points with both constants bottom. For distribution use maximum on $0<1<2$ and cyclic multiplication on $1,2$ with absorbing zero (test $2(1+2)$).

### Signed fractions, equations and polynomials

Add a sort $R'$ with associative addition, $r+0=r$, $r+(-r)=0$, commutative monoid multiplication and left distribution. Add $i:N\to R'$ with $i(0)=0,\ i(n+1)=i(n)+1$.
The additive laws give a group (see below). Expanding $(1+1)(r+s)$ in both orders and cancelling gives additive commutativity. Ground terms reduce to integers separated by $(\mathbb N,\mathbb Z)$.

For independence reuse the three multiplicative monoid countermodels above over $\mathbb F_2$. For distribution use $\mathbb F_3$ with $2\cdot2=2$. For additive identity set addition and negation constantly zero on $\mathbb F_2$, for inverses use naturals with zero negation, and for associativity take the cyclic example above with $x+x=0$ and $-x=x$ (compare the bracketings of $1+1+2$).
Use standard $N$ and define $i$ by recurrence in these models. Lift natural countermodels with singleton $R'$. The maps $n\mapsto n+1$ and $n\mapsto0$ into $\mathbb Z$ separate the two $i$ laws.

**Fractions.** Integer literals wrap a word $n$ either bare or with one outer minus, denoting $i(n)$ or $-i(n)$. Raw signed input permits padding and negative zero.
Canonical signed spelling applies the local $W$ clause at the bare wrapper's word child and $W^+$ at the minus wrapper's word child. Denominators use the bare wrapper with $V$ on input and the local $W^+$ clause at its word child on output. Require positivity of each input denominator via $\exists n:N\,(d=i(n+1))$.
Return canonical signed $m$ and bare positive canonical $e$. For $a/d$ require $ae=md$. For $a/d+b/f$ require $(af+bd)e=mdf$. In each case also require $\exists s,t:R'\,(sm+te=1)$.
The least positive integer combination divides both entries by taking remainders, and every common divisor divides it. Thus the test means exactly coprimality. Dividing by the positive gcd gives existence. Bézout forces equal positive denominators for equivalent primitive pairs by mutual divisibility.
So `-006/08` gives `-3/4`, adding `001/04` gives `-1/2`, and `-00/8` gives `0/1`. `1/000` is outside the domain. `6/8` and `03/4` fail different conditions for `006/08`.

**Solvable equations.** For canonical integers $a,b,c$ require $\exists u:R'\,(au+b=c)$ and request a canonical integer $y$ with $ay+b=c$. This includes every solution when $a=0,b=c$ and excludes `2y=1`. The test supplies no $u$.

**Sparse polynomials.** Add $X:R'$ and $p(r,0)=1,\ p(r,n+1)=r\,p(r,n)$ for $p:R'\times N\to R'$. Ground reduction now gives integer polynomials, separated by $\mathbb Z[X]$. Lift the preceding models by recurrence or singleton interpretation. Constant-zero and constant-one powers separate the respective laws.
Input uses bracketed $+,-,\cdot$, $X$ and canonical integer literals with their ordinary term meanings (subtraction adds a negative). Output is a list with empty meaning zero and cons meaning sum.
Both constructors $m_+(\mathrm{Word},\mathrm{Word})$ and $m_-(\mathrm{Word},\mathrm{Word})$ return the public category $\mathrm{Monomial}$, with magnitude $m$ in child 1 and exponent $e$ in child 2. Their meanings are $(\pm i(m))p(X,e)$.
Apply the local $W^+$ clause at child 1 and $W$ at child 2 of either monomial constructor. With $\mathrm{cons}(\mathrm{Monomial},\mathrm{List})$, the single descent constraint tests for $\mathrm{cons}$ at both $p$ and $p.2$.
Those labels uniquely determine the two exponent subtrees as words at $p.1.2$ and $p.2.1.2$ for either sign. Compare their $N$-values by $f<e$, with $f$ the next exponent and $e$ the current one. The sole goal is polynomial equality.
Finite support gives exactly one such list, empty for zero. A zero coefficient, a padded exponent and the exponent sequences $(2,2)$ and $(3,0,1)$ pinpoint the spelling restrictions.

### Reduced free-group words

Use $e,a,b$, multiplication and inverse with associativity, $xe=x$ and $xx^{-1}=e$. If $xy=yz=e$, then $x=x(yz)=(xy)z=z$, giving left inverses and left identity. Independence witnesses respectively are a unit with two other elements whose mutual products and squares equal the unit (identity inversion), constant-unit multiplication on two elements, and natural addition with constant-zero inversion.

A word is empty ($e$) or a letter prepended to a word (left multiplication by $a,b$ or their inverses). Given any word, ask for equal value with adjacent inverse letters forbidden.
Cancellations shorten words and preserve value. Disjoint cancellations commute and overlaps leave the same letter. Induction on length gives a unique residue. Reduced concatenation is therefore associative, with empty unit and reversed inverted words as inverses. This model separates distinct reduced words in $F_2$. Writing `A` for inverse `a`, `aA` requires the empty answer. Its root read agrees with `ab`.

### Contextual geometry

Use points, lengths and circles. Write $d$ for distance, $c(x,p)$ for the circle centered at $x$ through $p$, $D$ for apartness, $O$ for incidence and $\mathrm{Cross}$ for transverse crossing. With length zero, addition and atomic $<$, abbreviate the three strict triangle inequalities by $S(a,b,c)$. The laws are

$$
\begin{aligned}
d(x,y)&=d(y,x),\\
D(x,y)&\Rightarrow 0<d(x,y),\\
0<s&\Rightarrow r<r+s,\\
S(d(x,y),d(x,p),d(y,q))&\Rightarrow \mathrm{Cross}(c(x,p),c(y,q)),\\
\mathrm{Cross}(k,l)&\Rightarrow\exists z\,(O(z,k)\land O(z,l)),\\
O(z,c(x,p))&\Rightarrow d(x,z)=d(x,p).
\end{aligned}
$$

**Euclid I.1.** Given point names $A,B$ and $D(A,B)$, return a point variable $C$ with $d(A,C)=d(A,B)$ and $d(B,C)=d(A,B)$.
For $a=d(A,B)$ we have $0<a$, hence $a<a+a$. Symmetry supplies $S$ for the centers and radii of $c(A,B),c(B,A)$. Crossing gives one fresh $C$ on both. The radius rule gives both equations. They entail $S$ for the resulting triangle, proving noncollinearity in the plane.
In the real plane strict inequalities for separation $a$ and radii $b,c$ give $|a-b|<c<a+b$, hence $|(a^2+b^2-c^2)/(2a)|<b$. The intersection projection therefore admits two opposite nonzero heights. Either apex works.

**Dependent transfer.** Add strict betweenness and the laws

$$
0<d(x,y)\Rightarrow D(x,y),\qquad
D(x,y)\land D(y,p)\Rightarrow\exists w\,(\mathrm{Bet}(x,y,w)\land O(w,c(y,p))).
$$

Request $(C,E)$ satisfying I.1 and $\mathrm{Bet}(A,C,E)\land d(C,E)=d(C,B)$. The equations give positive distances, hence $D(A,C),D(C,B)$. Instantiate the ray law at $(A,C,B)$ and use the radius rule. In the plane its general witness is $y+(d(y,p)/d(x,y))(y-x)$. Only the terminal conditions mention the requested pair.

**Checks.** Either side can vary independently on the other circle. At an apex, taking $E=A$ violates only betweenness, and extending twice the length violates only distance.

For law independence use two points $0,1$, ordered pairs as circles, natural lengths, constant unit distance and full predicates except ordinary $<$. Vary this model separately for each law in display order.
For symmetry take first-projection distance and empty $D,{<},O,\mathrm{Cross}$. For positive separation take empty $<$. For increment use only $0<1$. For crossing take empty $\mathrm{Cross}$. For joint incidence let each circle contain only its center. For radius use discrete distance and off-diagonal $D$. For the added converse take empty $D$, and for the ray law take empty betweenness. Each variation satisfies all other laws.

### Contextual and mixed algebra

- **Unit.** Extend the ring laws alone by $\mathrm{Unit}(r)\Rightarrow\exists t\,(rt=1)$. Given ring names $a,b,c$ and $\mathrm{Unit}(a)$, request a bracketed ring expression $y$ over in-scope names, $0,1,+,-,\cdot$ satisfying $ay+b=c$. For the fresh $t$ we have $a(t(c-b))+b=(at)(c-b)+b=c$. Nonzero alone fails at $2y=1$ in $\mathbb Z$. Interpreting $\mathrm{Unit}$ as $\{2\}$ there separates the law, and empty $\mathrm{Unit}$ lifts ring countermodels.
- **Alias.** Given $a:N$, $u:V$ and $a=[u]$, request $y:W$ with $y=a+1$. At `006` the answer is `7`. Assigning $a=7$ instead separates the given.
- **Root.** Given $a:R'$ and one expression field $u$, assume $[u]=0$. Its root constraint specifies exactly the spelling $(a\cdot a)-n$ with two variable occurrences and a raw word subtree $n$. Only $a$ is in scope, so the given means $f(a)=a^2-i(n)=0$. Ask for $y:W$ with $i(y)=a^2+1$. The recurrence gives $n+1$. In $(\mathbb N,\mathbb R)$ the assignment $a=\sqrt n$ realizes the prompt and separates other answers, while $\sqrt n+1$ falsifies the given.
- **Bounds.** Add atomic $\le$ on $N$ with $r+s\le t\Rightarrow r\le t$ (separated by the relation $\{(2,2)\}$, with empty relation lifting semiring separators). Given $a:N$, $m,n:W$ and $m\le a,n\le a$, ask for $y:W$ with $y\le a\land\exists k,l:N\,(m+k=y\land n+l=y)$. The larger numeral works by the supplied bound and the two natural gaps. Setting $a$ to that value realizes the prompt in $\mathbb N$. At $(m,n,a)=(5,3,3)$ or $(3,5,3)$ a different given fails. Both matter across the family even though at each pair the larger bound entails the smaller. Taking $y$ equal to the smaller of two unequal inputs separates the gap for the larger. Taking $y>a$ separates the upper bound.

## 5. Boundary for R1

A [`Production`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/spec.py) that loops over columns, calls digit addition and branches on carry has no declaration here. There is no syntax for `For`, `While`, `If` or `Call`. Forming a function term runs nothing. A reader returning the tens digit adjusted by the units sum, an executable normalizer and an answer checker all require operations outside §2.

Adding the decimal shortcut $(10a+7)+(10b+8)=10((a+b)+1)+5$ fails independence by distribution and regrouping. Supplying carry annotations or a carry trace changes the specified notation or task and fails provenance.

This class covers binder-free, unquotiented syntax. A canonical answer constraint grants no normalization step. Binders, intrinsically normalized or identity-absorbing syntax and diagrammatic representations such as ZX open graphs need a separate account of occurrence and access alongside [F1](../briefs/F1-automatic-visual-representation-generation.md).
