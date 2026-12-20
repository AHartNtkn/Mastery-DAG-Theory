# M1. Representational rewrite theories and residual effort

**Research response · revision [`1ac8236`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/1ac8236).**
[Charter](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1ac8236/docs/research/charter.md) ·
[Completion standard](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1ac8236/docs/research/completion.md) ·
[M1 question](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1ac8236/docs/research/open/M1-specification-and-effort-model.md) ·
[M2 handoff](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1ac8236/docs/research/open/M2-skills-prerequisites-and-dag.md) ·
[M3 handoff](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1ac8236/docs/research/open/M3-optimality-and-construction.md)

**Result.** For finite presentations with bounded deterministic procedures and finite evaluation profiles, one can enumerate candidate methods, verify their represented answers and compute exact residual effort from fixed traces. A worst-case effort bound amounts to finitely many simultaneous inequalities. Mastery can only help, but savings can exhibit both increasing and diminishing returns. This settles the mathematical interface of M1. It leaves individual skill qualification and faithful compression to M2 and optimization to M3.

## 1. Input and scope

Write $\mathcal S=(\mathcal T,\mathcal R,\mathcal Q)$. All descriptions are finite and effective. Value domains and syntactic languages may be infinite.

* **Theory $\mathcal T$.** A finite many-sorted signature with specified value sets, interpreted operations and relations of finite arity, and sound typed laws. A law is an equation or directed rewrite under explicit side conditions, including equations for truth values. Partial operations have definedness conditions. On the data used below, evaluation, equality and side conditions are decidable. We require an interpretation, so a checker need never decide consequence in an arbitrary axiom system.
* **Presentation $\mathcal R$.** Each format $r$ for a sort with value set $D$ has a decidable grammar $L_r$, total decoding $d_r:L_r\to D$ and a decidable normal-form predicate $N_r$. Elements carry the format tag. Products use componentwise decoding. The presentation gives the accessible constructors, projections, tests, elementary tables and edits, and finite oriented implementations of laws over this syntax (§2). Each has a typed contract and an effective interpretation. Decoding and the mathematical checker are unavailable as procedural shortcuts unless explicitly realized by these operations.
* **Targets $\mathcal Q$.** A finite set of requests $q=(i,o,U,K,C,X)$. Here $i,o$ are input and output formats, $U$ is a decidable input restriction on $L_i$, $K$ the required form on $L_o$ (by default $N_o$), and $C$ a decidable relation on the two decoded sorts. The nonempty finite profile $X\subseteq\{x\in L_i:U(x)\}$ is given explicitly or by terminating exhaustive enumeration under a supplied size bound. Write $X_q=X$. An answer $y$ to $x$ passes exactly when

$$
y\in L_o,\qquad K(y),\qquad C(d_i(x),d_o(y)).
$$

A candidate must also have the requested interface and implement the requested operation. Equal values alone cannot pass a format check. The rational represented by `7/4` can also be written `1 3/4`, and `0.3` and `3/10` both denote three tenths. Tags and syntax distinguish each pair even with identical decoded equality tests. A predicate may further require lowest terms *within* a format.

All coverage and numeric worst-case guarantees below concern the supplied profiles. They cover a bounded domain exactly when it is enumerated exhaustively. A sample gives no extrapolation guarantee. Sound law schemas may separately justify a procedure beyond its sample.

## 2. Generating and running candidates

### Bounded oriented laws

Use the following restricted class of presentations. An operation on formats has a **signature** consisting of its represented input, output, domain, required form and semantic relation, with a finite identifier for each declared contract. Reuse the same declaration for the same contract. Internal operations, including edits on tuples of buffers and positions, have contracts too. A target selects the corresponding signature with its input restriction. Supply a finite grammar of typed right-hand sides (productions) for these operations in $\mathcal R$. Rank operations by the longest syntactic call path starting there, counting edges across all alternatives. Require an acyclic call graph.

1. A right-hand side is a finite ordered expression with bindings, literal constants from the presentation, elementary facts or edits, tests, conditionals, bounded iterations over syntax and calls of strictly lower rank. A guarded right-hand side may return **miss** on its stated complement. Recognition is executable work. An unguarded implementation must return an answer. A caller must handle a miss explicitly if reachable.
2. A production implements a stated law, including its applicability condition, in the accessible syntax. A finite table operation can be a single fact lookup. A guarded law can give a shortcut. An iteration implements a structural recurrence with a specified traversal order, state update and bound. Each loop has a computable finite cap from its entry data. Exceeding it, accessing undefined data, a wrong guard result or returning a wrong answer invalidates the presentation on that run. These errors cannot count as misses.
3. Start at each requested operation. Select one production for each operation reached syntactically, sharing that selection at all occurrences of that operation within the expansion. Enumerate all such choices. Include the roots and every distinct rooted subexpression at a **call boundary**, including atomic operations. A local edit in a body is a step, not independently selectable unless the grammar gives it a callable definition. In the probes the displayed equations are the entire grammar. No profile-derived literals, arbitrary instruction sequences or extra factorizations are generated.

For a concrete profile, run every root choice on every requested input of its signature. Check every invocation against its own contract, including internal calls and failed guards. Retain as $\mathcal H(\mathcal S)$ those rooted methods having at least one successful invocation in these runs. Abbreviate this set by $\mathcal H$. For each $m\in\mathcal H$, use $X_m$ for the set of distinct inputs of all successful invocations of $m$, including as a subroutine. Keep failed attempts in traces and applicability records. A method that only misses supplies no mastery variable. With this convention even a helper needs no invented training distribution. A specification can leave targets uncovered.

**Identity.** Compare typed, ordered expansions with call boundaries intact, local variables numbered by binding position and locations of shared definitions ignored. Preserve operation contracts, guards, constants, instruction order, traversal, storage actions and the selected callee bodies. Ignore display names, input instances, loop trip counts observed at runtime and cost weights. Contract identifiers refer to declarations in one specification, with consistent renaming allowed. Thus two addition runs instantiate one program. Two evaluation trees can agree on every input and remain distinct. Extensional equivalence on a common interface means the same success set and equal decoded outputs there. It implies neither structural identity nor equal cost. This is candidate identity for M2 to use when defining skills.

**Finiteness.** If the reachable operations have positive production counts $b_1,\ldots,b_k$, a global selection has at most $\prod_{j=1}^k b_j$ possibilities. Every partial selection extends to one. Each supplies at most $k$ rooted methods, since rank decreases and choices are shared. Hence $|\mathcal H|\le k\prod_j b_j$. Require a production for every referenced operation. Empty target sets yield no methods. Induction on rank and finite loop bounds proves termination. All profiles, checks and identity comparisons are finite.

### Execution trace

Evaluate in program order by value, recording a tree of invocation frames. A frame records the structural method, arguments, result or miss, the ordered direct events below with operands and results, and a link to the child frame at each call. Build the complete trace once, independent of mastery.

| Direct event | Meaning |
| --- | --- |
| $F$ | One recall from an elementary mathematical table |
| $P$ | One primitive syntax or state rewrite |
| $T$ | One declared Boolean test, recording its outcome and branch |
| $I$ | Entry to one iteration |
| Call | One invocation, including an attempted guarded application |

A structural **for** emits one $I$ per item. A **while** emits a $T$ for each condition evaluation including the final false one and an $I$ per successful iteration. An **if** emits one $T$. A computed test first executes any indicated calls. A lookup returning a Boolean is still a lookup. Branching on it is a separate test. Binding, wiring, projections, indexing by traversal position, literal selection and returning constructed tuples are free. All other work must appear in the production.

A production specifies which **pending items** occupy working memory, with a unit count and exact acquisition and release points. Record the stack of active frames and their local counts initially and after every event, call entry, return and change of holdings. Include the instant before release. The peak is the largest sum of simultaneously held units. This models a declared workspace with persistent input and written output accessible externally. It does not estimate machine bytes. In particular a suspended caller retains its own pending items. The probe conventions below specify all nonzero holdings.

## 3. Residual effort

Let $\theta=(f,p,r,c,w)$ be positive rationals for a fact, edit, test, transition between direct events and live unit at peak. Use **$(2,1,1,1,2)$** in both probes. These are illustrative units, without empirical calibration. A mastered set $M\subseteq\mathcal H$ confers automatic application of exactly its members. This model prices execution after selecting a method. Any search or choice to be priced must itself run as a procedure.

For a successful run of $m$ on $x$, let $v$ range over all frames, $n_v$ count its direct events of all five kinds and $F_v,P_v,T_v$ count the indicated kinds. Put

$$
a_v=fF_v+pP_v+rT_v+c\max(0,n_v-1).
$$

Thus two calls require a transition even if both children are routine. Iteration entries and calls participate in sequencing without an extra primitive charge. For a recorded instant $t$, let $\ell_v(t)$ be the local holdings of $v$, zero when inactive. Let $A_v$ be the set of candidate identities on the path from the root through $v$, **including** $v$ when eligible. Define $u_v(M)=1$ if $A_v\cap M=\varnothing$, and $0$ otherwise. The instance and method efforts are

$$
\begin{aligned}
e_\theta(m,x\mid M)
 &=\sum_v u_v(M)a_v
   +w\max_t\sum_v u_v(M)\ell_v(t),\\
E_\theta(m\mid M)&=\max_{x\in X_m}e_\theta(m,x\mid M).
\end{aligned}
$$

Masking a mastered invocation makes its entire internal execution routine, including its own guard and memory. The enclosing call event, external tests and caller's retained items belong to the caller. Even a failed attempt in a dispatcher has this same accounting. A miss is never an answer, even at zero cost.

For target $q$, a fixed method must succeed correctly on **all** of $X_q$ for full coverage. Use the same maximum restricted to $X_q$ for its target cost, or $+\infty$ if incompatible or incomplete. Keep the successful subset and individual costs for partial coverage. This distinguishes learning a reusable method across its observed uses from using it for one request. Taking a pointwise minimum over methods would supply free method selection. M1 does not assume that rule.

## 4. Guarantees for M2 and M3

**Antitonicity and exact improvement.** Fix $m$. A scenario $j=(x,t)$ consists of a profile input and one instant of its run. Write $b_{jv}=a_v+w\ell_v(t)$ for each frame of that run and $L_j(M)=\sum_v b_{jv}u_v(M)$. Then $E_\theta(m\mid M)=\max_j L_j(M)$. For $M_1\subseteq M_2$, put $D=M_2\setminus M_1$. Direct subtraction gives

$$
L_j(M_1)-L_j(M_2)
=\sum_{v:\ A_v\cap M_1=\varnothing,\ A_v\cap D\ne\varnothing} b_{jv}\ \ge 0.
$$

Consequently $E_\theta(m\mid M_2)\le E_\theta(m\mid M_1)$. The inequality is strict **iff every maximizing scenario at $M_1$ loses positive weight**. Indeed any surviving tie keeps the maximum, and all other scenarios were already strictly below it in a finite list. Fixing $x$ gives the instance version. A use hidden by previous mastery or confined to easier inputs need not change the maximum.

**Set function classification.** For sets $A,B$ of candidates, submodularity of a function $g$ means $g(A)+g(B)\ge g(A\cup B)+g(A\cap B)$, supermodularity reverses the inequality, and modularity means equality. Each $L_j$ is supermodular. Adding an identity saves precisely the weights of still exposed frames on whose paths it occurs. Enlarging the starting set can only shrink that collection. Summing these diminishing savings for additions of $A\setminus B$ starting from $A\cap B$ and from $B$ gives the supermodular inequality for cost. On a restricted set of variable identities it is modular if each exposed positive term involves at most one such identity.

The maximum is **neither in general**, even without memory. Consider a two-input Boolean branch with two successive fact calls on each arm, to distinct atomic operations $a,b$ on one and $d,h$ on the other. These can simply return four distinct constants in pairs, with the requested pair determined by the input. At default weights the parent costs $3$ on both arms. With the parent unmastered the result is

$$
g(M)=3+2\max\bigl(|\{a,b\}\setminus M|,|\{d,h\}\setminus M|\bigr).
$$

For $A=\{a,b\}, B=\{d,h\}$ the two sides are $14>10$. For $A=\{a,d\}, B=\{b,d\}$ they are $10<12$. Thus neither inequality, nor modularity, holds universally. M3 can instead test any bound $\tau$ by imposing $L_j(M)\le\tau$ for every scenario. No greedy optimality follows.

**Composition, self-mastery and readiness.** If $m\in M$, the root masks every frame and $E_\theta(m\mid M)=0$. Otherwise every run costs at least the root's $a_v$ plus $w$ times its own peak, by nonnegativity. In particular any run with at least two direct root events costs at least $c$, even with all proper callees mastered. A single forwarding call has no such guarantee. Inside another method, mastery of $m$ masks only subtrees rooted at occurrences of $m$, with no change to the parent's direct events. Mastering another implementation of the same function gives no credit unless its identity occurs on a path. Only strictly lower ranks can help an unmastered root, so dependencies justified by strict savings alone descend in rank from dependent to helper.

For an unmastered candidate, readiness at a fixed bound is upward closed among sets omitting it. In a proposed prerequisite order, testing the **full strict predecessor set** suffices for every frontier state, since every such state contains that set, which is itself an attainable ideal under the order rule. This does not imply a unique minimal preparation. See [preservation and prerequisites](../results/preservation-and-prerequisites.md). Different represented interfaces or different expansion trees remain distinguishable by construction, even when scalar costs tie.

**Accounting.** $\mathcal T$ supplies meanings and valid equations. $\mathcal R$ supplies notation, access, oriented decompositions, call boundaries, bounds and workspace conventions. $\mathcal Q$ selects obligations and observations. Together they determine the generated alternatives, applicability and traces. The masking rule, sequencing and worst-case aggregation are explicit modeling choices held fixed here. Only the five prices vary with $\theta$. Neither the [settled generator results](../results/derived-candidates-and-generators.md) nor validity alone singles out this grammar or a transfer rule. The [modeling boundaries](../results/modeling-boundaries.md) explain why those choices matter.

## 5. Arithmetic probe

### Values, formats and obligations

Use natural numbers, nonnegative rationals, Booleans and the three comparison signs with ordinary exact arithmetic, order, divisibility and Euclidean division. The laws used below are positional expansion, regrouping, distributivity, the division identity with remainder, invariance of gcd under a remainder step, and fraction scaling by a positive integer.

A numeral is a decimal word without leading zeros except `0`. Its digit of index $i$ from the right has weight $10^i$. In scratch buffers allow left zero padding and a temporary augmented digit up to 19. Write $F(a,b)$ for syntax `a/b` with numeral fields and $b>0$, denoting the quotient. Its normal form requires $\gcd(a,b)=1$. Unreduced inputs are allowed. Write $J(k,r,b)$ for `k r/b` with $k\ge1$ and $0<r<b$, denoting $k+r/b$, normal when $\gcd(r,b)=1$. Booleans and signs have one token per value. Input pairs are ordered. In the table ordinary integers abbreviate numeral syntax. Fraction and mixed syntax on the output side is mandatory.

| Request and semantic relation | Complete target profile with expected answers |
| --- | --- |
| Sum of two numerals | $347+286\to633$, $519+483\to1002$, $312+126\to438$ |
| Difference with left operand at least the right | $453-127\to326$, $403-157\to246$, $1003-157\to846$ |
| Product | $23\cdot14\to322$, $36\cdot27\to972$ |
| First numeral divides second, first positive | $(3,12)\to\mathrm{true}$, $(5,12)\to\mathrm{false}$ |
| Equal value in normal fraction form | `8/12 → 2/3`, `6/9 → 2/3`, `2/3 → 2/3`, `7/4 → 7/4` |
| Sign of first fraction minus second | `(1/3,3/4) → <`, `(2/5,1/3) → >`, `(2/4,3/6) → =` |
| Sum of fractions with distinct denominators, normal fraction output | `1/3 + 1/4 → 7/12`, `1/6 + 1/3 → 1/2` |
| Equal value in normal mixed form from reduced nonintegral fraction above one | `7/4 → 1 3/4`, `11/3 → 3 2/3` |
| Equal value in normal fraction form from normal mixed form | `1 3/4 → 7/4`, `3 2/3 → 11/3` |

### Oriented implementations and trace conventions

In the following grammar, a named operation in a body always emits a call. A marked edit emits one $P$, and a stated test one $T$. Only indicated holdings count. An output row, mutable input copy and written digits are external. Emitting digits in designated positions, padding, taking the canonical numeral view of a written buffer and returning fields are wiring. Traverse numeral digits from low to high. A pair traversal is one **for** over the ordered pairs with the second operand's index outermost. All traversals have the indicated finite lengths.

**Atomic operations.** Each of the following has one body emitting one $F$. For digits $u,v$, $A(u,v,t)$ returns the low digit and carry of $u+v+t$ for carry $t\in\{0,1\}$. $D(u,v,t)$ does so for $uv+t$ with $0\le t\le9$. $S(u,v)$ returns $u-v$ for $0\le u\le19$, $v$ a digit and $0\le u-v\le9$. On numerals up to 144, $\operatorname{Div}(a,b)$ returns quotient and remainder for $b>0$, and $\operatorname{Cmp}(a,b)$ returns the sign of $a-b$. These last two bounded tables are explicit assumptions about granularity. They suffice for the profiles. A table is one parameterized operation across its rows.

**Addition.** Scan as many columns as the wider input has digits. In each column call $A$ on the padded digits and incoming carry, initially zero. Write the digit and pass the carry. The numeral view includes any nonzero final carry without another iteration or test. Hold one unit during a column exactly when its incoming carry is nonzero.

**Subtraction.** For each column of the minuend, test whether its current digit is below the padded subtrahend digit. If so call $B$ on the working copy and column. Then call $S$ on the adjusted digits and write the difference. Both buffer operations below return the updated buffer, which replaces the caller's copy.

* $B$ transfers one unit from the block to the left of the deficient digit. Hold one unit throughout. Test whether the immediate higher digit is zero. If true call $Z$ at that higher position, otherwise decrement the higher digit in one edit. Finally augment the deficient digit by ten in one edit.
* $Z$ implements decrement of a higher block with low digit zero and positive value. While the scanned digit is zero, push its position and advance in one edit. Decrement the first positive digit in one edit. For each stacked position in reverse order, pop and set its digit to nine in one edit. Hold one unit per stacked position. Both scans are bounded by the higher block's width.

Here the condition for using $Z$ comes from the domain of ordinary digit decrement. Since the minuend is sufficient, a deficient column has a positive higher block. For $z$ trailing zeros in that block, replacing them by nines after decrementing the donor changes the block by $-10^z+(10^z-1)=-1$. The augmentation preserves total value. The two column procedures therefore maintain the usual place-value identity after every written digit.

**Multiplication.** Both productions start with a written zero sum, hold one accumulator unit throughout and call Addition even for the first summand. A shift by any number of places, including zero, costs one edit.

* **Partial products.** For each digit pair at positions $i,j$, call $D$ with carry zero, shift the resulting two-digit value by $i+j$ places and call Addition to accumulate it.
* **Standard.** For each multiplier digit at position $j$, call Row on the multiplicand and that digit, shift by $j$ and call Addition to accumulate it. Row scans the multiplicand exactly as Addition scans columns, calling $D$ with the fixed multiplier digit and incoming carry instead of $A$. Use the same carry holding and final digit convention.

Distributivity gives the first sum. Grouping its terms by $j$ and propagating tens within each group gives the second. Neither production excludes any profile pair.

**Divisibility and equivalence.** On $(d,n)$ call $\operatorname{Div}(n,d)$ and test whether the remainder is zero, returning that Boolean. For Gcd on $(a,b)$ hold one unit throughout. While $b>0$, call $\operatorname{Div}(a,b)$ and rebind the pair to $b$ and the remainder. Return the last $a$. Each iteration strictly decreases the second entry, so its initial value bounds the count. Reduce calls Gcd once, then $\operatorname{Div}$ on numerator and denominator in order with that gcd as divisor, returning the two quotients as a fraction. The remainder identity preserves common divisors, so the last nonzero divisor is exactly the factor needed for normal form.

**Comparison.** For inputs $F(a,b),F(d,e)$ use either production below. The comparison frame holds the first computed result during the second call only.

* **Common denominator.** Call Multiplication on $(a,e)$ and $(d,b)$ in order, then $\operatorname{Cmp}$ on the results. The implicit denominator $be$ is positive.
* **Half benchmark.** Call Half on each fraction in order. Half calls Addition to double its numerator and then $\operatorname{Cmp}$ against its denominator. For the returned signs $s,t$, test the one finite predicate $s\ne t\ \lor\ s=t=0$. On success return their order in one edit using $-<0<+$, otherwise miss. Opposite sides, or equality to the benchmark on either side, determine the comparison. Two strictly same-side values give no such guarantee.

**Fraction sum.** Call Multiplication for $ae$, $db$, then $be$, call Addition on the first two results, then Reduce on the sum over the third. Hold each product from return until the start of the call consuming it. The identity $(ae+db)/(be)=a/b+d/e$ justifies the result. Shared production selection gives two expansions here and two for common-denominator comparison.

**Conversion.** From $F(a,b)$ call $\operatorname{Div}(a,b)$ once and return the quotient, remainder and divisor as mixed fields. From $J(k,r,b)$ call Multiplication for $kb$, then Addition for $kb+r$, returning that numerator over $b$. The division identity and $\gcd(kb+r,b)=\gcd(r,b)$ establish both contracts.

## 6. Control probe over words

Use the free monoid on letters `a` and `b` with concatenation, empty word, repetition and reversal. Reversing a concatenation reverses factor order and reverses each factor. Formats are literal words and lists of pairs (letter, positive tally) decoded by concatenating the indicated runs. Tallies are nonempty strings of marks, printed here by their lengths. Normal lists have unequal adjacent letters. Literal words are always normal. The profiles sample words of length at most four.

| Request | Complete target profile |
| --- | --- |
| Literal reversal | `ab → ba`, `aabb → bbaa`, `abaa → aaba` |
| Equal word in normal runs | `aabb → [(a,2),(b,2)]`, `abaa → [(a,1),(b,1),(a,2)]` |
| Equal word in literal form | The two preceding pairs read backwards |

Use exactly the same grammar rules, event weights and checking procedure. Append and Prepend are single-edit operations on a literal and a letter. The output buffer is external. All scans run in written order unless otherwise stated.

* Reversal by accumulation takes one **for** over the letters, calling Prepend on the initially empty growing output at each step. Reversal by stack takes one **for** pushing each letter in one edit, then one **for** over the stack's original size, popping in one edit and calling Append on the growing output. Hold one unit per stacked letter from push to pop. Both yield the letters in reverse order by induction on the input length.
* Encoding takes one **for** over letters. Test once per letter whether the written list is empty or ends in a different letter. In one edit either start a singleton run or extend the last tally by one mark. Each step preserves the decoded prefix and normality.
* Decoding takes one **for** over runs and an inner **for** over their marks calling Append once per mark. This realizes the defining concatenation. All loop caps are the traversed lengths.

## 7. Verification contract for `scripts/verify_m1.py`

Use exact arithmetic and the default prices. First enumerate both grammars, execute **every** root expansion on every applicable request's full profile including misses, and check all reached frames. Arithmetic gives 14 root expansions and 35 root runs, including one benchmark miss. Words give four expansions and ten runs. Check output syntax and normality separately from decoded correctness. The following are consequences to reproduce from traces. All costs below are instance costs at empty mastery unless specified.

1. **Monotonicity and strict savings.** On `347 + 286` the parent has six events, three $A$ calls cost six in total, and the peak is one. Thus $5+6+2=13$, falling to $7$ on mastering $A$. The same candidate gives $13$ on `519 + 483` and $11$ on `312 + 126`. The first two tie for the worst of the target profile. Mastering $S$ alone leaves all three unchanged. For each method in both probes check the scenario subtraction identity and strictness criterion over all single additions to subsets of its actually occurring candidate identities. Identities outside those paths cannot matter.
2. **Load and guarded reuse.** For `453 − 127` and `403 − 157` the subtraction frame costs $9+3=12$ and its three $S$ calls cost six. The short $B$ costs five. On the second run $B$ contributes four locally and $Z$ has seven events, two tests and three edits, costing eleven. Peaks are one and two. Totals are **25 and 37**. Mastering $Z$ alone gives **25 and 24**, since only the guarded call becomes routine and the caller retains its transition. Mastering $B$ instead gives **18 and 18**. On `1003 − 157` the peak is three and the total is $24+4+19+6=53$. The same $Z$ handles both run lengths.
3. **Representation.** On `7/4`, Reduce returns `7/4` at cost $27$ (three Gcd iterations, two quotient calls and one held unit). Mixed conversion returns `1 3/4` at cost $2$. Require equal decodings, distinct interfaces and rejection of swapped answers. Reject `4/6` as the normal result for `8/12` despite equal value. Check both mixed round trips.
4. **Alternatives.** On `(1/3,3/4)` the benchmark returns `<` at $19$ and common denominator via partial products returns `<` at $26$. The former invokes Half, the latter Multiplication. Benchmark misses on `(2/5,1/3)` and succeeds with equality on `(2/4,3/6)`. On `23 × 14` require distinct expansions and equal products. Partial products accumulate `12,80,30,200` with cost $15+4+8+32+2=61$. Standard accumulates `92,230` with cost $7+2+14+18+4=45$. In `92 + 30` the final carry goes straight to output. In `92 + 230` it enters the hundreds column. Thus the peaks including the accumulator are one and two respectively. Only Standard invokes Row.
5. **Constituents and self.** On `23 × 14` master every proper callee, including nested ones. The respective roots still cost $15+4+2=21$ and $7+2+2=11$. Master each root itself and require zero on its entire profile. Mastering only the competing root leaves its rival unchanged. With only $B$ mastered, verify both its zero standalone effort and the positive enclosing subtraction costs in check 2.
6. **Same engine.** On `aabb` both reversal methods return `bbaa`. Prepending costs $7+4=11$. Stack reversal costs $19+8+4+8=39$ with peak four, falling to $35$ with Append mastered and zero with stack reversal mastered. On `ab` the stack peak is two. Encoding `aabb` costs $11+4+4=19$ and decoding its two runs costs $9+4=13$. Verify round trips, reject split adjacent equal runs as noncanonical, and apply the same identity, mastery and coordination checks without changing the generator or evaluator.

## 8. Consequential choices for review

* **Search boundary.** The optimum will be relative to the supplied oriented laws, callable subexpressions and shared implementation choice per operation. Independent choice per call site enlarges the search and may enable smaller graphs. Decide before M3 whether such mixtures belong in the comparison class.
* **Readiness and coverage.** Maxima protect every listed case but can hide strict improvements and introduce complementary savings. Keep individual scenarios for M3. M2 should specify whether complementary partial methods require an executable dispatcher for coverage. Its recognition cost can change feasibility.
* **Automaticity.** A guarded subroutine such as $Z$ is exposed by the syntactic recurrence. M2 still has to justify selecting it as a skill. Masking its whole frame assumes the internal state becomes routine. Charging an irreducible workspace cost there would change which composites can meet a given threshold.
