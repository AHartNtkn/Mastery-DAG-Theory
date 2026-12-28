**Tentative exploratory characterization (unapproved; Revision 2 audited by orchestrator) · Baseline a13e1d0**

# R1c. Identifiable complete subdomains and sampling-free synthesis

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

Assume [R0 admission](R0-non-cheating-theory-input.md#3-admission), including independent provenance. We test the three transfers in the [reconnaissance brief](R1c-recon.md).
For each request certify a method from its declarations. Take the union of the resulting libraries and dispatch by request. An uncovered request leaves the triple uncertified.
The conclusion is a finite set of [R1a §1](R1a-derived-skills-and-coupled-library-learning.md#1-one-kind-of-skill) graphs and a policy whose run on **every** admitted input terminates with public roots and literal goal receipts.
There is no bound on run length. The constructor receives no proof, strategy, training run or answer oracle. Even with zero fields, symbolic closure may do substantial proof search.

Throughout, compile a finite action template by wiring every operand to its producer or an explicit port. Split on the possible exact identity partitions of handles, tokens and receipts and the exact support of each term slot.
Check the nonempty graph with all parameters rigid. Record external reads and follows in the guard, match imported receipts literally, retain all results and export each binder with its full head. Use the variant matching the actual wires.
Loops belong to the policy. Every observation, construction and inference in them is a [§2 action](R0-non-cheating-theory-input.md#2-the-generated-one-step-interface). Static pattern checks and bookkeeping give no semantic verdict.

## 1. Completion and lifting to public spellings

**Lifting theorem.** Take one input, one output of the same public value type, structural formats and the sole goal of equal value, without names, givens or requirements.
At each positive integer index $B$ the following finite test finds a convergent public rewrite system if one passes its order, coverage and proof checks. Success covers inputs of **unbounded** size.

**Find covers.** Enumerate typed public patterns of at most $B$ nodes up to variable renaming.
Try subsets of pairs $l\to r$ of the same type with a constructor at the root of $l$ and the same variables exactly once per side.
Require decreasing constructor count, also allowing ties whose first differing prefix symbols are constructors decreasing in a common precedence.
Equal variable multiplicities give strict size-then-prefix descent under substitution and embedding, including on open terms.
Require joins of all critical pairs and inclusion of **all** ground irreducibles of the field type in the answer format.
These tests terminate. Enumerate the finite subsets and precedences, unify renamed left sides at nonvariable positions with sorts and occurs check, and exhaust the finitely branching descending reductions of each pair.
For inclusion compute reachable bottom-up states recording the top layers to the largest tested depth, any redex below or here, and format violations for both settings of the root flag here, always false at descendants.
Use root true at final acceptance. Linearity makes redex detection local. Reject any reachable irreducible final state violating the format.
Disjoint steps commute, a step under a variable commutes via its unique residual, and every other peak instantiates a checked overlap.
Induction on descent therefore gives confluence by joining the first steps and then their descendants.

**Discharge the identities.** Expand each surviving pair's meanings, treating each value variable as a distinct rigid constant, each context variable as a distinct rigid unary symbol, and the common argument of a context result as a fresh constant.
Start at these two expansions. At every reached subterm match either side of an unconditional equation of $T$, enumerating missing substitutions within the size bound.
Collect each resulting ground equation. Visit both sides, the result of replacement at the matched occurrence and all their subterms, staying within $B$ nodes per term including initial expansions.
This finite demand closure stops by deduplication. Complete the collected ground equations and require the expansions to join.

Here is a direct [recording completion](https://profs.scienze.univr.it/winkler/papers/SWZ15.pdf) argument.
Close the collected equations under equivalence and congruence on the finite universe of terms of size at most $B$ over the extended signature, logging each merge by its instance or earlier child explanations.
Use the least member $m(t)$ of each class by size then lexicographic prefix code with a fixed symbol order.
For each universe term $f(\vec t)$ emit, unless identical,
$$
f(m(t_1),\ldots,m(t_n))\longrightarrow m(f(\vec t)).
$$
The left side fits by size, belongs to the same class by congruence and strictly decreases to the right side.
The order is preserved under ground contexts. Every subterm of a representative is representative, since replacing it by a smaller equivalent stays in the universe and improves the whole term.
Thus proper overlaps are impossible and identical left sides have identical results. Bottom-up reduction takes each universe term to its representative.
Each collected equation joins, and each rule expands via its log to a conversion by those instances. No assertion of convergence for all of $T$ is needed.
At fixed $B$ return the passing systems in size then syntactic order, or report no certificate at that index. Increasing $B$ semidecides the union.
Every finite cover with this order and finite equational conversions on the rigid expansions eventually fits, since demand closure visits each successive replacement. The test can be expensive even for short proofs.

**Compile and apply.** Scan in preorder by reads and follows, taking the first match in a fixed rule order and restarting after each replacement.
The rule guard probes the indicated skeleton and binds the frontier handles. The effect forms $r$ from them, or returns the indicated handle for a variable.
Rebuild ancestors by formation using their other children. Each insertion gives new occurrences, even for a previously read subtree.
Prove equality between the old and new field roots in [R0 §2](R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) as follows.

* Decode each needed occurrence independently to its literal closed theory term. At a context take an explicit closed argument.
  Read the node, follow its children and cite its defining equation. Process child placeholders in postorder in the defining right side.
  Each argument is then closed. Recursively decode that child there and substitute its equality at the fixed placeholder position.
  This terminates by spelling height. A copy expands identically by induction, with its own probes and receipts.
* In the logged conversion replace rigid constants by actual closed expansions, including the argument supplied at the redex, and unary symbols by actual expanded one-hole contexts.
  Every law instance remains an instance. Lift equalities through contexts, including the surrounding spelling expansion, by congruence one operation at a time with closed siblings.
  Linearity supplies one path. Symmetry and transitivity with the decodings give the literal root equation.
* Generate skills for each skeleton, formation, decoding step, law instance schema and elementary equality step used above.
  Split at recursive calls and before probing any opaque copy. Decoding steps mention at most the parent and its immediate children, root joins at most three roots, and theory calculations on closed terms have empty support.
  Hence finitely many support and identity variants suffice. All positions are fixed outside slots.
  Also compile the local proof as one guarded skill. Unfold just the matched skeleton, instantiate the log with frontier meanings (unary congruence for opaque contexts) and a closed hole argument if needed.
  Export the equality to the right expansion on the **old** frontier and form the replacement. This uses bounded support. Connecting to copied occurrences still requires the decoding policy.

Descent ends the scan at a legal spelling. Chain the root equations, using reflexivity for zero steps. No format or consequence oracle is queried.
Confluence gives one residue per spelling. Separating different residues in $T$ would require a further argument.

**Free words.** For $y=x^{-1},z=y^{-1}$ the two right inverses give $xy=yz=e$, hence
$$
yx=(yx)e=(yx)(yz)=((yx)y)z=(y(xy))z=(ye)z=yz=e,\qquad ex=(xy)x=x(yx)=xe=x.
$$
For $(u,v)$ in $(a,a^{-1}),(a^{-1},a),(b,b^{-1}),(b^{-1},b)$, probe the first letter, follow, probe the second and follow to $t$.
The four skills cite both definitions and prove $[p]=u(v[t])=(uv)[t]=e[t]=[t]$, using the left-unit proof at $[t]$, then export $t$.
These rules shorten, overlaps leave the same letter and the forbidden pairs are exactly their redexes. Reduced concatenation gives a separating group model by confluence, with reversed inverted words as inverses.

**Decimal padding.** Take the derived unary request $V\to W$ with equality. Probe $\mathrm{first}_0$, follow to $\mathrm{digit}_j$, probe it and follow to $t$.
The effect derives $[p]=[t](10\cdot0+j)=[t](j)$ by absorption and additive unit with commutativity, and forms $\mathrm{first}_j(t)$.
Decode the old tail and new child independently at $j$ to finish. Only a padded root reduces, strictly shortening until canonical, including single zero.
Both displayed systems occur already at $B=64$. Even counting an initial zero, $\bar{10}$ and $\bar9$ have at most 21 and 19 nodes, and the group chains use fewer than 32 nodes per term after the indicated substitutions.

**Transfer limit.** A finite convergent monoid presentation on the public alphabet transfers by $u(t)\to v(t)$ when each relation is derivable in $T$, the order passes and irreducibles are legal. Associativity lifts a product equality across the suffix, using the unit for the empty word.
For example, $ba\to ab$ terminates and sorts binary words by adjacent swaps, yet its residue $ab$ fails an output ban on $ab$ even when the two letters commute. Convergence alone misses the target.
[Surface groups](https://shermiller.github.io/Susan_Hermiller/webppr/coxeter.pdf) and [finite-type and tree Artin groups](https://shermiller.github.io/Susan_Hermiller/webppr/artin.pdf) have finite complete presentations, which alone guarantee none of those alignments with a given $R,Q$.
Any finite set of ground equations admits the same completion argument once its terms fit. For variable rules, ground completeness alone supplies neither these overlap certificates nor a public lift.
Even orienting $xy=yx$ unconditionally on binary trees cycles by swapping the substitution.

## 2. Place value and the direction of carry

Consider the canonical sum of two arbitrary nonempty base-$b$ words ($b\ge2$) over the R0 commutative semiring. The two orientations use separate declarations.
MSD first puts the most significant digit at the root, with $[\mathrm{first}_j(t)]=[t](j)$, $[\mathrm{digit}_j(t)](x)=[t](bx+j)$ and $[\epsilon](x)=x$.
LSD first exposes the least significant digit there, with constants $j$ and $[D_j(t)]=b[t]+j$. [Bergstra and Ponse, Table 11 and Theorem 4.4](https://lmcs.episciences.org/7192/pdf#page=14) prove ground completeness with decimal append in this orientation.

### (a) Two MSD-first obstructions

**Streaming.** No fixed lookahead suffices for irrevocable MSD output, even on equal-width columns.
In decimal pair $19^k8$ (a $1$, then $k$ nines, then $8$) with padded $0$ or $2$. The inputs agree up to the last column but the sums begin with $1$ and $2$ respectively.
Taking $k$ arbitrarily large proves the bound impossible. Even a deterministic one-way subsequential transducer must delay all output to that last transition and its final emission, whose combined length is bounded.
The same argument uses the digits $1,(b-1)^k,b-2$ and addends $0,2$ in radix $b>2$. In binary compare a string of ones plus $0$ or $1$. Their common output prefix has length only one.

**Opaque suffixes.** A bounded pair replacement retaining independently opaque suffixes $u,v$ cannot redistribute prefix values $P,Q$ to $P',Q'$ by a uniform equality alone.
Indeed soundness in $\mathbb N$ for all substitutions forces

$$
b^{|u|}(P-P')+b^{|v|}(Q-Q')=0.
$$

Varying one length by one forces both differences zero. Any bounded further reads can be included in the prefixes.
This excludes such a rigid move without imports relating the suffixes. Aligned lengths matter even when every changed digit is visible.

### (b) Constructive existence of finite addition libraries

**Radix theorem.** For each radix, finite R1a skills with R0 §2 replay suffice for one pass of LSD-first carry decisions or repeated local sweeps over two aligned MSD-first rows.
Generate finite tables by expanding each one- or two-column block by its meanings and grouping digit sums by quotient and remainder modulo $b$.
For every claimed polynomial identity distribute to sums of products, sort factors and summands by adjacent swaps with rebracketing, simplify units and zeros, and join identical lists.
Expansion recurses on finite terms, with finite Cartesian products at multiplication. Log every swap, distribution and simplification by the indicated semiring law and edge congruences.
This proves the tables on rigid variables. Quotients, comparisons and carries only select entries. None is an R0 inference.

**LSD first.** Start with carry $c=0$. If both operands are exhausted return the constant $c$. Otherwise peel one digit from each available operand, using zero for a missing digit or exhausted higher part.
For digits $i,j$ and $c\in\{0,1\}$ compute $i+j+c=bq+r$ with $0\le r<b$. Since the left side is at most $2b-1$, $q\in\{0,1\}$. Use

$$
(bX+i)+(bY+j)+c=b(X+Y+q)+r.
$$

Recurse on the higher parts $X,Y$ with carry $q$.
Wrap the recursive result $t$ by $D_r$, except that a read identifying singleton zero gives constant $r$ by $b\cdot0+r=r$.
The sum of remaining lengths decreases. Induction using the table, the recursive equality and the read constructor definitions proves value and canonical spelling.
Thus digit decisions before high-zero trimming need one carry bit. Public formation still needs children first.

**Two ordinary rows suffice.** Read both lengths by traversal. Pad on the left to width $n+1$ for $n$ the larger length, using the inverse leading-zero equality of §1.
Keep exactly two raw words. Write $(a,d)$ for a column with upper digit $a$ and lower digit $d>0$, and put $s=a+d$. Generate the moves

$$
\begin{aligned}
(a,d)&\to(s,0) &&(s<b),\\
(p,0)(a,d)&\to(p,1)(s-b,0) &&(s\ge b).
\end{aligned}
$$

The second window preserves $bp+s=b(p+1)+(s-b)$. Both preserve the sum of the rows since the suffix lengths agree.
Every move strictly decreases the lexicographic pair (sum of all digit labels, number of nonzero lower digits). The second move decreases the first component by $b-1$.
If the lower row is nonzero, consider its leftmost positive digit. Either the first move applies or the preceding lower digit is zero and the second applies.
Overflow in the first column is impossible since the invariant sum is below $2b^n\le b^{n+1}$.
Thus every maximal reduction ends with the same fixed-width upper sum and a zero lower row, by uniqueness of radix expansion.

Scan left to right selecting disjoint enabled windows greedily, apply them and repeat until a sweep selects none. Disjoint edits commute, so the rank proves termination.
This uses no reversal, arithmetic sweep from the LSD end or auxiliary digit representation. Information still propagates left across arbitrarily many sweeps. On a row of nines plus one, the lower one moves left exactly one column per sweep.
Window locality concerns arithmetic decisions. Immutable §2 formation builds children first, and a move need not have bounded replay cost.

**Replay for both policies.** Use §1 decoding on actual operands and freshly formed results, following and reading copied occurrences anew.
Guard LSD calls by the two root observations or the policy's exhausted case. Split before inspecting the returned spelling. A constant digit $j$ gives $b\cdot0+j$ by symmetry.
For MSD select windows by explicit label reads and follows. Form the changed words from the observed labels. For each move compare the old and new decoded prefix sums, starting with identical prefixes.
Use the block table at the window, then extend the equality $X+Y=X'+Y'$ through every unchanged trailing column $(i,j)$ via
$(bX+i)+(bY+j)=b(X+Y)+(i+j)$ on each side and congruence. Treat the first digit as appended to zero by the unit and absorption laws.
All prefix terms are closed. Each polynomial table and transport skill has empty term support, literal equality imports where needed and fixed substitution positions. Use the variant for the actual receipt partition.
Chain the decoded equalities to the original handles. Finally read and prove the all-zero row zero column by column, use additive identity and strip leading zeros on the upper row.
This proves synchronization by finite traversals per instance, with no length primitive or test of answerhood.

### (c) Recognizer boundary

This is a dedicated schema recognizer for base-$b$ positional semiring addition. Match the laws, constructor equations and sum request above up to sorted renaming and equation reversal.
Read $b$ from the multiplier numeral. Check the full digit range $0,\ldots,b-1$, unrestricted nonempty inputs and canonical output excluding leading zeros except singleton zero (for LSD first, forbid a zero constant immediately under any $D_j$).
The compiler hardcodes both carry policies and instantiates the matching one. The general searches in §§1 and 3 range over unary rewrites and finite-family proofs respectively. In particular, §1 cannot synthesize these binary carry systems from bare $(T,R,Q)$.
Outside matched schemas, R1b searches for successful derivations within its scope. Even a matched policy leaves R1a to select reusable skills by factoring checked runs under $J$.

## 3. Finite chase and contextual answers

**Finite prompts, potentially infinite closure.** Allow all R0 laws, no requirements, finite structural input languages over prompt names and unrestricted variable leaves as answers. Goals may be existential conjunctions.
Finiteness and enumeration follow by checking for a productive reachable cycle in a trimmed tree automaton for the formats. Zero fields give one empty tuple.
Require a term of each sort writable from constants and prompt names, checked by closing the available sorts under functions. This supplies nonempty carriers without inventing names.

### A finite positive test and its exact limit

**Chase first.** Fix an integer $h\ge1$ bounding both function depth (names and constants have depth zero) and witness rounds.
For each enumerated input, seed the prompt names and expanded givens, requiring the latter to fit. Log producers and operands of receipts and fresh names in fixed declaration and term orders. For $i=0,\ldots,h$ do the following.

1. Form the pool of all sorted terms of depth at most $h$ on names now available. Saturate under equality and laws without witnesses, keeping one receipt per literal atom. Throughout, use only whole instances fitting the pool, counting fresh names as leaves.
2. If $i<h$, fire every enabled existential law once per previously unused literal tuple of universal arguments in the pool.
   Make the resulting names and heads available in the next round.

Accept if for **every** input, some tuple of available names and some pool terms for goal quantifiers yield literal receipts for all expanded goal atoms within the pool.
Choose one such match per input in fixed order. Only after all succeed, compile as follows.

**Compile the backward slices.** For each match, emit the selected names as variable leaves. Read them and cite their definitions where needed to transport the goal receipts back to actual answer pointers.
For input transport use substitution and §1 decoding at actual hole arguments, citing $[p]=a$ on reading a variable token $a$.
Trace back from answer roots, literal goal receipts and goal witness terms through every operand, including names inside terms, to prompt sources. Keep each used firing once with its full tuple and simultaneous head, even when only a name is needed.
Dispatch by a finite tree of R0 reads and follows distinguishing the enumerated inputs, including variable tokens. Share these probes with the slices, passing their exact receipts and handles to the selected branch.
Compile only the used probes and nonempty residual DAGs as R1a §1 skills. Check rigid replay with exact wire identities and literal imports. Freshen binders on each invocation. An empty branch needs no call.
Each retained step still has all its sources, so topological replay gives the same answer and proofs up to fresh renaming. The policy covers the entire family without sampling or rerunning the chase.

**Proof.** At each round there are finitely many names, hence finitely many terms, possible atoms and triggers. Saturation adds only new atoms. Induction gives termination.
Every receipt has an R0 proof for all joint witness choices. Conversely any derivation on expanded terms within those depth and round bounds is reproduced up to mapping names.
Induct through each saturation and then each batch of firings. If a trigger repeats, map its whole new tuple to the earlier one. Positive atoms survive this identification, and answers need no token distinctness.
A miss at fixed $h$ says nothing about unrestricted failure.

**Completeness under the R0 promise.** Start at $h=1$ and increase until acceptance. To prove termination, consider a fair unbounded closure on terms over constants and available names.
Schedule every finite instance eventually once enabled, firing each existential trigger once. Quotient all resulting terms by proved equality and interpret predicates by membership.
Substitution makes this well defined. Every valuation has representatives, and finitely many true premises occur together at some finite stage, so this is a model of $T$ and the givens.
Realize any successful R0 run there, extending its assignment at each binder by the closure's own witnesses for representative arguments. Every emitted variable then denotes the class of an available name.
The entailed goal holds in that realization. Its existential values have term representatives, and all required atoms have finite proofs by closure and substitution.
Include the sources of the chosen names, even for unconstrained outputs. Some $h$ bounds all term depths and even the total number of binder events in these finite histories. Take a maximum over the finite inputs.
Thus increasing $h$ terminates on the promised class even if full closure is infinite. Outside that promise this gives only a positive semidecision.

### What transfers from relational chase

For a separate sufficient test of finite **relational** saturation, introduce sort predicates $U_s$, graphs $F_f$ and an ordinary equivalence predicate per sort with replacement in all predicates. No unique-name assumption enters the quotient.
Seed constants, prompt names and expanded givens, representing each ground subterm by a typed element and each application by a graph row. Include the terms inhabiting each sort.
For every positive-arity function impose totality $\bigwedge_i U_{s_i}(x_i)\Rightarrow\exists y\,(F_f(\vec x,y)\land U_s(y))$ and functionality up to equivalence.
Guard universal variables by sort. Flatten nested terms into graph rows on their respective sides, existentially binding new head results. Type all fresh elements.
Mark prompt names and original existential witnesses with a unary predicate carried through equivalence. Graph results alone confer no right to emit a name.

Apply [weak acyclicity](https://www.cis.upenn.edu/~val/CIS650/DataX-tcs.pdf#page=18) to these relational rules for standard chase termination. For each copied variable draw edges from its body positions to its head positions and special edges from those body positions to all existential positions. Forbid cycles through special edges.
[Stratification](https://arxiv.org/pdf/0906.4228) needs a suitable component schedule (Example 4 and Theorems 1–2).
[Instance MFA](https://arxiv.org/pdf/1406.4110) excludes repeated Skolem symbols along nesting branches for the corresponding Skolem chase (Propositions 5–6).
A saturated quotient is a $T$-model by totality, functionality and the flattened laws. Every R0 run can again be realized there choosing marked witnesses.
Conversely, attach a writable term to each graph result and replay original witness events with fresh names. A graph row certifies equality to the function applied to the input terms.
Functionality follows by equality, replacement by explicit substitution, and each original firing by transporting its premises, applying the law once and transporting its head.
Thus marked matches give finite proofs with actual name sources. The bounded construction above can recover them. Finite relational saturation need not enumerate every syntactically different term. No graph predicate or Skolem operation enters R0.

### Geometry and obstruction

Ignoring functions misses a special edge from length back to length in totality for $+$. Indeed $D(A,B)$ gives $0<a$ for $a=d(A,B)$.
With $r_0=0$ and $r_{n+1}=r_n+a$, increment gives every $r_n<r_{n+1}$. The plane with $a=1$ separates all these terms even modulo provable equality.
Yet $h=2$ covers both prompts. Increment at $r=a$ gives $a<a+a$. With $b=d(B,A)$ symmetry gives $a=b$. Substituting at individual positions gives the three strict triangle premises for separation $a$ and radii $a,b$.
Crossing then supplies one $C$ with both incidences in round one. Radius and symmetry give $d(A,C)=d(B,C)=a$, proving I.1.
For transfer, transport positivity to $d(A,C),d(C,B)$ and use the converse law twice. The ray trigger $(A,C,B)$ supplies one $E$ with $\mathrm{Bet}(A,C,E)$ and $O(E,c(C,B))$ in round two.
Radius gives $d(C,E)=d(C,B)$. All terms have depth at most two. Both answers emit the very tokens used in these proofs.

Even finiteness of the **triggered relational facts** from a seed is undecidable for general functional Horn laws.
Encode a deterministic Turing machine by $P_{q,a}(L,R,t)$ with nearest-first stacks on either side of the head and a timestamp.
A right move writing $b$ uses $P_{q,a}(L,c(R),t)\Rightarrow P_{q',c}(b(L),R,s(t))$ for each symbol $c$, with an empty-stack case reading blank and retaining an empty right stack.
Mirror for left moves and give halted states no successor. From one initial configuration free terms give exactly the computation and timestamps distinguish steps.
Hence finite fact closure would decide halting. This limit concerns unrestricted saturation, independently of positive coverage on promised prompts.

## 4. Coverage and the coupled objective

[R3](../briefs/R3-backend-audit-and-reintegration.md) can use a certified policy directly. Its guard dependencies specify what each invocation consumes. They do not determine which skills deserve separate preparation under R1a's coupled objective $J$.
For example, present one unit-weight replay of a single cancellation. A definition used just once loses to inlining by [R1a §3](R1a-derived-skills-and-coupled-library-learning.md#3-one-minimum-over-libraries-factorizations-and-solution-covers), however essential cancellation is to that policy.
Repeat a size-$m$ site in $q$ unit-weight runs with a single flat definition and invocation cost $r$. Relative to raw replay the saving is $q(cm-r)-h-\lambda m$, positive for sufficiently large $q$ if $cm>r$. Other definitions can change $r$.

For refactoring, instantiate unit redexes or overlap peaks in legal prompts and run the policy to completion. Only checked target slices qualify as an R1a corpus. A schematic critical pair alone need not even be a field.
Specify multiplicities or weights, effort prices and the allowed covers. Exact minimization over the finite aligned benchmark gives its own prerequisite edges. R1a's greedy search supplies an upper bound.
Neither result prices an unspecified distribution over all inputs. Retain the coverage proof for general use or prove it again for a changed policy. [R1b](R1b-cold-start-discovery.md) can still search outside the certified cases, with its own limits.
