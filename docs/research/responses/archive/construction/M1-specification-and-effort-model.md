# M1. Represented moves, preparation and task effort

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.
>
> The model of a skill in this note is a source for the one now being restored. [What is being replaced, and why](../../../results/ink-cognitive-control.md#this-model-is-being-replaced).

**Draft mathematical specification** · baseline [`b9882ed`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/b9882ed) · empirical input [E1-mastery-systems-and-cognitive-grounding.md](../../E1-mastery-systems-and-cognitive-grounding.md).

**Changes from [`37d6f87`](https://github.com/AHartNtkn/Mastery-DAG-Theory/tree/37d6f87) in response to E1 §§3–4**

- Guarded moves and bounded plans share one language so strategy choice can depend on intermediate results.
- Prompted execution and open choice have separate costs so a shortcut can help on average without gating coverage.
- Internal work, retained items and paper actions have distinct accounts so automaticity preserves the work of using a result.

## 1. Input and guarantee

The interface is $(\mathcal S,\mathcal H(\mathcal S),E_\theta)$ with $\mathcal S=(\mathcal T,\mathcal R,\mathcal Q)$ and two effort queries, prompted learning and open solving. Descriptions are finite and effective. Underlying domains may be infinite.

- **Theory $\mathcal T$.** A many-sorted signature, interpreted values, operations and relations, and sound typed equations and inference rules with side conditions. Require decidable evaluation, definedness, equality and side conditions on the data reached.
- **Presentation $\mathcal R$.** Each tagged format $r$ has a decidable syntax $L_r$, total effective decoding $d_r$ and decidable canonical predicate $N_r$. Supply typed constructors, tests, fact tables, edits, storage conventions and a bounded grammar of oriented realizations of the laws (§2). The semantic checker is unavailable to moves except through expressly supplied primitives.
- **Targets $\mathcal Q$.** Finitely many tasks $q$ specify an initial represented goal and input format $i$, output format $o$, canonical predicate $K$ refining $N_o$, decidable decoded relation $C$, tool, outer attempt bound $L\ge1$ and nonempty finite input profile $X_q$ with positive rational masses $\mu_q$ summing to one. Give the profile explicitly or by bounded enumeration.

A terminal answer $y$ for $x$ passes iff $y\in L_o$, $K(y)$ and $C(d_i(x),d_o(y))$. Intermediate forms need only satisfy their own contracts. The guarantee covers exactly the profile. A bounded domain is covered when enumerated exhaustively.

## 2. Moves and derivations

A state consists of the read-only prompt, current typed goal and represented work (including control positions), live internal items, optional addressed paper cells and a write-only answer stream. Every retained intermediate has a declared location and lifetime. Control indices and references to the prompt cannot store uncharged intermediate data. **Mental** forbids paper access. **Paper** permits it according to the selected plan.

An interface specifies the input and output syntax, domain and checkable effect of an operation or goal step. Assign interfaces natural-number ranks.

A heuristic is a typed schema with a cue class, an executable guard and a finite description of a relation on states. A success performs a sound goal transformation or discharges the goal. A miss certifies guard failure and leaves the problem unchanged. Both produce traces. Check each application against its declared guard, mathematical effect and storage discipline. A wrong result, undefined access or exceeded plan bound is a specification error.

Generate candidates by enumerating well-typed trees of the supplied finite ranked alphabet up to a supplied node bound, using only the grammar's productions and constants. Leaves can implement a fact or local rewrite. Bodies may branch, choose among finitely many matching positions, traverse bounded data and request a move of a specified lower-rank interface. Give each loop a finite cap computable at entry and each request a finite attempt cap. Primitives terminate. Every choice has an effective finite list. The probes use exactly the displayed schemas as productions.

At **each** request choose afresh among schemas of the required interface, even for repeated requests with identical arguments. Choices can use the current represented state, tool and history. Legality of a body and its event record given the same state and choices are independent of mastery and prices. A deterministic algorithm is the special case of a unique plan with unique successive actions. The cue class indexes potential competitors before the finer guard is evaluated. It need not imply success.

**Identity.** Compare ordered typed trees after numbering bound variables by binding position. Preserve contracts, cue, guard, literals, traversal, storage policy and requested interfaces. Use canonical declarations for shared interfaces and primitives. Ignore display names, realized arguments, run lengths, prices and choices made at execution. Thus a table with many rows is one candidate. Extensionally equal plans may be distinct.

A solution $\pi$ starts at the given prompt with empty workspace and uses at most $L$ outer attempts, ending at the first accepted answer. At each outer choice use a member of the mastered repertoire $M\subseteq\mathcal H(\mathcal S)$. Inside a plan, an explicit lower request supplies instructions for deliberate execution of any body of that interface, even before mastery. Thus $M$ controls autonomous moves, while a learner can still work through an unfamiliar constituent at full cost.

Record misses, retries and nested applications in order. A miss consumes an attempt and permits a fresh choice at the same interface within the cap. No continuation requires a prior miss. Exhaustion without success supplies no solution. The union of successful routes across a profile may use any number of different moves without a separate dispatcher.

Enumerate first with all choices enabled. Let $\mathcal H(\mathcal S)$ consist of distinct schemas with a success in this exploration, including helpers and successes on incomplete routes. Restrict subsequent attempts to this set. Every success still has a witness since unsuccessful trials can be skipped.

For each $h$ collect its successful entry contexts $X_h$ from the restricted exploration, including tool and represented arguments. Use isolated replay with the same request bounds, counting just the work and storage of the invocation and its descendants. A context includes all data needed to replay it. Exclude pre-existing caller holdings from this local measurement. Include new shared items until consumed or handed back.

**Finiteness.** With $a$ alphabet symbols and bound $b$, prefix notation gives at most $\sum_{j=1}^b a^j$ trees since arities determine parsing. Induction on request rank and bounded loop nesting gives a finite computation tree for each attempt. Induction on $L$ gives finite exploration even for reversible rewrites. Thus coverage, contexts, trace minima and all repertoire comparisons are decidable. No polynomial search bound is assumed.

## 3. Exact effort on a trace

E1 §3 motivates the distinctions below through element interactivity and chunking (Sweller, Anderson), offloading (Cary and Carlson), strategy choice and switching (Siegler, Lemaire) and cue interference (Anderson and Reder). The units, boundaries and linear prices are explicit modeling assumptions. The cited studies do not calibrate them.

Each attempt creates a frame $v$ labeled $h_v$. Count **direct** events only. A primitive has exactly one of the following codes.

| Code | One event |
| --- | --- |
| $F$ | Recall a fact, including a table lookup |
| $P$ | Perform a primitive mental edit |
| $T$ | Evaluate a declared internal condition, including the final false test of a while loop |
| $I$ | Coordinate one iteration entered, including each iteration of a structural for loop |
| $W,R$ | Write one item to a cell, or locate and read one item from a cell |

A write moves the item out of internal storage. A read brings it back. Updating from the old value requires a read, the specified computation and a write. Record holdings before and after each change, including transfers, frame suspension and return. A consumed item can be released before producing its successor. Count every simultaneously active interacting unit once.

Let $B(t)$ count live **shared** internal items passed between steps, including suspended work, and $b_v(t)$ private interacting items of frame $v$ (zero outside it). The presentation fixes this partition and all acquisition and release points before evaluation. With $u_v=1_{h_v\notin M}$, put

$$
D(M)=\max_t\left(B(t)+\sum_v u_v b_v(t)\right),\qquad
a_v=fF_v+pP_v+rT_v+iI_v .
$$

An automatic schema collapses its own private load and local execution to zero marginal units. Separately selected children have their own mastery status. Neither a child nor a parent can mask the other's work. This avoids granting automatic execution of every alternative by mastering a plan with open requests.

For every frame and the outer sequence take the ordered list of its immediate attempts, including misses. Sum adjacent pairs within lists to obtain $J$, and pairs changing schema to obtain $S$. A return to the caller starts no new attempt. Let $N$ count all attempts, $W,R$ total paper actions, and $C_v$ the class of candidates sharing $h_v$'s cue. Define

$$
\begin{aligned}
A(\pi,M)&=\sum_v u_v a_v+wD(M)+d_W W+d_R R+kN+cJ+sS,\\
G(\pi,M)&=\lambda\sum_v |(C_v\cap M)\setminus\{h_v\}|,\qquad
e(\pi,M)=A(\pi,M)+G(\pi,M).
\end{aligned}
$$

Here $k$ pays for matching and initiating each attempt, even an automatic one. Any additional computations needed to establish the guard appear in the body. A competitor sharing the cue incurs a fan charge even when its guard would fail. Switches are within one problem, resetting between inputs. Two adjacent attempts in one list contribute at least $2k+c$, even with every body automatic.

Use rational prices $\theta=(f,p,r,i,w,d_W,d_R,k,c,s,\lambda)$, positive except that $s,\lambda$ may be zero. Both probes use the following illustrative prices.

$$
\theta=(2,1,1,1,3,\tfrac12,\tfrac12,1,1,1,\tfrac12).
$$

## 4. What M2 and M3 can infer

**Prompted learnability.** For $h\notin M$, prescribe the focal move and cue the successive choices in its worked realization. This suppresses competitive retrieval throughout, retaining matching, tests and switching. Let $\Pi_h(z)$ be all successful isolated replays on $z$, independent of $M$. Define

$$
E_\theta^{\mathrm{learn}}(h\mid M)=\max_{z\in X_h}\min_{\pi\in\Pi_h(z)} A(\pi,M).
$$

This measures the effort to execute the proposed step with guidance. It makes no claim about time to acquire automaticity. The same formula can measure residual prompted work after mastery. In particular the readiness test at budget $\tau$ is a finite conjunction over contexts, each allowing any one replay with $A\le\tau$.

**Open solving.** Let $\Pi_M(x)$ be the allowed solutions for task $q$ and take $\min\varnothing=+\infty$. Return both coordinates

$$
d_x(M)=\min_{\pi\in\Pi_M(x)}e(\pi,M),\qquad
E_\theta^{\mathrm{solve}}(q\mid M)=
\left(\max_{x\in X_q}d_x(M),\ \sum_{x\in X_q}\mu_q(x)d_x(M)\right).
$$

Keep $A,G$ separately on minimizing traces, retaining ties. A finite minimum measures best performance with priced choices. It need not predict unaided search. A failed trial costs its full trace when taken. No search for the optimum is billed to the learner.

**Order.** For $M\subseteq M'$ put $U=M'\setminus M$. On a fixed trace,

$$
A(\pi,M)-A(\pi,M')=\sum_{v:h_v\in U}a_v+w[D(M)-D(M')]\ge0 .
$$

A finite maximum of nonincreasing terms falls precisely when all old maximizers fall. Thus the peak falls exactly when every old peak loses a positive private holding. All old replays remain available, so minima and then maxima preserve antitonicity. Learn effort falls strictly iff every formerly worst context has some replay below the old bound at $M'$, by finiteness. Only lower ranks can help an unmastered root since every nested request strictly descends.

Thus threshold readiness is upward closed among sets omitting $h$. In a proposed prerequisite order the full strict predecessor ideal is itself a frontier state for $h$ and is contained in every such state. Testing there is necessary and sufficient.

Compulsory **prior mastery** on single-skill, no-forgetting histories from the empty set is transitive for attainable skills. If every acquisition of $b$ requires earlier $a$, and every acquisition of $d$ requires earlier $b$, the prefix through $b$ witnesses earlier $a$ on each history reaching $d$. Local savings alone imply neither transitivity nor a unique minimal preparation. Preserve incomparable alternatives as in [the settled boundary](../../../results/modeling-boundaries.md) and [frontier results](../../../results/preservation-and-prerequisites.md).

Call an input covered when $d_x(M)<\infty$. Coverage grows with $M$ since adding options preserves each legal solution. With $\lambda=0$ both solve coordinates are antitone since old solutions persist. In general each old trace gains fan $\lambda\sum_v |(C_v\cap U)\setminus\{h_v\}|$, a nonnegative modular increment that can exceed its savings. For any finite bound $\tau$, worst-case feasibility is exactly

$$
\forall x\in X_q\quad\exists\pi\in\Pi_M(x)\quad e(\pi,M)\le\tau .
$$

Check this on the actual repertoire. Call a member necessary relative to a feasible $M$ when omitting it violates the bound. An optional augmentation may instead lower the mean while retaining feasibility. Neither observation alone specifies a learning edge.

**Set functions.** Submodularity means $g(A)+g(B)\ge g(A\cup B)+g(A\cap B)$, supermodularity the reverse. Fixed trace and instant costs (substitute that instant for the peak) are modular by direct expansion, hence both. Maximizing over inputs or instants can destroy both inequalities.

Let an unmastered plan choose by input between two pairs of consecutive distinct fact calls, $(a,b)$ or $(d,h)$, with equal overhead and no holdings. Then learn cost up to a constant is

$$
g(M)=2\max(|\{a,b\}\setminus M|,|\{d,h\}\setminus M|).
$$

Writing concatenated letters for sets, $(ab,dh)$ gives $4+4>0+4$ and $(ad,bd)$ gives $2+2<2+4$. For the single-trace version let the root request $a$ then $d$. Each holds one private unit while requesting $b$ or $h$ respectively, each child also holding one private unit. With zero other holdings the peak term has the displayed form with $w$ replacing $2$. Other direct work adds only modular terms.

Neither inequality holds generally for either solve coordinate, even on a singleton profile. Fix an automatic plan and its mastered fact in the background, with outer bound two. The plan costs 12 (six successive automatic fact requests of one kind, zero holdings). Allow two distinct direct automatic rewrites costing 1 each and a separate two-move route costing $2+1+1+3=7$ (two matches, transition, switch, one shared unit). Use distinct cues, with the fact and the second half each confined to its own intermediate interface. Adding the direct alternatives separately gives $2<13$, adding the two necessary halves separately gives $24>19$. All can copy a token, directly by an edit or a lookup, via an intermediate tag or through the plan. Thus no general greedy guarantee follows.

**Accounting.** $\mathcal T$ justifies transformations, $\mathcal R$ fixes accessible syntax, granularity, cues, plans and storage, $\mathcal Q$ fixes demands, tools and frequencies, and $\theta$ prices observations. Equality of values cannot erase format constraints by the terminal test. The tool can change possible traces and peak load. At the same prices paper helps Add and raises the cost of a single borrow (§7), so neither tool universally minimizes effort. M2 supplies thresholds and skill qualification, M3 the objective.

## 5. Arithmetic and algebra probe

Use exact natural and rational arithmetic, order, divisibility and linear equations over the rationals. Numerals are decimal words with no leading zeros except `0`. Pad operands on the left internally. Fraction syntax `a/b` has $b>0$ and permits unreduced inputs. Canonical output requires $\gcd(a,b)=1$. Mixed syntax `k r/b` denotes $k+r/b$ with $k\ge1$, $0<r<b$ and the same coprimality requirement on $r,b$. Signs and Booleans have unique tokens.

| Goal | Complete profile and required answers |
| --- | --- |
| Add | `347+286 → 633`, `519+483 → 1002`, `312+126 → 438` |
| Subtract | `453−127 → 326`, `403−157 → 246`, `1003−157 → 846` |
| Multiply | `23×14 → 322`, `36×27 → 972` |
| First divides second | `(3,12) → true`, `(5,12) → false` |
| Reduce | `8/12 → 2/3`, `6/9 → 2/3`, `7/4 → 7/4` |
| Compare | `(1/3,3/4) → <`, `(2/5,1/3) → >`, `(2/4,3/6) → =` |
| Add unlike fractions | `1/3 + 1/4 → 7/12`, `1/6 + 1/3 → 1/2` |
| Convert to mixed | `7/4 → 1 3/4`, `11/3 → 3 2/3` |
| Convert to fraction | Reverse the two mixed pairs |
| Isolate the unknown | `2x+6=14 → x=4`, `3x+2=11 → x=3` |

**Conventions for both probes.** Uniform profiles, mental by default. Also issue separate paper tasks for Add, Subtract and word reversal. Tool branches belong to one schema. Outer cap one except Compare (two) and equations (three). Each lower request has one attempt. Only the named moves are candidates. Each interface has its own cue, shared by its alternatives. Only methods of the current goal interface can be attempted. The two equation moves share one interface.

Use the longest path of lower requests as interface rank. Structural scans have the traversed length as cap. In a zero scan the remaining higher width bounds the search.

Each named use requests the indicated interface. Multiply denotes a request open to Partial Products and Standard. Structural scans emit one $I$ per item, while loops also emit $T$ per test. All other internal events and holdings are specified below. Pattern matching is covered by $k$ unless computations are given. Wiring arguments, positional indexing, padding, literal construction, immediate result transfer and committing final output are free.

Only designated pending items count, one unit each, shared unless marked private. Store each designated **buffered** item internally until use under mental, or write immediately and read once just before use under paper. Count it internally at both transfer instants. All other holdings stay internal.

**Facts.** Each table below is one move emitting one $F$. For digits $u,v$, AddDigit and MulDigit return the low digit and tens of $u+v+t$ and $uv+t$ respectively, with incoming carry $t$ at most 1 and 9 respectively. SubDigit returns $u-v$ for augmented $0\le u\le19$ with digit result. Div returns quotient and remainder for positive divisor, CompareInt returns the order sign, and Half returns $\operatorname{sgn}(2a-b)$ for `a/b`. Use fields from 0 through 144 for these last three bounded tables, with positive denominators.

**Columns.** For Add and Subtract scan low to high over the wider width. Buffer each result digit except the last. At the end emit the high part then drain digits high to low, suppressing leading zeros in the numeral view. These transfers involve no additional loop events. Add requests AddDigit per column starting at carry zero. Consume the incoming carry, then hold the nonzero outgoing carry across the boundary, including while buffering the digit. A final carry goes directly to the high part.

Subtract tests deficiency once ($T$) per column, requests Borrow if deficient, then SubDigit. Borrow tests the adjacent higher digit for zero ($T$). If zero, request AcrossZeros. In either case decrement the donor and augment the deficient digit by ten ($P$ each). AcrossZeros scans upward while the digit is zero, replacing each zero by nine ($P$ each), returning the first positive position. Hold one private scan item through all tests and writes of this scan. The higher block is positive by sufficiency of the minuend. For $z$ intervening zeros its change is $-10^z+(10^z-1)=-1$.

Each changed digit, including the augmented one, becomes a buffered item in the column workspace at production. Consume it at its column, releasing before producing a result digit. Read a corrected higher digit just before its deficiency test, and the augmented low digit just before SubDigit. No profile requires a second borrow.

The common decrement and augmentation are always performed. Mastering AcrossZeros can mask just its scan work. At equal width the extra request still costs a match and the longer correction list cannot reduce the peak in these cases. The argument compares like tool and mastery conditions. It imposes no universal ordering on different strategies.

**Multiplication.** Hold one running sum throughout, initially zero, replacing it on return from Add. Shift each summand by its position in one $P$ even at position zero, then request Add. Partial Products scans digit pairs in one traversal, multiplier index outermost, low indices first. Request MulDigit with zero carry for each pair and shift by the sum of indices. Standard scans multiplier digits low first, requesting Row and shifting by the multiplier index. Row uses the Add scan and storage rule over the multiplicand width with MulDigit and the fixed multiplier digit. Distributivity gives the pair sum and grouping by multiplier index gives the row sum.

**Divisibility and conversion.** Divides requests Div with the operands reversed and tests remainder zero ($T$).

Gcd holds one private pair throughout. While the second field is positive request Div and replace the pair by divisor and remainder. The initial second field bounds the iterations by strict descent. Reduce requests Gcd, then Div on numerator and denominator by that gcd. Hold the divisor during the first division and the first quotient during the second. Common divisors are invariant under each remainder step, so the quotients are coprime.

ToMixed requests Div once to produce the whole part and remainder. ToFraction requests Multiply on $k,b$ then Add on the product and $r$. The product passes directly. Both preserve value and normality by Euclidean division and $\gcd(kb+r,b)=\gcd(r,b)$.

**Compare.** For `a/b,d/e` hold the first result during the second request only, then consume both. Common Denominator requests MulDigit twice with carry zero for $ae,db$ (all fields here are digits), then CompareInt on the assembled products. Scaling by $be>0$ preserves order. Benchmark requests Half twice. Test ($T$) whether the signs differ or are both zero. On success return their order ($P$), otherwise miss. This is sound by ordering relative to one half. Both moves can be selected directly on the original goal.

**Fraction sum.** Request Multiply for $ae,db,be$ in order, Add for the numerator $ae+db$, then Reduce over $be$. Hold each product from return until entry to its consuming request. Scaling gives the sum. Each Multiply independently admits either plan, giving eight realizations per input within this single schema.

**Equations.** Represent $ax+b=c$ by integer fields with $a>0$, printing unit coefficient and zero offset implicitly. Accept only $x=c$ with coefficient one and offset zero, checking equality of solution sets by exact arithmetic. Each successful rewrite costs one $P$. Shift subtracts $b$ from both sides when $b\ne0$. Scale divides all fields by $a$ when $a>1$ divides both $b,c$. Guards are primitive pattern predicates. Both preserve solutions. Hold one shared equation between successful moves until consumed, including across misses. Either move may start the first problem. The second needs a shift before scaling.

## 6. Word control

Take the free monoid on `a,b` with concatenation, reversal and repetition. Literal words are canonical. A run is a letter and a nonempty string of tally marks, printed by length. Decode a list by concatenating the indicated repetitions. Canonical lists have distinct adjacent letters.

| Goal | Complete profile |
| --- | --- |
| Reverse literal | `ab → ba`, `aabb → bbaa`, `abaa → aaba` |
| Encode in canonical runs | `aabb → [(a,2),(b,2)]`, `abaa → [(a,1),(b,1),(a,2)]` |
| Decode to literal | Reverse the two encoding pairs |

- Emit appends one letter to the answer ($P$). Backward scans right to left requesting Emit per letter. Stack scans forward pushing one buffered letter ($P$) per step, then scans the original stack length popping ($P$) and requesting Emit per step. Each outputs the letters in reverse index order.
- Encode scans left to right holding one private open run from the first update through the end. Test once per letter whether to start a run ($T$), closing any previous run, then start or extend ($P$). The closed runs and open run decode to the scanned prefix and adjacent runs differ.
- Decode scans runs and within each scans marks, requesting Emit per mark. This realizes the defining concatenation. All structural bounds are the traversed lengths.

## 7. Exact verification contract for `scripts/verify_m1.py`

Use one generator, trace evaluator and optimizer for both probes. Compute with exact fractions at the §3 prices. Enumerate all legal attempts through the caps, validate every application and compare terminal answers with §5–6. Check failures of syntax, canonicality and semantics independently. Expect 23 arithmetic and algebra candidates and five word candidates. In particular there is one Add across widths and tools, one AcrossZeros across run lengths, two distinct multiplication plans and one fraction-sum schema. Unless marked open, use **prompted** traces and the stated mastery set (default empty).

### 7.1. Preparation and tools

Check the fixed-trace difference formula and peak criterion for each single mastery addition over subsets of labels occurring on the trace. For prompted minima and maxima use the union of labels across replays, testing strictness as in §4. Labels absent from execution can still affect open fan. Reproduce both set-function counterexamples.

On Add with three columns, $N=4,J=2,S=0$, and three iterations plus three facts give $A=15+3D+ (W+R)/2$. In table order the mental peaks are $(3,3,2)$ and costs $(24,24,21)$. Paper writes and reads two digits, peaks at $(2,2,1)$ and costs $(23,23,20)$. Mastering AddDigit saves 6 on each. Every nested Add has width at most three and peak at most three. Thus $E^{\mathrm{learn}}_\theta(\mathrm{Add}\mid M)$ goes from 24 to 18 on adding AddDigit to the empty set. Adding SubDigit alone leaves it at 24. Reject any paper action in mental mode.

### 7.2. Borrowing

For width $n$, zero count $z$ and $\delta=1_{z>0}$, $N=n+2+\delta$, $J=n$, $S=1$. Internal work is $4n+3+\delta(3z+1)$. The column loop, deficiency tests and digit facts give $4n$. Borrow contributes three. The scan contributes $z$ edits, $z$ iterations and $z+1$ tests.

| Input | Cost before storage | Mental peak | Mental total | Mental with AcrossZeros | Paper write/read pairs | Paper total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `453−127` | 24 | 2 | 30 | 30 | 4 | 31 |
| `403−157` | 29 | 3 | 38 | 34 | 5 | 40 |
| `1003−157` | 38 | 4 | 50 | 43 | 7 | 51 |

The mental correction list reaches $z+2$ items. Each consumed correction frees space for a result digit. Paper uses $n-1+z+2$ pairs. Paper peaks are $(1,2,2)$ since a nine being written overlaps the private scan item. Mastering AcrossZeros leaves peaks $(1,1,1)$ and paper totals $(31,33,41)$. On paper its own prompted cost for $z$ zeros falls from $1+(3z+1)+6+z/2$ to $1+3+z/2$, including the $z$ writes and the shared digit at transfer.

### 7.3. Representations and composition

- On `7/4` Gcd takes three iterations, hence $7$ local units, four matches, two transitions and six fact units. Reduce adds three matches, two transitions, one switch and four fact units. Peak one gives $19+10+3=32$. ToMixed costs $2+2=4$. Reject swapped forms despite equal decoding, reject `4/6` for reduced `8/12` and check both round trips.
- On `23×14` Partial Products accumulates `12,80,30,200` and Standard accumulates `92,230`. An $n$-column Add or Row contributes $5n$ before storage including its own match. Partial Products costs $1+7+7+8+12+45+3(3)=89$ from the root match, transitions, switches, local iterations and shifts, four digit attempts, nine addition columns and peak. Standard costs $1+3+3+4+20+25+3(4)=68$. Only Standard uses Row. Check the carry into the hundreds in `92+230`.
- With all proper helpers automatic the respective costs are $1+7+7+8+4+18+9=54$ and $1+3+3+4+8+10+12=41$. Mastering the root too leaves 46 and 37. On `36×27` check empty-mastery costs 99 and 70 in the same order.

For the three Multiply requests of a fraction sum, let $j$ count Standard selections and $l$ changes between successive selections. On `1/3 + 1/4` require $109+2j+l$ across all eight traces. Three Partial Products contribute $13+13+18$, Add contributes 5 and Reduce 41 before storage. The root adds one match, four transitions and two switches. Peak four includes two pending products, the running sum and a buffered digit. Each Standard choice adds two units for these one-digit factors. On `1/6 + 1/3` Reduce contributes 23 instead, giving $91+2j+l$. The empty-mastery learn maximum is therefore 109.

### 7.4. Open choice, completeness and augmentation

Write $C,H$ for Common Denominator and Benchmark. In open solving with just $C$ mastered every comparison costs $4+2+1+6+3=16$ (matches, transitions, switch, facts, peak). With just $H$ the first and third cost $3+1+4+3=11$, and the middle is uncovered. No helper mastery is assumed.

With both, add $1/2$ at the outer choice even on the same-side pair. Minima in order are $(23/2,33/2,23/2)$, hence worst $33/2$ and mean $79/6$. On the middle pair an attempted miss followed by $C$ costs $23/2+1+1+33/2-3=27$. The two attempts share one peak charge.

Compare the two feasible repertoires under bound 17. The shortcut saves $2(16-11)/3-1/2=17/6$ on average after fan and raises the worst cost by $1/2$. Under bound 16 adding it breaks feasibility. Setting $\lambda=0$ restores worst 16 and gives mean $38/3$.

For the **Pareto frontier over all repertoires** include MulDigit, CompareInt and Half in the background. Then adding only $C$ gives (worst, mean) $(10,10)$, and adding $H$ gives $(21/2,17/2)$ from $(15/2,21/2,15/2)$. These are globally nondominated for Compare. Every complete repertoire contains $C$. With or without $H$ the indicated background minimizes every component in that class, since these helpers have singleton cues and all their internal costs are now zero. Other moves cannot affect this task. Bound 11 admits both points.

With Shift and Scale mastered, enumerate `2x+6=14 → 2x=8 → x=4` and `2x+6=14 → x+3=7 → x=4`. Both cost $2+1+1+3+1=8$ including two fan charges. Check `3x+2=11 → 3x=9 → x=3` at the same cost. Either singleton repertoire is incomplete.

### 7.5. Same engine on words

On `aabb` Backward costs $5+3+4+4=16$. Stack adds four iterations, eight edits and peak four, giving 40 mental or $28+4+3=35$ on paper. With only Stack mastered these become 24 and 19. With both alternatives and Emit mastered, open Backward costs $17/2$ and Stack costs $41/2$ mental or $31/2$ paper. Check stack peak two on `ab`. With Backward and Emit mastered, adding Stack raises the minimum by $1/2$ on every word under either tool. Thus even the mean can increase.

Encoding `aabb` costs $1+4+4+4+3=16$, decoding costs $5+3+6+4=18$. Verify round trips and reject a split adjacent equal run despite correct decoding. No arithmetic-specific operation is needed by the search or effort rules.
