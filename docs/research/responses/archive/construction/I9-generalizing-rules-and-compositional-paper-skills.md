# I9 Rev 4 · Scoped paper procedures and compositional mastery

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for decision · Astra**

The Rev 4 verification run covered controls 11 and 12 in D and the timed workload in E.

The principal results are:

| Result | Rev 4 |
|---|---:|
| A · Structural generalization | 7,920 unseen cases solved |
| B · Directed fact transfer | \(J=213\) |
| C · Hierarchical procedure mastery | \(J=21{,}902\) |
| C · Exact price crossover | \(\gamma=120\) |
| D · Adversarial controls | All 12 passed |
| E · Independent verification | 192 coordinate replays · Median 231.49 ms |
| F · Right-to-left traversal | Both variable-width strings exported |
| G · Cross-root procedural transfer | \(151/8\to169/16\) |
| G · Transfer with unfamiliar facts | \(151/8\to197/16\) |

---

## 1. The mathematical distinction

A paper procedure can exhibit three different kinds of regularity.

1. **Structural regularity.** Copying preserves an arbitrary supplied glyph. Equality testing compares arbitrary glyphs. Neither operation needs a separate learned fact for each symbol.
2. **Relational knowledge.** Computing a finite operation may require knowing particular associations between glyphs.
3. **Procedural organization.** A calculation may require a recurring arrangement of observations, retrievals, writes, movements and subordinate calculations.

These distinctions matter both in the representation of a skill and in deciding which work its mastery makes easier.

For example, consider

\[
(a,b,x)\longmapsto
\begin{cases}
x & a=b,\\
\square & a\ne b.
\end{cases}
\]

An extensional representation needs \(g^3\) rows for an alphabet of size \(g\). A structural description requires one equality test and one copy.

Conversely, an arbitrary function \(G^2\to G\) has \(g^{g^2}\) possibilities. An unknown entry of an arbitrary such function cannot generally be determined from observations of other entries.

The representation should exploit the first regularity while preserving the second limitation.

I propose one machine with scoped procedures, structural operations and shared finite relations. Its mastery model separately accounts for demonstrated procedural patterns and demonstrated relational facts.

The construction takes the public questions, notation and resource assumptions as inputs. Programs, intermediate representations, relations, lessons and teaching dependencies are joint optimization variables.

---

## 2. Mathematical specification

### 2.1 Inputs and modeling parameters

Take a finite nonempty family of public requests. Each request \(q\) has a nonempty finite multiset of printed questions and a decidable final predicate

\[
A_q(I,B|_{O_I}),
\]

where \(I\) is the original question and \(O_I\) its designated answer region.

Each request has one compulsory root definition. Visible variants of one request must use that definition. Distinct public requests may ask different questions of identical paper.

The public notation determines the tight axis-aligned rectangle \(D_I\) enclosing the input and answer fields. Every question must have \(D_I\ne\varnothing\).

No intermediate ink, auxiliary geometry, regime selector, skill decomposition or algorithm is supplied.

Fix common parameters:

- A finite ink alphabet \(G\), with \(\square\notin G\).
- A total order on \(G\cup\{\square\}\).
- A finite relative window \(\Delta\subset\mathbb Z^2\) containing zero.
- Maximum relation arity \(k\) and maximum rows per relation \(r\).
- Description, tick, footprint and occupied-ink bounds \(L_{\max},T_{\max},P_{\max},K_{\max}\).
- Rational prices and load parameters from §§3–4.

Generic writable glyphs may be available for intermediate computations. Their mathematical interpretation is synthesized.

Correctness is required on the supplied questions. Claims about additional questions require separate proof or evaluation.

### 2.2 Physical state

Use Cartesian paper coordinates with east increasing the first coordinate and south increasing the second.

The machine state comprises

\[
(B,p,\kappa,t,F).
\]

Here:

- \(B:\mathbb Z^2\to G\cup\{\square\}\) is the shared paper.
- \(p\in\mathbb Z^2\) is the focus.
- \(\kappa\) contains lexical control and saved scope locations.
- \(t\) is the tick count.
- \(F\) is the smallest rectangle containing \(D_I\), every visited focus and every sampled location.

Let \(\operatorname{nw}(D_I)\) denote the northwest corner of \(D_I\). Initially the paper contains exactly the printed ink, \(p=\operatorname{nw}(D_I)\), and \(F=D_I\).

A procedure cannot inspect the stack, addresses, counters, accumulated footprint, remaining resources or execution history.

Saved locations are used exclusively for control and return. Acyclic calls and lexical nesting bound stack depth by the stored description size.

Local actions use at most \(\max(k,2)\) temporary glyph slots, together with bounded scanning and decision control. Temporary observations disappear upon completion of their action.

At entry and throughout execution require

\[
t\le T_{\max},\qquad
|F|\le P_{\max},\qquad
|\operatorname{supp}B|\le K_{\max}.
\]

Every violation is execution failure.

All relative cell and frame operands belong to \(\Delta\). Movement directions belong to

\[
\mathcal D=\{-1,0,1\}^2.
\]

Every movement direction must satisfy \(d\in\mathcal D\cap\Delta\).

### 2.3 Local actions

Write \(B_p(u)=B(p+u)\).

Every write samples its destination and requires it to be blank. A blank result leaves ordinary blank paper.

#### Copy

\[
\operatorname{Copy}(u,v):
\qquad B(p+v)\gets B_p(u).
\]

Require \(u\ne v\). Sample the source followed by the destination.

#### Literal emission

\[
\operatorname{Put}(a,v):
\qquad B(p+v)\gets a,
\qquad a\in G.
\]

#### Relational inference

A stored relation is a nonempty set

\[
R\subseteq(G\cup\{\square\})^a,
\qquad 1\le a\le k,\quad |R|\le r.
\]

A static instruction

\[
\operatorname{Infer}(R;u_1,\ldots,u_a;j)
\]

binds distinct offsets to the columns of \(R\) and designates destination column \(j\).

Sample all ports in canonical column order. With \(y_i=B_p(u_i)\), require

\[
y_j=\square
\]

and

\[
\left|\{r\in R:\forall i\ne j,\ r_i=y_i\}\right|=1.
\]

Commit the destination value of the unique supported row.

All stored rows must support an inference in at least one original external execution. Invocation replays and diagnostics contribute no row-use evidence.

#### Canonical relation identity

For each permutation \(\pi\) of the columns, permute each row accordingly and lexicographically sort the resulting rows.

Define

\[
\operatorname{can}(R)=
\min_{\pi\in S_a}
\operatorname{sort}
\{(r_{\pi(1)},\ldots,r_{\pi(a)}):r\in R\}.
\]

Store precisely one representative per column-permutation class.

Transport the corresponding binding and destination into canonical coordinates. When multiple permutations attain the same representative, retain the possible distinct bindings as synthesis choices. Each static site fixes one binding across all executions and diagnostics.

The identity of a fact is

\[
(\operatorname{can}(R),r^*),
\]

with \(r^*\) in canonical coordinates.

Practicing one row does not establish practice of its other column permutations.

### 2.4 Guards

A guard consists of one atomic observation and a polarity bit.

The atomic observations are

\[
\begin{aligned}
&B_p(u)=\square,\\
&B_p(u)=a,\quad a\in G,\\
&B_p(u)=B_p(v),\quad u\ne v,\\
&p+u\in D_I.
\end{aligned}
\]

Either polarity is available for every atom. The observation is performed once and its Boolean result is complemented when the polarity is negative.

A frame observation samples the geometric location \(p+u\), enlarges \(F\) to include it, and returns its membership in the original public rectangle. It does not read the glyph at that location.

A blank or literal guard samples one cell. A cell-equality guard samples both operands in written order. All guards pay for a decision.

The same guard language governs conditionals and walk termination.

### 2.5 Scoped control

A program body is a finite sequence, including the empty sequence, of statements

\[
\begin{aligned}
A::={}&\operatorname{Copy}\mid\operatorname{Put}\mid\operatorname{Infer}\\
&\mid\operatorname{If}(g,S_1,S_2)\\
&\mid\operatorname{At}(d,S)\\
&\mid\operatorname{Walk}(d,g,S,F)\\
&\mid\operatorname{Call}(P).
\end{aligned}
\]

Here \(S,S_1,S_2,F\) are bodies. In the walk syntax, \(F\) denotes a final body, distinct from the physical footprint by context.

Every successful statement finishes at its entry focus.

**Conditional.** Evaluate \(g\), then execute exactly the selected body.

**Scoped neighboring computation.** `At(d,S)` requires \(d\ne0\). Move one unit in direction \(d\), execute \(S\), and return one unit.

**Scoped traversal.** `Walk(d,g,S,F)` has the following semantics.

```text
Remember the entry focus.

Repeat:
    Activate the current iteration.
    Execute S here.
    Evaluate g here.

    If g is true:
        Execute F here.
        Finish the traversal.

    Otherwise:
        Advance one unit in direction d, if d is nonzero.

Return along the traversal to the entry focus.
```

The final body is the continuation at the stopping location. It executes exactly once on successful completion.

This one control construct expresses both scanning and locating.

| Computation | Expression |
|---|---|
| Process every position through the stopping position | `Walk(d,g,S,[])` |
| Locate a landmark and compute there | `Walk(d,g,[],F)` |
| Accumulate work and finish at the boundary | `Walk(d,g,S,F)` |

The guard is evaluated after the iteration body. It can inspect newly produced ink.

A stationary direction permits repetition at the same position. Each iteration still pays activation and guard costs.

**Invocation.** `Call(P)` executes the named procedure at the current focus, on the current paper, and resumes there.

Definitions form an acyclic call graph. Compulsory roots may also be invoked. Every stored body must be syntactically legal, including dormant branches and uninvoked definitions.

There is no traversal-axis restriction.

#### Scope theorem

Every successfully completed body restores its entry focus.

**Proof.** Induct over the acyclic definitions and lexical syntax. Local actions preserve focus. A conditional inherits the property of its selected arm. An `At` computation reverses its initial movement. A called body restores its entry focus by induction. In a walk, each iteration body and the final body restore their respective entry positions. Reversing the traversal then restores the original focus. Concatenation preserves the property. \(\square\)

#### Termination

Every nonempty dynamic statement and every walk iteration spends at least one tick. Therefore bounded execution deterministically succeeds or fails, including stationary traversals and exponentially expanding acyclic calls.

---

## 3. Storage and work

### 3.1 Description length

Count each stored definition body once.

Define the guard operand cost \(a(g)\) to be one for blank and frame observations, and two for literal and cell-equality observations.

The guard polarity belongs to the chosen observation opcode.

| Construct | Description units |
|---|---:|
| `Copy(u,v)` | 3 |
| `Put(a,v)` | 3 |
| `Infer` of arity \(a\) | \(1+a\) |
| `If(g,S₁,S₂)` header | \(1+a(g)\) |
| `Walk(d,g,S,F)` header | \(2+a(g)\) |
| `At(d,S)` header | 2 |
| `Call(P)` | 1 |
| Auxiliary definition header | 1 |
| Stored relation \(R\) of arity \(a\) | \(a|R|\) |

All constituent bodies count, including both conditional arms and the final walk body.

Sequences, empty bodies and compulsory root headers cost zero.

The walk header pays for the traversal direction and the signed observation with its operands. The inference opcode includes its designated destination role and bounded relation reference.

This is a bounded-vocabulary description tariff. It is not a claim about optimal binary encoding.

### 3.2 Dynamic tariff

| Event | Ticks | Cold work |
|---|---:|---:|
| Exercise entry | 1 | 1 |
| Cell sample | 1 | \(1/8\) |
| Frame observation | 1 | \(1/8\) |
| Guard decision | 1 | 1 |
| Commit, including blank | 1 | 1 |
| Relation retrieval with \(m\) matching rows | \(1+|R|\) | \(1+m\) |
| Call activation | 1 | \(1/8\) |
| Walk iteration activation | 1 | \(1/8\) |
| Unit outward movement | 1 | \(1/8\) |
| Unit return movement | 1 | \(1/8\) |

Charge movement when performed. Returning along a traversal therefore incurs every actual return step.

A stationary traversal emits no movement and pays no movement charge.

A successful retrieval has \(m=1\). Split its work into one retrieval-base unit and one fact-support unit.

For example:

| Successful operation | Ticks | Cold work |
|---|---:|---:|
| Copy | 3 | \(5/4\) |
| Put | 2 | \(9/8\) |
| Ternary inference with four rows | 9 | \(27/8\) |
| Blank, literal or frame guard | 2 | \(9/8\) |
| Cell-equality guard | 3 | \(5/4\) |

The tariff makes relation scanning expensive in elapsed execution and assigns separate cognitive work to the fact retrieved.

---

## 4. Mastery and transfer

### 4.1 Exercises and provenance

Write \(X_v\) for the exercise multiset of vertex \(v\).

A compulsory vertex owns exactly its external executions.

An optional vertex \(v\) selects one dynamically invoked auxiliary definition (\(X_v\ne\varnothing\)). Distinct optional vertices select distinct auxiliary definitions. For each \(v\), \(X_v\) comprises every dynamic invocation of its selected definition across all original external executions.

Identify each invocation by the external occurrence and its dynamic nesting position.

Replay each selected invocation from its actual pre-call paper, focus, original frame and accumulated footprint. Reset ticks and charge a fresh exercise entry. The caller's activation lies outside the selected exercise.

Require identical body observations, supports, decisions, physical movements, resulting paper, focus and footprint.

Replays create no additional exercises. All evidence comes from original external executions and their diagnostics.

### 4.2 Procedural patterns and facts

The central modeling decision concerns what an automatic procedure preserves across applications.

A mastered copy should apply to an unfamiliar glyph. A mastered traversal should operate on unfamiliar ink. A mastered relational query should reduce the effort of performing the query while still requiring knowledge of its particular answer.

Accordingly, record two kinds of demonstrated work.

#### Structural identity

Associate each stored body with a structural identifier.

Construct identifiers bottom-up in call dependency order. Intern the ordered syntax of each sequence, including all branches, operands, signed guards, canonical relations, bindings and destinations. Replace each callee name by its previously interned body identifier.

Two body identifiers agree exactly when these structural descriptions agree.

This construction ignores definition and relation names. It preserves call structure and static operands. Interning stores shared bodies once, including when a depth-\(d\) call graph represents an expansion of size \(2^d\).

#### Ordered procedure string

For an exercise \(x\), let \(\tau(x)\) be the following ordered string of structural positions.

| Statement | Positions in execution order |
|---|---|
| `[]` | Empty string |
| Sequence | Concatenation in written order |
| `Copy(u,v)` | `Copy(u,v)` |
| `Put(a,v)` | `Put(a,v)` |
| `Infer(R;u;j)` | `Infer(can(R);u;j)` |
| `If(g,S₁,S₂)` | `If(g,result)`, then the selected body's string |
| `Call(P)` | `Call(id(P))`, then the called body's string |
| `At(d,S)` | `AtOut(d)`, body string, `AtReturn(d)` |

For a walk with \(l\) successful iterations, emit:

1. `Iter(d,g)` for the first iteration.
2. Its body string.
3. `Stop(d,g,result)`.
4. If false and \(d\ne0\), emit `Out(d)` before the next iteration.
5. Repeat the iteration activation, body and test.
6. Immediately after the true test, emit the final body's string.
7. Emit \(l-1\) `Return(d)` positions in reverse traversal order when \(d\ne0\).

A stationary walk emits the same iteration, body, test and final-body positions without movement tokens.

The test position owns its observations and decision. Local action positions own all their samples, retrieval and commit work.

All positions retain their cold-work units. A successful inference has a separate fact-support unit attached to its position.

Concrete copied glyphs, sampled cell values and supported relation rows are recorded in the execution evidence. They do not enter the structural string. Literal constants, guard outcomes, relation identities, bindings, destinations and directions do.

This distinction retains operational conditions and domain identity. A query of one relation cannot impersonate the procedural query of an unrelated relation.

#### Breadth

Let

\[
\mathcal P_v=\{\tau(x):x\in X_v\}
\]

and let \(F_v\) contain all distinct supported canonical facts in \(X_v\).

Define

\[
\boxed{B_v=|\mathcal P_v|+|F_v|.}
\]

Every observed pattern and fact counts, including those that earn no transfer.

The empty string contributes one pattern when observed. It exports no work.

A procedure with two realized branches may have two patterns even on thousands of inputs. A traversal executed at different lengths can have different patterns because its actual control work differs.

This is an explicit assumption about repertoire breadth. It does not assert that arbitrary-length execution becomes automatic after observing one length.

### 4.3 Independent necessity

An exercise can contain work whose omission would leave the original question solved.

Credit requires evidence against that possibility.

#### Visit ownership

Construct a visit tree for each original external execution.

- A local action owns its complete operation.
- A conditional owns its observation and decision and encloses its selected arm.
- A call owns its activation and encloses its body.
- An `At` visit owns both movements and encloses its body.
- A walk iteration owns its incoming movement, if any, its activation, its stopping test and the corresponding return movement. It encloses its body and either its final body or subsequent iterations recursively.

These ownership rules partition the positive-cost positions.

#### What is disabled?

The intervention disables one **operation in a particular computational state**.

For each original visit identify the transition by:

- Its expanded static instruction path.
- Its paper and focus at visit entry.
- For each enclosing walk, the pair \((\text{entry_focus},\text{iter_focus})\). The first is the walk's entry focus. The second is the focus at which it entered its current \(S\) or \(F\). Together they determine the remaining return steps.
- Its control phase, including whether an incoming walk advance is due.

The path retains syntactic call and branch locations. It ignores dynamic iteration numbers.

Resource counters, accumulated footprint and execution history do not distinguish computational states for this intervention. They remain enforced during replay.

Independently replay the original question with that transition disabled whenever precisely that state and site recur.

Skipping a transition costs zero and skips its subtree. Skipping an iteration ends that traversal before its incoming advance. That traversal returns over the distance it has already traversed.

Every other transition executes normally, including the same static instruction at another focus or on changed paper.

This choice distinguishes a new computational opportunity from retrying precisely the operation under examination.

#### Diagnostic outcome

Use the original tick, footprint and ink limits and the original final predicate.

A diagnostic supplies evidence exactly when execution fails or the final answer is rejected.

The global stored-row-use condition is waived during every diagnostic.

There is no original-visit-count cutoff. Completing the original \(n\)th visit is permitted. Entering an additional visit is also permitted when resources allow it.

An additional iteration alone establishes nothing. A longer successful reroute defeats the necessity claim.

Because the original paper is write-once, a replay can recognize an unchanged paper since the disabled transition by checking whether any new ink has appeared. Full board snapshots are unnecessary.

#### Why repeated-state disabling matters

Consider

```text
Walk((0,0), B(0,1) = 1,
     [Put(1,(0,1))],
     [])
```

with the answer requiring \(1\) at \((0,1)\).

The original run contains two visits.

Skipping the write once would allow exactly the same write to succeed on the next stationary iteration. That intervention tests the timing of a particular encounter.

Here the question is whether the computation can succeed without performing that operation in that state.

Disabling the transition keeps the destination blank. The post-body guard remains false, and repeated activation ultimately exhausts the real tick allowance.

Both visits receive evidence.

Conversely, if skipping a write activates a longer branch that reaches a different instruction and solves the question within the physical limits, the original write receives no evidence.

#### Enclosing necessity

Mark an original visit exactly when its own diagnostic and every enclosing visit's independent diagnostic supply evidence.

Compute this conjunction down the original visit tree once.

A dispensable invocation cannot manufacture evidence for its internal operations.

The interpretation is operational dependence on the selected computation under the declared resource limits. It does not establish logical necessity across all possible algorithms.

### 4.4 Recurrence and meaningful input variation

Recurrence should distinguish real practice across questions from repeated presentation and irrelevant variation.

Group marks by expanded static instruction site within the exercise definition. Retain internal call paths and forget outer invocation paths and iteration indices.

For each original external execution, collect observations owned by marked visits of the following kinds:

- A source or guard sample at a paper location that has not yet been the destination of any commit during execution.
- A frame-membership observation.

Write each observation as

\[
(\text{kind},z,a),
\]

where \(z\) is its original northwest-relative coordinate and \(a\) is its observed glyph or membership bit.

Destination blank preconditions provide no input variation.

Two external executions exhibit a qualifying contrast when:

1. They have marked observations of the same kind at the same coordinate.
2. The observed values differ.
3. Replaying at least one execution with the other witnessed value substituted consistently at that coordinate causes failure or a rejected answer.

Replay from the start with the original question \(I\), rectangle \(D_I\) and predicate \(A_q(I,\cdot)\) fixed. Waive global row use. Keep the original caps except for the single ink adjustment below.

- **Cell.** For \((\mathrm{cell},z,a)\) and \(a'\ne a\), initialize only \(B(\operatorname{nw}(D_I)+z)\) to \(a'\) and run normally. Use \(K_{\max}+1\) exactly when \(a=\square\) and \(a'\in G\), so synthetic initial ink cannot itself exhaust the ink allowance. This also applies when \(\operatorname{nw}(D_I)+z\in O_I\). A marked source or guard sampled that location before any commit there, and the original predicate still judges the final answer.
- **Frame.** For \((\mathrm{frame},z,b)\), set the frame-membership result at \(\operatorname{nw}(D_I)+z\) to \(1-b\) throughout the replay. Keep the initial paper, all other frame memberships and all caps unchanged.

For a vertex \(v\), a site within \(v\)'s definition recurs exactly when marked occurrences of that site arise within exercises of \(X_v\) originating from two distinct external executions exhibiting a qualifying contrast.

A **source-eligible** position has a marked owner at a recurring site.

#### Why require the observation contrast?

A bypassable empty conditional that reads irrelevant ink has no marked observation.

There is a stronger attack. A conditional can read irrelevant ink and execute the same essential calculation in both arms. Skipping the entire conditional then fails, so the conditional is marked.

If every witnessed alternative at one coordinate preserves success in both directions, that coordinate cannot supply a contrast. Self-equality is illegal by \(u\ne v\). Copying \(j\) to fresh \(t\) and comparing them still yields equality because the copy and comparison see the same substituted input. Repeating a guard on unchanged \(j\) likewise gives the same result both times, so a double guard cannot divert execution into an inconsistent branch. In each identical-arm attack the required call still executes.

Frame membership is treated as an observation in its own right. A width change can qualify even when all common ink cells contain the same glyph.

This criterion establishes sensitivity of the chosen computation to observed differences. Deliberately routing a calculation through otherwise artificial but consequential distinctions remains possible.

### 4.5 Transfer

A vertex exports:

1. Every nonempty structural exercise string whose positions are all source-eligible.
2. Every exact canonical fact supported by a source-eligible inference.

A structural export covers the procedural units of each exact contiguous occurrence \([i,j)\) in a recipient exercise's structural string if and only if **every position in \([i,j)\) has a marked owner**. Overlapping occurrences qualify independently.

A fact export covers the support unit of each recipient inference retrieving that exact canonical fact only when that inference has a marked owner, independently of placement and query direction.

**Recurrence is required of the supplier.**

An inference's structural match covers its samples, retrieval base and commit. Its support unit requires a matching exported fact.

Consequently:

- Copying a new glyph can receive procedural relief.
- An unseen relation fact remains cold.
- Distinct relation identities prevent spurious procedural matches.
- A single difficult recipient case can benefit from an established prerequisite.
- Dispensable recipient work receives no discount.

Let \(U(x,M)\) be the union of covered marked units supplied by earlier vertices \(M\).

For rational \(0<\rho<1\), define

\[
C(x\mid M)=
1+\sum_{u\in x}
w(u)
\begin{cases}
\rho&u\in U(x,M),\\
1&\text{otherwise}.
\end{cases}
\]

Entry always remains cold. Multiple suppliers discount a unit only once.

Define the peak

\[
h_v(M)=\max_{x\in X_v}C(x\mid M).
\]

#### Procedural transfer theorem

Suppose an earlier vertex exports a structural pattern \(P\). Suppose a marked recipient interval realizes \(P\), with total procedural weight \(W\) and fact-support weight \(K\). Let \(K'\) be the weight of its supports covered by earlier facts.

Its prepared contribution is

\[
\boxed{\rho W+\rho K'+K-K'.}
\]

**Proof.** Exact structural matching covers every procedural unit. The fact criterion covers precisely the \(K'\) support units. The two classes are disjoint. Apply the cost definition. \(\square\)

The result applies regardless of the concrete glyph sequence that produced the recipient interval.

In particular, invoking a mastered root on unfamiliar intermediate strings can receive substantial relief without granting knowledge of unfamiliar facts.

### 4.6 Mastery DAG

Choose a strict partial order on the selected vertices.

Let \(M_v\) denote the ancestors of \(v\) and \(E\) the cover relation.

Require

\[
\begin{aligned}
&\text{Every optional vertex lies below a compulsory root},\\
&h_v(M_v)\le H,\\
&h_v(M_v\setminus\{u\})>h_v(M_v)
&&\forall(u,v)\in E.
\end{aligned}
\]

The last condition tests withdrawal of each immediate prerequisite.

Since a cover is maximal among the recipient's ancestors, withdrawal leaves a down-set.

Coverage is monotone under adding mastered vertices. Therefore every topological teaching order respects the load bound.

### 4.7 Objective

Minimize jointly over programs, tables, bindings, optional lessons and mastery orders

\[
\boxed{
J=bL+t\sum_xT_x+p\max_xP_x
+s|V|+e|E|
+\alpha\sum_v B_v
+\gamma\sum_v(h_v(M_v)-c)_+.
}
\]

Execution terms range over original external occurrences with multiplicity.

All prices are positive rational numbers. The load bound \(H\) and comfortable-load threshold \(c\) are nonnegative rationals.

The objective prices representation, execution, occupied space, teaching fragmentation, repertoire breadth and individual exercise difficulty.

These remain explicit modeling assumptions.

---

## 5. Exact witnesses

All witnesses use \(\rho=1/8\).

Unless specified otherwise,

\[
b=t=p=s=e=\alpha=\gamma=1,
\qquad H=c=500.
\]

The common Python verifier used a twenty-glyph vocabulary, a radius-two square window, maximum arity four and maximum relation size 256. Its ordinary caps were 2,000 ticks, 1,000 footprint cells, 1,000 occupied cells and description length 1,000. The stationary failure diagnostic additionally used its stated test cap.

The supplied questions and answer predicates determine the evaluation. The programs below are candidate solutions.

### A · Sparse structural generalization

Let \(G=\{0,\ldots,19\}\).

Print \(a,b,x\) at \((0,0),(1,0),(2,0)\). Require the cell at \((0,1)\) to contain \(x\) if \(a=b\), and blank otherwise.

Supply the 80 training questions

\[
(a,b,x)=(i,i+d,i+j)\pmod{20},
\]

where \(0\le i<20\) and \(d,j\in\{0,1\}\).

Consider

```text
If equal((0,0),(1,0)):
    Copy((2,0),(0,1))
else:
    []
```

Enumerate the three possible comparisons between distinct printed positions and the four choices of no action or copying one printed position independently in each arm.

Exactly one of

\[
3\cdot4^2=48
\]

programs fits all training examples.

It solves all \(20^3=8{,}000\) questions, including the 7,920 unseen cases.

| Quantity | I9 | I7 guarded identity | I7 flat relation |
|---|---:|---:|---:|
| Rows for full behavior | 0 | 20 | 8,000 |
| Description length | 6 | 46 | 32,005 |
| Training ticks | 440 | 1,280 | — |
| Peak cold load | \(7/2\) | \(11/2\) | — |

There are two structural patterns, one for each guard outcome. There are no relational facts.

Thus

\[
B_A=2
\]

on both the training and complete question sets.

The positive pattern exports. The negative conditional can be bypassed successfully and earns no export.

With \(H=c=4\),

\[
\boxed{J=6+440+6+1+2=455.}
\]

The full-domain tick sum is 33,200.

The correctness proof follows directly from equality and value preservation. Uniqueness of the fitted program is restricted to the enumerated family.

### B · Genuine facts used in different directions

Use the four-row relation

\[
R=\{000,011,101,110\}.
\]

The three sites, in canonical column order, are

\[
a:(0,0),\qquad b:(1,0),\qquad c:(0,1).
\]

These sites have bounding rectangle \(2\times2\).

Request \(U\) supplies \(a,b\) and asks for \(c\). Request \(V\) supplies \(a,c\) and asks for \(b\).

Both require \(a\oplus b=c\), and each has four external questions.

Each root performs one inference with its respective destination.

| Quantity | \(U\) | \(V\) |
|---|---:|---:|
| Exercises | 4 | 4 |
| Total ticks | 40 | 40 |
| Structural patterns | 1 | 1 |
| Distinct facts | 4 | 4 |
| Exportable facts | 4 | 4 |
| Breadth | 5 | 5 |
| Cold peak | \(35/8\) | \(35/8\) |

The two directed inference patterns differ. Their canonical facts coincide.

Teaching \(U\) before \(V\) gives

\[
h_V=\frac{35}{8}-\frac78=\frac72.
\]

Withdrawal restores \(35/8\).

With \(H=5,c=4,\gamma=256\),

\[
\boxed{J=20+80+4+2+1+10+96=213.}
\]

The incomparable order costs 308.

As a directional control, adding row \(020\) makes the reverse inference with \(a=c=0\) ambiguous. The verifier rejects it.

### C · Iterative composition on newly written paper

Print every binary word of length \(3\le n\le6\).

Require one answer glyph at \((n-1,n-1)\), equal to repeated adjacent exclusive-or reduction of the word to a singleton.

This gives 120 external questions.

Use relation \(R\) from B and directions \(E=(1,0)\), \(SE=(1,1)\).

The candidate procedure \(P\) is

```text
Walk(E, blank(2,0),
    [Infer R from (0,0),(1,0) into (1,1)],
    [])
```

The compulsory root \(C\) is

```text
Walk(SE, blank(2,1),
    [Call(P)],
    [])
```

For input `10110`, the successive rows are

```text
1 0 1 1 0
  1 1 0 1
    0 1 1
      1 0
        1
```

Only the final cell is required.

#### Correctness

Suppose the active word has length \(m\ge2\).

The inner traversal produces its \(m-1\) adjacent reductions, starting one position southeast. Each output lies on fresh paper.

The inner traversal restores its entry focus. The outer test checks whether the produced word contains a second glyph. If it does, the southeast advance selects its first glyph. Otherwise the singleton answer has been reached.

Induction on \(m\) proves correctness throughout the resource-feasible family.

#### Exact costs

For an inner word of length \(m\), let \(k=m-1\).

There are \(k\) inferences, activations and tests, and \(k-1\) movement pairs.

Thus

\[
T_P^{\rm body}(k)=14k-2,
\]

\[
W_P(k)=\frac{39k-2}{8}.
\]

For the root put

\[
q=n-1,\qquad N=\frac{n(n-1)}2.
\]

The \(q\) inner bodies contribute \(39N-2q\) eighth-units.

The outer activations, calls, tests and movements contribute

\[
q+q+9q+2(q-1)=13q-2
\]

eighth-units.

Hence

\[
\boxed{T_C(n)=1+14N+4q-2}
\]

and

\[
\boxed{W_C(n)=\frac{39N+11q-2}{8}.}
\]

The entry contributes an additional one unit of cold work.

Python obtained:

| Quantity | Value |
|---|---:|
| Original questions | 120 |
| Procedure invocations | 512 |
| Original visits | 3,824 |
| External ticks | 21,528 |
| Maximum footprint | 42 |
| Maximum occupied ink | 21 |
| Shared description length | 24 |
| Procedure patterns | 5 |
| Root patterns | 4 |
| \(B_P\) | 9 |
| \(B_C\) | 8 |
| Exported procedure strings | 5 |
| Exported procedure facts | 4 |

The largest procedure exercise has five inferences, so

\[
h_P=1+\frac{39(5)-2}{8}=\frac{201}{8}.
\]

The unprepared root peak is

\[
h_C(\varnothing)=\frac{323}{4}.
\]

Teaching \(P\) covers its demonstrated control, retrieval procedures and facts. Outer control and caller activations remain cold.

At \(n=6\), the inner body work totals \(575/8\). The outer work totals \(63/8\). Consequently,

\[
h_C(\{P\})
=1+\frac{63}{8}+\frac18\frac{575}{8}
=\frac{1143}{64}.
\]

Withdrawal increases the peak by

\[
\frac{323}{4}-\frac{1143}{64}
=\frac{4025}{64}.
\]

Choose

\[
H=500,\qquad c=24,\qquad\gamma=256.
\]

Then

\[
\begin{aligned}
J
&=24+21528+42+2+1+9+8\\
&\quad+256\left(\frac{201}{8}-24\right)\\
&=\boxed{21{,}902}.
\end{aligned}
\]

#### Controlled comparison

Keep the mathematical reduction and relation bindings fixed.

| Candidate | Root peak | Exact \(J\) |
|---|---:|---:|
| Inline, no teaching | \(641/8\) | 35,457 |
| Factored, no teaching | \(323/4\) | 36,131 |
| Inline, every inference entirely free | \(59/2\) | 22,497 |
| Factored, every inference entirely free | \(241/8\) | 23,171 |
| **Teach complete procedure \(P\)** | **\(1143/64\)** | **21,902** |

The free-inference rivals receive zero cold charge for every inference, including first encounters, without additional lessons or storage.

The hierarchical candidate still wins because it also teaches the recurring traversal and stopping work.

For the hierarchical candidate,

\[
J_{\rm hierarchy}=21614+\frac98\gamma.
\]

For the inline free-inference rival,

\[
J_{\rm free}=21089+\frac{11}{2}\gamma.
\]

The former wins precisely when

\[
525<\frac{35}{8}\gamma,
\]

or

\[
\boxed{\gamma>120.}
\]

The crossover changes with the breadth definition. It is an exact comparison of these candidates, with no claim of global optimality.

### D · Adversarial controls

Use the sites

\[
x=(0,0),\quad j=(1,0),\quad
z=(0,1),\quad s=(1,1).
\]

The default questions print \(x\in\{0,1\}\) and \(j=0\). The answer must equal \(x\) at \(z\).

Let \(Q=[\operatorname{Copy}(x,s)]\).

| Candidate | \(h_Q\) | Cold root | Prepared root | Exported \(Q\) patterns |
|---|---:|---:|---:|---:|
| 1. Dispensable scratch | \(9/4\) | \(29/8\) | \(29/8\) | 0 |
| 2. Scratch used only when \(x=0\) | \(9/4\) | \(39/8\) | \(39/8\) | 0 |
| 3. One repeated question | \(9/4\) | \(29/8\) | \(29/8\) | 0 |
| 4. Bypassable two-write invocation | \(7/2\) | \(19/4\) | \(19/4\) | 0 |
| 5. Variation confined to unread ink | \(9/4\) | \(29/8\) | \(29/8\) | 0 |
| 6. Genuine scratch dependency | \(9/4\) | \(23/4\) | \(149/32\) | 1 |
| 7. Dead observation attack | \(9/4\) | \(19/4\) | \(19/4\) | 0 |
| 8. Identical-arm observation attack | \(9/4\) | \(19/4\) | \(19/4\) | 0 |
| 9. Copy-and-compare attack | \(9/4\) | \(49/8\) | \(49/8\) | 0 |
| 10. Double-guarded identical-arm attack | \(9/4\) | \(47/8\) | \(47/8\) | 0 |
| 11. Recipient dead-code padding | \(7/2\) | \(7/2\) | \(7/2\) | 1 |
| 12. Recurrence borrowed from a caller | \(9/4\) | \(29/8\) | \(29/8\) | 0 |

The programs are as follows.

**1. Dispensable scratch**

```text
Call(Q)
Copy(x,z)
```

**2. Conditional scratch use**

```text
Call(Q)
If B(x) = B(j):
    Copy(s,z)
else:
    Copy(x,z)
```

The exact guard is a two-cell equality. Because \(j=0\), only the \(x=0\) question needs the scratch operation.

**3. Repeated question**

```text
Call(Q)
Copy(s,z)
```

Present the \(x=j=0\) sheet twice.

**4. Bypassable two-write invocation**

Let \(Q\) contain both `Copy(x,s)` and `Copy(x,z)`.

```text
Call(Q)
If blank(s):
    Copy(x,z)
else:
    []
```

Skipping either internal operation can cause failure. Skipping the invocation permits the fallback to solve the question. Enclosing necessity defeats the proposed transfer.

**5. Unread variation**

Use \(x=0\) on both sheets and \(j=0,1\) respectively.

```text
Call(Q)
Copy(s,z)
```

No observation of \(j\) supplies evidence.

**6. Genuine scratch dependency**

Use the two supported XOR rows in logical \((s,j,z)\) order, \(000\) and \(101\). Their canonical representation is \(000,011\) with binding \((j,s,z)\).

```text
Call(Q)
Infer from (j,s) into z
```

Both scratch invocations are essential. Their source values differ consequentially.

The prepared root peak is

\[
\frac{23}{4}-\frac78\frac54
=\frac{149}{32}.
\]

**7. Dead observation attack**

Use the two questions from control 5.

```text
If blank(j):
    []
else:
    []
Call(Q)
Copy(s,z)
```

The observation costs two description units and two ticks per exercise. Its bypass succeeds. Its owner is unmarked, and no recurrence is established.

**8. Identical-arm observation attack**

Again use the questions from control 5.

```text
If B(j) = 0:
    Call(Q)
else:
    Call(Q)
Copy(s,z)
```

Bypassing the conditional fails, so the observation is marked.

Substituting the other value of \(j\) selects the other invocation and still solves the question. The contrast test rejects the purported variation.

**9. Copy-and-compare attack**

Use the questions from control 5 and fresh scratch cell \(t=(2,0)\).

```text
Copy(j,t)
If B(j) = B(t):
    Call(Q)
else:
    []
Copy(s,z)
```

Both substitutions preserve equality. The call still supplies the answer.

**10. Double-guarded identical-arm attack**

Use the same two questions.

```text
If B(j) = 0:
    If B(j) = 0:
        Call(Q)
    else:
        []
else:
    Call(Q)
Copy(s,z)
```

The empty arm is unreachable under either initialization of \(j\). Python verified that controls 9 and 10 each export zero \(Q\) patterns and fail withdrawal. Their peaks remain \(49/8\) and \(47/8\), respectively.

**11. Recipient dead-code padding**

Two compulsory roots execute the same sequence on both binary inputs.

```text
Copy(x,s)
Copy(s,z)
```

The supplier \(Q\) must answer at \(z\), so both copies are essential and it exports the two-copy string. The recipient must answer only at \(s\). Its first copy is marked and its second is dispensable. The entire match fails the mark test, so even the first copy stays at full price.

**12. Recurrence borrowed from a caller**

Give compulsory root \(Q=[\operatorname{Copy}(x,s)]\) just the question \(x=j=0\), requiring \(s=x\). A second root solves both default questions with

```text
Call(Q)
Copy(s,z)
```

Both calls are essential, but their visits belong to the caller's exercises. With only one external execution in \(X_Q\), the copy cannot recur for \(Q\). It exports no pattern and the caller receives no discount.

Only control 6 establishes a strict prerequisite edge.

#### Diagnostic boundary controls

The verifier directly checked the following visit marks.

| Program | Original visits | Marks |
|---|---:|---|
| Required straight-line `Put` | 1 | ✓ |
| Stationary post-body stopping write | 2 | ✓ ✓ |
| Successful longer fallback | 2 | ✗ ✗ |

The third program is

```text
Put(1,z)
If blank(z):
    If blank((0,0)):
        []
    else:
        []
    Put(1,z)
else:
    []
```

The initial paper is blank. Bypassing the first write enters a longer successful branch. The write receives no evidence.

A zero-direction traversal with an empty body and a permanently false guard also failed its 20,000-tick allowance.

#### Single-case recipient

Let compulsory root \(U\) copy \(x\) to \(s\) on both binary inputs.

Let compulsory root \(V\) have one question and execute

```text
Call(U)
Copy(s,z)
```

Then

\[
h_U=\frac94,\qquad
h_V(\varnothing)=\frac{29}{8}.
\]

The marked recipient copy receives the exported procedure discount:

\[
h_V(\{U\})=
\frac{29}{8}-\frac78\frac54
=\boxed{\frac{81}{32}}.
\]

Withdrawal restores \(29/8\).

If \(V\) instead copies directly from \(x\) to \(z\) following the call, the invocation is dispensable. Its prepared peak remains \(29/8\), and withdrawal fails.

### E · Timed independent verification

Use the hierarchical program from C with sixteen length-twelve words given by the twelve-bit representations of

\[
251i,\qquad 0\le i<16.
\]

The verifier independently recomputes each answer by adjacent XOR reduction of the original input.

The parameters are

\[
\begin{aligned}
&H=500,\quad c=24,\quad \rho=1/8,\\
&b=t=p=s=e=\alpha=1,\quad\gamma=256.
\end{aligned}
\]

Use the common physical and description caps stated at the beginning of §5.

The verified order has one cover \(P\to C\).

| Verified quantity | Result |
|---|---:|
| Original questions | 16 |
| Replayed procedure exercises | 176 |
| Individual bypass diagnostics | 2,464 |
| Coordinate substitution diagnostics | 192 |
| External ticks | 15,472 |
| Maximum footprint | 156 |
| Maximum occupied ink | 78 |
| Description length | 24 |
| Root breadth | 5 |
| Procedure breadth | 15 |
| Exported procedure strings | 11 |
| Exported procedure facts | 4 |
| Procedure peak | \(435/8\) |
| Prepared root peak | \(117/2\) |
| Withdrawn root peak | \(2701/8\) |

Each of the twelve printed coordinates exhibits both bits across the sixteen executions. Repeated samples share one replay per alternative, giving \(16\cdot12=192\) diagnostics.

The two hinge terms together contribute

\[
256\left(
\frac{435}{8}-24+\frac{117}{2}-24
\right)=16608.
\]

Thus

\[
\begin{aligned}
J
&=24+15472+156+2+1+5+15+16608\\
&=\boxed{32{,}283}.
\end{aligned}
\]

#### Measurement

On CPython 3.11.0rc1, the same in-memory Python verifier checked D's two new controls and ran E once to warm up, followed by seven timed calls for E.

| Call | Milliseconds |
|---|---:|
| 1 | 229.63 |
| 2 | 231.55 |
| 3 | 231.85 |
| 4 | 231.49 |
| 5 | 229.83 |
| 6 | 229.87 |
| 7 | 231.96 |

**Median 231.49 ms.** Range 229.63–231.96 ms.

Each timed call recomputed the original executions, independent answers, invocation replays, bypass and coordinate diagnostics, recurrence, structural and fact coverage, withdrawal and exact rational score. For each structural match \([i,j)\), the verifier compared the prefix counts of unmarked positions at \(i\) and \(j\) in \(O(1)\) time. Only equal counts admitted the match.

These timings apply to the fixed program in E and exclude general grammar validation.

### F · Variable-width right-to-left traversal

Print a nonempty word on row zero, starting at the northwest corner. Require its copy in the answer row immediately below.

The input and answer occupy the public \(n\times2\) rectangle.

Consider the procedure

```text
Walk(E, not frame(E),
    [],
    [
        Walk(W, not frame(W),
            [Copy((0,0),(0,1))],
            [])
    ])
```

The outer traversal goes east until its next position lies outside the frame.

Its final body starts at the rightmost input glyph.

The inner traversal copies the input from right to left and returns to the rightmost glyph. The enclosing scope then returns to the northwest corner.

#### Correctness

For width \(n\), the outer traversal stops exactly at column \(n-1\).

The inner traversal processes columns \(n-1,n-2,\ldots,0\) once each. Each destination is blank when encountered.

The operation therefore copies every glyph exactly once and restores its original focus.

#### Necessity

Bypassing any outer iteration prevents execution of the final body.

Bypassing any inner iteration omits a nonempty required suffix. Bypassing a copy omits its required answer glyph.

Every visit is marked.

#### Exact cost

There are \(2n\) iterations, \(2n\) tests, \(n\) copies and \(4(n-1)\) movements.

Therefore

\[
\boxed{T(n)=13n-3}
\]

and

\[
\boxed{C(n)=1+\frac{34n-4}{8}.}
\]

The frame observations extend the footprint one column beyond each horizontal endpoint.

\[
P(n)=2(n+2),\qquad K(n)=2n.
\]

The description length is

\[
L=3+3+3=9.
\]

The verifier checked the formulas for every width from one through eight.

For the recurrence test, use exactly `11` and `111`.

The glyphs agree at every common input position. At coordinate \((2,0)\), frame membership differs.

Forcing the width-three execution to observe the shorter frame at the relevant eastward test ends its search early and leaves the last answer missing. The frame contrast is consequential.

| Quantity | Result |
|---|---:|
| Questions | 2 |
| Total visits | 15 |
| Total ticks | 59 |
| Maximum footprint | 10 |
| Maximum ink | 6 |
| Peak load | \(53/4\) |
| Breadth | 2 |
| Exported strings | 2 |
| \(J\) | 81 |

This procedure uses neither scratch marks nor intermediate conditional decisions.

### G · Cross-root transfer on unfamiliar intermediate paper

Use two compulsory roots \(U,V\) and the four-row XOR relation from B.

All inputs have width three.

Request \(U\) asks for the adjacent XOR word one position southeast of its printed word.

Its external inputs are

```text
000
111
011
100
```

Request \(V\) asks for the adjacent XOR word two rows below its printed input, shifted one position east.

Its external inputs are

```text
010
101
```

The intermediate row is ordinary blank paper.

Let \(U\) execute

```text
Walk(E, blank(2,0),
    [Infer R from (0,0),(1,0) into (1,1)],
    [])
```

Let \(V\) execute

```text
Walk(E, not frame(E),
    [Copy((0,0),(0,1))],
    [])

At(S,
    [Call(U)])
```

The actual strings presented to \(U\) inside \(V\) are `010` and `101`. Neither appears in \(U\)'s external exercise set.

The first traversal synthesizes the intermediate paper. No intermediate task or answer is supplied.

#### Correctness and evidence

The first traversal copies the three input glyphs into fresh paper.

The `At` computation places the focus at the beginning of that word. The invoked procedure computes the two adjacent reductions exactly as on its external exercises.

Every scratch glyph is needed by an inference. Both inferences and all traversal iterations are required. The invocation, scoped movement and final answer work are marked.

The structural pattern of the invoked \(U\) body agrees exactly with its exported pattern.

The four external inputs of \(U\) collectively practice all four canonical XOR rows.

#### Exact transfer

At width three the body of \(U\) has weight

\[
W_U=\frac{39(2)-2}{8}=\frac{19}{2}.
\]

It contains two support units and procedural work

\[
W_U^{\rm proc}=\frac{15}{2}.
\]

The external peak of \(U\) is

\[
h_U=1+\frac{19}{2}=\frac{21}{2}.
\]

The copying traversal in \(V\) has weight \(8\). The `At` movements and call activation contribute \(3/8\).

Hence

\[
h_V(\varnothing)
=1+8+\frac38+\frac{19}{2}
=\frac{151}{8}.
\]

Teaching \(U\) covers the entire invoked body, including its two practiced supports.

\[
\begin{aligned}
h_V(\{U\})
&=1+8+\frac38+\frac18\frac{19}{2}\\
&=\boxed{\frac{169}{16}}.
\end{aligned}
\]

Withdrawal increases the peak by

\[
\boxed{\frac{133}{16}}.
\]

| Quantity | Result |
|---|---:|
| Compulsory roots | 2 |
| Auxiliary lessons | 0 |
| Total external questions | 6 |
| Description length | 28 |
| External ticks | 212 |
| Maximum footprint | 12 |
| Maximum occupied ink | 8 |
| \(B_U\) | 5 |
| \(B_V\) | 3 |
| \(J\) with \(U\to V\) | 263 |

#### Adversarial fact-withholding control

Restrict \(U\)'s external questions to `000` and `111`.

Keep both \(V\) questions.

The root \(U\) now practices exactly the equal-input XOR rows. Every inference inside \(V\)'s invocation requires an unequal-input XOR row.

The four rows still have global original use across the two requests.

The procedure pattern recurs, but neither support required by \(V\) is exported by \(U\).

Thus

\[
\begin{aligned}
h_V(\{U\})
&=1+8+\frac38+
\frac18\frac{15}{2}+2\\
&=\boxed{\frac{197}{16}}.
\end{aligned}
\]

Withdrawal increases the peak by

\[
\boxed{\frac{105}{16}}.
\]

The verifier obtained \(L=28\), 158 external ticks, breadths \(3,3\), and \(J=207\).

This establishes the intended distinction quantitatively. Familiar procedure structure transfers to unfamiliar intermediate paper. Unfamiliar relational knowledge retains its full charge.

---

## 6. Independent polynomial verification

### 6.1 Scope of the guarantee

An arbitrary decidable final predicate may require superpolynomial computation.

A binary-encoded tick allowance may also permit exponentially long execution.

Two separate guarantees are available:

1. An execution-sensitive polynomial bound including the actual tick allowance and judgment cost.
2. Polynomial verification in encoded input size for polynomial-time judges and a fixed, unary-encoded or polynomially bounded tick allowance, with bounded relation arity.

The footprint and ink caps may be binary encoded in the second guarantee.

### 6.2 Verification algorithm

Given the public problem and a candidate consisting of source, relation tables, selected lessons and proposed order:

1. Validate the syntax, offsets, relation arities, canonical tables, bindings, description, call acyclicity and order vocabulary.
2. Intern structural body identities bottom-up over the stored call DAG.
3. Execute each original external question, checking every physical cap, support and final predicate.
4. Record visit ownership, observations, original row use and dynamic invocation intervals.
5. At each selected invocation, independently execute its body from the current physical state with a fresh exercise entry. Compare its complete body execution with the original interval.
6. Check global original use of every stored relation row.
7. Run one transition-disable diagnostic per original visit.
8. Compute enclosing marks.
9. Run the qualifying coordinate substitutions and derive recurrence.
10. Construct structural patterns, fact sets, breadth and exports.
11. Match exported patterns and facts against marked recipient work.
12. Check the strict order, optional-lesson reachability, covers, peaks and every withdrawal.
13. Recompute the exact objective.

No supplied execution trace, support claim, export set, coverage claim or score is authoritative.

#### Sparse physical state

Represent paper by a dictionary of occupied coordinates. Missing entries denote blank.

Maintain the footprint using four extrema. Compute its area by exact integer arithmetic. A frame observation uses coordinate comparisons.

Neither frame area nor footprint area requires materializing a rectangle.

For each original execution maintain a mutation log and the current focus, footprint and resource state.

At a selected call, execute the independent lesson replay from the current state. Restore the logged mutations and saved physical state before resuming the original execution.

Equivalently, a persistent sparse dictionary can share the pre-call state.

For diagnostics, start from the original sparse prompt and undo working mutations between replays.

These operations require storage proportional to represented and touched locations. There is no array indexed by \(P_{\max}\).

### 6.3 Complexity

Let:

- \(d\) be the encoded source and table size.
- \(m\) be the number of external occurrences.
- \(N\) be total original visits.
- \(T=T_{\max}\).
- \(A\) bound the encoded sparse initial question size.
- \(g\) bound one final judgment.
- \(v,e\) count selected vertices and covers.
- \(S\) count exercise positions and entries, including independent lesson executions.
- \(a_G=|G|+1\).

For fixed local arity and window,

\[
N\le mT,
\qquad
S=O(m+(v+1)mT).
\]

The second inequality follows because an original event can belong to at most \(v\) selected invocation intervals.

#### Execution and diagnostics

There are \(N\) transition-disable diagnostics.

Run at most one replay per distinct \((\text{execution},\text{kind},z,\text{alternative value})\), using only alternatives witnessed by marked observations of the same kind at \(z\). Each execution samples at most \(T\) distinct kind-coordinate pairs. Each pair has at most \(a_G-1\) alternative glyphs or one alternative frame bit, giving \(O(a_GmT)\) substitution diagnostics.

Each replay consumes at most \(T\) ticks and one final judgment.

With sparse balanced dictionaries, a board operation requires \(O(\log(A+T+1))\) comparisons.

A disabled transition's static path and enclosing traversal geometry can be compared in \(O(d)\) word operations. Write-once paper permits equality to the target paper to be recognized by the absence of intervening ink additions.

A conservative execution bound is

\[
O\left(
mA+
\bigl(S+(N+a_GmT)T\bigr)
\bigl(d+\log(A+T+1)\bigr)
+(m+N+a_GmT)g
\right).
\]

The original sparse input can be reused across diagnostics. Incremental invocation replay incurs the work of the selected intervals, without independently reconstructing the entire preceding execution for every call.

#### Evidence and matching

Intern static instruction paths as calls execute. Never construct the full expanded source.

For each original execution summarize its marked observations together with which substituted values produce failure.

Pairwise comparisons of recorded exercise evidence and observation summaries give a conservative polynomial bound. A direct implementation may use

\[
O(a_GS^3)
\]

for recurrence, by comparing pairs of marked sites and scanning their associated external observation evidence.

Structural pattern and fact comparison can be performed in \(O(S^2)\) using interned identities.

For each exported string and target exercise, linear prefix matching finds every contiguous occurrence, including overlap. Summing pattern and target lengths across all such pairs costs \(O(S^2)\).

For each supplier and target, accumulate matches in a difference array. Before updating the difference array, check each linear pattern match \([i,j)\) in \(O(1)\) using a prefix sum of unmarked positions in the recipient exercise, accepting only if the two endpoint sums agree. For every accepted interval \([i,j)\), add one at \(i\) and subtract one at \(j\). One prefix scan identifies positions with positive coverage, counting overlapping matches from that supplier only once. Each match costs constant time and each scan is linear in the target length, preserving the \(O(S^2)\) bound. Track distinct suppliers and sole-supplier identity per work unit. Only uniquely supplied units return to full price under withdrawal.

Boolean order validation and cover extraction take \(O(v^3)\). Coverage and withdrawal recomputation take \(O((v+e)S)\) with supplier counts.

One conservative overall word-operation bound is therefore

\[
\boxed{
\begin{aligned}
O\Big(&d^2+mA\\
&+\bigl(S+(N+a_GmT)T\bigr)
   \bigl(d+\log(A+T+1)\bigr)\\
&+(m+N+a_GmT)g\\
&+a_GS^3+v^3+(v+e)S
\Big).
\end{aligned}
}
\]

Canonical column processing has an additional factor bounded by \(k!\) for fixed maximum arity.

Coordinate and cap comparisons use integers of polynomial bit length in the input and \(\log(T+1)\). Rational arithmetic uses polynomially many bits because the base tariff uses eighths and the remaining rational prices have explicitly encoded numerators and denominators.

In particular, there is no multiplicative \(P_{\max}\) or \(K_{\max}\) allocation or reconstruction term.

For polynomially bounded \(T\), polynomial-time judgments, explicitly represented finite vocabulary and bounded arity, verification is polynomial in the encoded input size even with binary-encoded footprint and occupied-ink allowances.

This result concerns verification of a supplied candidate. It provides no polynomial synthesis guarantee.

---

## 7. Construction and synthesis boundary

### 7.1 Structural synthesis

When a copy's source and destination are fixed, its action is determined on every glyph.

For a window of \(w\) sites there are at most

\[
w(w-1)
\]

directed copy choices.

Equality and blank tests similarly have structural semantics across all glyphs.

Alphabet size enters the search directly for literal constants and relational knowledge.

Witness A establishes sparse identification within one explicit candidate family.

### 7.2 Relational synthesis

When an inference encounters an unsupported projection, branch over the possible destination values and insert the corresponding candidate row.

Each chosen row must remain consistent with all previously required unique projections in every direction.

Every feasible final row has a first original external use. Following those first uses preserves an enumeration path to every feasible relation, provided alternative bindings and canonical column symmetries are retained.

Any growth of a table requires repricing earlier retrievals and recomputing diagnostic evidence with the final table.

### 7.3 Synthesized intermediate state

A procedure may create an intermediate glyph and subsequently observe it or use it as a relational operand.

The search includes the placement, vocabulary and transition rules of such state.

A simultaneous permutation of unused intermediate glyph names preserves behavior where the external notation and predicates are invariant under that permutation.

An input alphabet of size \(g\) and \(q\) genuinely independent latent states can still require \(gq\) transition facts. Structural compression is justified when the selected program actually realizes it.

### 7.4 Compositional procedure discovery

Every successful procedure has interface

\[
(B,p)\longmapsto(B',p).
\]

This permits prospective procedures to be evaluated at synthesized intermediate locations, including inside traversals along the same axis.

Calls share stored code.

Teaching a procedure can additionally discount demonstrated structural work and separately demonstrated facts.

The exercise distribution of an auxiliary procedure arises from actual invocations. The exercise distribution of a compulsory root remains its own public questions.

Witness G establishes that this distinction permits a compulsory task to prepare another compulsory task through a calculation on new intermediate paper.

### 7.5 Finite exact construction

Fix the finite modeling vocabulary and resource bounds.

Normalize definition names and canonicalize relations.

There are then finitely many candidate stored programs, tables, consistent bindings, lesson subsets and strict partial orders.

For each candidate apply the independent verifier. Retain the feasible candidate minimizing \(J\).

**Construction theorem.** For every input in this bounded class with decidable final predicates, exhaustive enumeration terminates and returns a minimum-cost feasible mastery DAG or establishes infeasibility within the class.

**Proof.** The bounded description and vocabulary imply finitely many normalized syntactic candidates. The remaining choices are finite. Each verification terminates by the execution bounds and decidable judgments. Comparing the exact objective across the feasible finite set establishes the claim. \(\square\)

This provides the exact mathematical construction. Practical synthesis still requires discovering useful programs without exploring most of the finite space.

---

## 8. Scope and remaining objections

**Observational ambiguity.** Different programs may agree on every supplied question and disagree outside that set. Sparse identification requires an explicit hypothesis class or an independent generalization argument.

**Procedural breadth.** The model treats copying arbitrary glyphs as one structural operation while distinguishing realized control paths and traversal lengths. This is a substantive mastery assumption.

**Fact dependence.** Exact canonical facts require demonstrated retrieval. The model does not infer a domain's mathematical laws merely from its symbol names.

**Operational necessity.** Disabling a transition at an unchanged computational state tests whether that capability is required by the selected computation. A different algorithm might avoid it completely.

**Consequential artificial routing.** The recurrence test rejects unread variation, bypassable observations and observations whose substitution leaves success unchanged. A synthesized program can nevertheless make artificial distinctions consequential. The criterion cannot establish pedagogical intent.

**Write-once paper.** Evolving computational state must be expressed through fresh ink or movement. Arbitrary in-place modification lies outside the class.

**Price dependence.** The hierarchy in C becomes preferable to the specified generous rival above a particular price threshold. Other tariffs may select different curricula.

**Synthesis performance.** The hierarchical witnesses establish representability, verified costs and transfer. They do not establish efficient discovery of those procedures from sparse public questions.

---

## Recommendation

Advance **scoped paper procedures with separate procedural and factual mastery** as the I9 Rev 4 candidate for I10.

The strongest result is G. An established compulsory calculation can prepare a different public task through an actual invocation on unfamiliar intermediate paper. Its structural work receives relief, and each unfamiliar fact retains its full cognitive charge.

That distinction gives the proposed mastery DAG a concrete mathematical interpretation grounded in the work performed by the selected procedures.
