**Settled H1 baseline (Rev 3, audited by orchestrator & fresh adversarial reviewer)**

# H1. A bounded network of local relations

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.
>
> The model of a skill in this note is a source for the one now being restored. [What is being replaced, and why](../../../results/ink-cognitive-control.md#this-model-is-being-replaced).

A skill receives wires. A caller can supply information after activation, and several callers can learn from one wire. Only local boxes propagate. Even a uniquely soluble network can stall.

## 1. Inscriptions and programs

Fix a [C1](C1-semantic-relational-input.md) inscription signature before learning. The public medium supplies ordered entries, occurrence labels and up to six named link slots. Occurrences are opaque. No parsing, inverse links or semantic sharing are implicit. Answers are finite typed terms with permitted public leaves. Emit their full unfolding in field order, paying again for repeated occurrences.

### Syntax

```
library ::= decl* table* def+ entry
decl    ::= E "=" enum "(" atoms ")" | U "=" tree "(" variants ")"
variants::= variant ("|" variant)*
variant ::= K "(" sorts ")"
table   ::= F "(" sorts ")" "=" row+
row     ::= "(" atoms ")"
def     ::= R "(" sorts ")" "=" clause+
clause  ::= "[" guard "]" "{" box* "}"
guard   ::= true | tag(x)=K | x=a | same(x,y) | different(x,y) | else
box     ::= x=y | x=a | K(x;xs) | label(x,y) | link[j](x,y)
          | identity(x,y,z) | F(xs) | R(xs) | split R(xs;z)
entry   ::= R
```

Lists are ordered and comma separated, possibly empty subject to formation. A definition binds its formal wires by position. Each activation gives its selected clause fresh existential locals. The four sort kinds are

* **Ref**, the public occurrences plus a distinguished absent reference,
* **Label**, the public label alphabet including the absence label, possibly larger than ten,
* **enum**, a private ordered alphabet of one to ten atoms, including a fixed Boolean type with false and true available as a predefined enum,
* **tree**, a productive free datatype of finite constructor terms over declared or predefined sorts. For example `List = tree(nil() | cons(E,List))`. Write nil for nil(). Only enums and Label have atoms.

Use one sort per wire, uniquely recoverable under the encoding in §4. Check productivity by iterating from inhabited leaves and nullary constructors until stable. Require all sorts inhabited. With $\Gamma$ the wire typing, the following rows give necessary and sufficient local judgements.

| Box | Required sorts and declarations |
|---|---|
| $x=y$ | $\Gamma(x)=\Gamma(y)$ |
| $x=a$ | atom $a$ of $\Gamma(x)$ |
| $K(x;\vec y)$ | $K:\Gamma(\vec y)\to\Gamma(x)$ in the tree declaration |
| label, link, identity | respectively (Ref,Label), (Ref,Ref) with declared slot, (Ref,Ref,Bool) |
| $F(\vec x),R(\vec x)$ | exact declared vector, table columns exclusively enums |
| $\mathrm{split}\ R(\vec x;z)$ | $R:(\Gamma(\vec x),E)$ for an enum $E$, $\Gamma(z)=\mathrm{Bool}$, $R$ strictly lower in stratum |

Every definition uses exactly one of these partitions on **the same ordered formal operands in every arm**.

1. Sole true, with no operands.
2. Distinct atoms of one atom sort or distinct constructor tags of one tree sort. Cover the sort explicitly or finish a nonempty proper selection with one else. It means $\bigwedge_i x\ne a_i$ or $\bigwedge_i \operatorname{tag}(x)\ne K_i$.
3. Same and different on two references, testing occurrence identity.

All guards wait for **every** operand, including singleton and else tests. Ordinary calls go weakly downward in strata. Infer strata by longest split count on dependency paths, rejecting cycles containing splits and depths above two. The graph of ordinary calls from unconditional definitions must be acyclic. This does not imply termination. Entry has the public entry vector followed by one answer wire.

Limit each box and definition head to eight ports including constructor root or split result, each clause to 32 wires including formals and 16 boxes, each definition to ten arms. Tables have one to five columns and one to 200 distinct rows each, with total table volume governed by the library budget $L$. A label case can therefore distinguish nine named digits and use else for the tenth **on a proven digit input**. No label can index a table directly.

### Display conventions

Flatten terms onto fresh wires in written dependency order. A result in final position can be wired directly. Literal arguments require literal boxes. Open a record once per arm with a constructor box. A nested case introduces a definition on its free wires and result, called alongside its discriminant producer. Only the selected body is installed. List patterns use tag then projection, raw patterns use explicit label and slot reads. Factor long bodies at named intermediate results.

## 2. Paid small steps

For a fixed prompt $p$ and library $\Lambda$ use

$$
s=(p,\Lambda,D_0,\ldots,D_d,H,\sigma,m,t),\qquad
D=(C,B,I,Q,q,o,\chi).
$$

$C$ contains flat cells $\bot<v<\top$ with distinct ground values incomparable. Join unequal values to $\top$. $B$ stores live box identities, ordered ports and incidence handles, $I$ the inverse lists, $Q$ the FIFO, $q$ each box's queued bit, $o$ pinned interface cells and $\chi$ a permanent frame clash flag. $H$ is the shared immutable tree heap with mutable reference counts. $\sigma$ stacks (owner frame and box, current enum index, unresolved bit). $m$ contains attention, operation phase, output, cursors, allocator and paper stacks. $t$ counts ticks. Initially pin root entries and answer, bind entries, leave answer unknown and install just entry. Child frames start with $o=\varnothing$. Every frame starts unclashed.

Run only the deepest frame. A dequeue and its local work commit before any further dispatch. Meter intermediate actions individually, with the logical state read at the preceding boundary until commit. No rollback copy is needed since exhaustion aborts the entire run. In priority order handle exhaustion, clash, a nonempty FIFO, then quiescence.

**1. Install and wake.** Allocate used locals at first occurrence. Append each box to each distinct operand's inverse list once, in insertion order, then enqueue. Pop the head and clear its bit. For each strict refinement in port order walk that cell's list in order. Test each bit and append each unqueued retained neighbor, including the firing box if retained. Process repeated destinations sequentially by join. Pin operands through substitution and commit. Determine retirement before waking, skipping the retiring box. Unlink retired boxes from both lists and queue, including any pending occurrence. Sleep means stay linked without a new enqueue except through refinement. Set $\chi$ on any $\top$ or failed constraint, even without a result port. On the first conflict in port order stop the operation, charge work already performed including the dispatch fee, release temporary pins and scratch, and leave the firing box linked for frame disposal. Do not wake on top. Clash survives all cell reclamation.

Release isolated unpinned cells. Each owning cell, node field and temporary owning handle contributes one count to its tree root. Acquire before dropping the source. On decrement to zero push (node, next field) on paper. Advance the top cursor before decrementing each tree child, pushing again on zero. Free and pop after the last field. Dropping a frame walks its boxes, pins and cells with the same accounting. No implicit recursive stack.

**2. Calls.** Sleep if any guard operand is unknown. Otherwise scan in order and replace the call by the unique selected body, substituting actual wires and preserving aliases. Hold the boundary through installation. Exhaustiveness guarantees selection. Positive recursion uses no return stack.

**3. Elementary transitions.** Each enabled row retires on success. Sleep otherwise if the enabling information is missing.

| Box | Enabling information and action |
|---|---|
| literal | merge its atom |
| equality | copy either known side to the other, checking both if known |
| constructor | known root takes priority, check tag and merge fields, else build if all fields known, including arity zero |
| public read | ground source, merge label or indicated link |
| identity | both sources ground, merge their Boolean identity |

A wrong constructor tag clashes. Tree comparison walks paired fields in order with a paid stack of node pairs and next indices, comparing opaque leaves by identity. Every unused slot yields absent. Every link on absent yields absent, its label is the absence label, and identity(absent,absent) is true. Exactly one absent gives false. Undeclared slots are formation errors.

**4. Tables.** Scan all rows, filtering by known ports and repeated-wire equalities. Store the first survivor and disagreement bits on paper. Empty support clashes. Otherwise merge every unanimous column and retire iff all ports are then ground. A partial refinement can wake the table again.

**5. Scoped finite split.** Sleep until $\vec x$ is ground. The result may already be bound. Freeze the owner with its dequeued box linked, set unresolved to zero and start at the first atom. For each $a_i$ install just $R(\vec x,a_i)$ on fresh ground child cells (one fresh cell per port), copying immutable values. No parent wire is addressable. Use the following returns, releasing the child first.

| Child boundary | Owner action |
|---|---|
| $\chi=1$ | discard this arm and advance |
| clear, empty queue and no boxes | finish with true immediately |
| clear, empty queue and live boxes | set unresolved and advance |
| clear with work | continue child execution |

Advance pushes the next child if any. At the end finish with false iff unresolved is clear. Otherwise pop the suspension and sleep the owner box without merging. Its ground context cannot change consistently. A later result refinement may wake it again. Finish pops the suspension, merges the Boolean and retires, clashing the owner on disagreement. Nested splits use the same rule. No exhaustion, including during release, is a child return.

**6. Root stop.** Root clash reports inconsistency. With empty queue require zero live boxes and a ground answer, then emit, otherwise report stuck. Any action that would exceed a cap, including emission, aborts without a certificate. Ill-formed libraries and structurally malformed records (invalid label codes or dangling addresses only, never semantic format or promise failures) are outside the transition system and rejected before entry. Absence is ordinary data.

## 3. Preservation and the firewall

Interpret elementary boxes by their graphs. Within each stratum take the simultaneous least fixed point of the positive guarded existential clause equations. Lower strata are fixed, so unfolding is valid even for divergent code. Split denotes

$$
z\ \longleftrightarrow\ \bigvee_{a\in E}R(\vec x,a).
$$

Conjoin bindings and live relations in a frame, taking unknown as unrestricted and clash as false. Existentially hide all cells except $o$. In a suspended split substitute the active child's closed formula for its disjunct, retain the original disjuncts for unresolved and untried arms and treat proved clashes as false. Equivalently retain the original disjunct for **every** earlier arm, since a proved clash is already false. This makes the formula a function of state without storing arm history. Evaluate from deepest frame outward. Write $G_s$ for the exact projected root relation at the fixed inputs.

Let $\widehat G_s$ project just root bindings and root clash, ignoring boxes. For answer spellings $S$ put
$$
M_p(S)=\{(w,u):w\in W_p,\ \exists r\in S,\ \llbracket r\rrbracket_w
\text{ is defined and equals }u\}.
$$
Set $\gamma(s)=M_p(G_s)$ and $\hat\gamma(s)=M_p(\widehat G_s)$. Let $\Omega$ be the true C1 answers by realization.

**Preservation theorem.** At every committed step
$$
G_{s'}=G_s,\qquad
\Omega\cap\gamma(s')=\Omega\cap\gamma(s),\qquad
\gamma(s')\subseteq\hat\gamma(s')\subseteq\hat\gamma(s).
$$
Queue operations impose no equations. Selection uses forced guards and fresh expansion is existential substitution. Each merge is entailed, each retired constraint follows from remaining bindings and each clash proves emptiness. Table unanimity holds in every supporting tuple. Isolated consistent bindings project to true by inhabitation. Root interface cells remain pinned and only refine, proving the last inclusions. The same store argument holds locally for retained cells during a frame's lifetime.

For split the finite disjunction covers every possible witness to truth. Each private frame initially denotes exactly its arm. By induction a clash proves false and a clear empty conjunction with consistent bindings proves true, since no child interface remains. Thus one success settles existence even after stalls, while false requires every arm refuted. Restoring an unresolved disjunct changes nothing by the same induction. With unresolved arms and no success the intact split still imposes its exact relation. These substitutions preserve both polarities, including a prebound false result. Discarding child stores never exports a binding. An abort supplies no inference.

**Admission is separate.** A library can faithfully propagate a false arithmetic table. Prove offline that the entry relation is inhabited and every generated spelling meets the format and C1 answer condition simultaneously in all realizations, then prove successful bounded execution on every admitted prompt. A witness policy may select a single construction. Preservation concerns that policy's represented answers, with no claim to enumerate all geometric witnesses. Exhaustive tasks require a proof about the entire emitted list.

**Runtime Firewall Theorem.** With fixed library, caps and raw prompt, changing any hidden meanings, promises, verdicts or verifier data leaves the trace including costs and failure unchanged. Pair allocated internal handles (cells, boxes, tree nodes) in allocation order. Initially only public entries are bound. Every rule above consults paired local fields, syntax, identity, queue order and counters alone. It chooses corresponding actions and extends the pairing, proving the assertion by induction even outside the slice. Admission also requires C1's independent two-way provenance check on subject, presentation including layout, and response conditions. A supplied carry, factor hint or selected redex changes the public structure. Answer-dependent ordering violates fixed rendering. Noninterference alone cannot detect either.

## 4. One profile and its limits

Fix for all witnesses, per library and prompt,
$$
(A,P,T,L)=(8,\ 262144\ \text{64-bit fields},\ 2^{31}\ \text{ticks},\ 32768\ \text{bits}).
$$
These are feasibility parameters. No human calibration is claimed.

### Attention, live space and clock

Reserve one attention item per suspended scope. Six items suffice for a box cursor, row cursor, column cursor, two values and a flag. Each item holds one symbol, bit, index, counter or opaque handle. Stream one comparison at a time, spilling saved positions, substitutions, partial rows and traversal frames onto paper.

Count peak simultaneously allocated fields, including raw input, output, transient allocations and all bookkeeping. For a concrete allocator use identical four-field blocks with one link and three payload fields, a single free head and a fresh cursor. Chain blocks of a record, linking vacancies through their own link. Return blocks immediately. Charge fresh and reused blocks alike. A record address and a slot offset suffice for access by following the chain. Use doubly linked queues and incidence lists. The following layouts include rounding.

| Record | Payload | Fields |
|---|---|---|
| cell | value or bottom/top, incidence head and tail, pin count, two frame links | 8 |
| box | opcode, auxiliary, queued bit, two queue and two frame links, arity | 12 |
| port | cell, owner, previous and next incidence, next port, index | 8 |
| node | tag, count, up to seven child values | at most 12 |
| traversal frame | two addresses and cursor | 4 |

Use the spare box payload for first port. Skip alias incidences on duplicate ports, retaining the cell pointer. Flat values occupy one tagged field. A node's fields are inline. Raw records use up to 12 fields including links. Frame headers, suspensions and operation scratch also use blocks.

Use this additive **abstract tariff** in ticks. Rows price fixed local sequences, including their reads, writes, cursor steps, comparisons and branches. No timing depends on host optimizations. Let $r$ be box arity. Repeat costs even on failed checks.

| Event | Ticks |
|---|---:|
| install with substitution, ports, initial queue append | $20+16r$ |
| retire with queue and incidence unlink | $16+12r$ |
| allocate or reclaim a cell or tree node including count maintenance | $12+4f$ for $f$ value slots (one for a cell) |
| dequeue, dispatch, inspect ports and perform local merges or sleep | $16+8r$ |
| compare two port identities during alias detection, once per pair at installation | 2 |
| visit inverse incidence, bit test and conditional enqueue | 12 |
| inspect guard including operand tests | 8 |
| public slot, label or identity observation | 4 |
| table row including per-column tests and support update | $4+16r$ |
| split push or return including bookkeeping | $32+8r$ using owner arity |
| walk one compared, released or emitted value occurrence including stack work | 24 |

Read all guards through selection, all table columns per row, caching each port's first equal position at installation (use the duplicate's owner slot with a distinguished index encoding). Visit each distinct incidence only once per strict refinement. Charge node release visits per outgoing field, comparison visits per pair, emission per occurrence including writing. Frame destruction pays ordinary reclamation and unlink fees. Initial entry cells pay as usual. The profile prices bounded local operations as units, including allocator actions inside them. Programs have no access to those operations separately.

### Byte layout

Use predefined sort numbers 0, 1, 2 for Ref, Label and Bool (false before true), then private sorts (`nSort` counts private sorts, `0..252`). Use one-byte unsigned counts and indices starting at zero, separate namespaces, and at most 255 objects per counted namespace including predefined objects. Public codes are fixed. Private names are ordinal positions. Encode in this order.

```
header        nSort nTable nDef entry
sort          enumKind cardinality
            | treeKind nVariants (arity sort[arity])*
directory     offset16[nTable+nDef]                 little endian, absolute bytes
table         arity sort[arity] nRows packedRows
definition    arity sort[arity] nArms arm*
arm           guardKind operand1 operand2 atomOrTag nBoxes packedBoxes
box           opcode:8 auxiliary:8 wire:5 repeated for its r ports (wire only)
```

Constructor numbers are global across all tree sorts in declaration and variant order, at most 255 total. A guard occupies four bytes, an arm header **five**. Number sort kinds (enum, tree), guards and boxes from zero in displayed order. Auxiliary is literal, constructor, slot, table or definition index as applicable. Infer port count from opcode and signature. Pack each arm's boxes together, each table's rows together, low bits first with zero end padding. Use four bits per row entry. Unused bytes are zero. For guards encode the tested wire first, the second wire only for identity tests, and the literal or global tag only for atom or tag tests. Else inherits the preceding discriminant and has zero payload. Use local numbering by first occurrence after formals. Infer local sorts by signature matching and equality propagation, rejecting any ambiguous component (a literal ordinal alone needs a typed anchor). Set indices by stored order, reject inconsistent offsets, unused trailing data and ill-typed references. Charge every byte. No other annotations or executable data are available.

### Capacity audit

One relation table has at most 200 tuples and cannot inspect a word or graph. A single case dispatch inspects at most two handles or one tag or atom, and installs at most sixteen boxes. A distributed decoder pays for all code, data, reads and activations. For ascending divisor lists through 100, a literal one-row-per-item suffix representation needs
$\sum_{d=1}^{100}\lfloor100/d\rfloor=482$ rows since distinct last items preclude any shared nonempty suffix—exceeding a single table's 200-row limit and requiring multiple tables plus dispatch code. This rules out a single-table suffix representation only. Two five-column tables keyed by tens and units (00 denotes 100) can cache the entire factorization in 200 rows (500 bytes). Store exponents of 2, 3, 5 in one, the exponent of 7 and two decimal digits of the residual in the other, using 1 for an empty residual. Two factors at least 11 would exceed 100. Each exponent fits a digit. Reconstructing lists costs additional code. Even one four-column table (hundreds, tens, units, verdict) caches primality on 0 through 100 in 101 rows or 202 row bytes after Read. The single batch also permits a literal prime list. Universal exclusion of whole-task lookup on small slices is therefore false under this profile. No exclusion of compressed memorization of this fixed slice follows from $L$. Freeze candidates before independent transfer tests, e.g. unseen bounds and two-digit to three-digit inputs. Report transfer separately from in-slice fit.

There are at most $\sum_{i=0}^{4096}256^i<2^{32769}$ images. Hence at least $2^m-\sum_{i=0}^{4096}256^i$ independent Boolean assignments are unavailable for $m\ge32769$ distinct prompts. Ordered pairs of canonical numbers through 999 give $10^6$ prompts. Twelve serial unary spiders already give $8^{12}$ distinct displayed graphs, even keeping the second diagram fixed in a decision pair. These bounds exclude arbitrary truth vectors and literal uncompressed one-bit-per-prompt stores. They give no lower bound on the description of any particular structured truth function. Across unbounded widths no finite explicit list covers every input, and fixed paper cannot even hold every inscription. Transfer at larger finite bounds still needs a checked resource claim.

## 5. Witness networks

Use one arithmetic library for the number tasks. Names for constants below mean literal constructor expressions. All ranges in table definitions are **offline row enumerations**. No execution rule interprets a digit.

### Decimal columns

Store once the 200 rows $C(a,b,c,s,e)$ with $a,b,s$ digits, $c,e$ bits and $a+b+c=s+10e$. Write $C$ for CarryAdd. Use a triple constructor $D$ in units-first order. Here is the entire block relation.

```
Add(A,B,S,c,f) =
  D(A;a,b,d) D(B;x,y,z) D(S;r,s,t)
  C(a,x,c,r,i) C(b,y,i,s,j) C(d,z,j,t,f)
```

Read from the **first**, most significant occurrence by successor only. Here Abs tests the absence label, and Digit reads a label then uses nine explicit digit arms and else for 9. Abs and Digit each factor into a read and a guarded consumer. The format guarantees one to three digit occurrences.

```
Read(x,A) = Digit(x,a) link[next](x,y) AfterOne(Abs(y),a,y,A)
AfterOne(true,a,y,A) = A=D(a,0,0)
AfterOne(false,a,y,A) = Digit(y,b) link[next](y,z) AfterTwo(Abs(z),a,b,z,A)
AfterTwo(true,a,b,z,A) = A=D(b,a,0)
AfterTwo(false,a,b,z,A) = Digit(z,c) A=D(c,b,a)
```

Thus 7, 07 and 007 all build the same block. Print a block by testing hundreds then tens for zero, retaining units. For two blocks suppress the high block if zero, otherwise print it canonically followed by all three low digits. These finite cases construct the displayed word one symbol at a time.

With input and terminal carries zero the first two tables on 047 and 058 force $(r,i)=(5,1)$ then $(s,j)=(0,1)$, waking the next column each time. The last forces $(t,f)=(1,0)$ and the sum constructor builds 105. With 047 and 105 grounded the **same boxes** force $(x,i)=(8,1)$, $(y,j)=(5,1)$ and $(z,f)=(0,0)$. The second constructor builds 058. Both missing-addend and subtraction prompts wire those same givens to the same ports. In general each known addend, carry and sum digit determines the other digit uniquely modulo ten, then the carry. Summing weighted equations cancels internal carries. Forward sums use the free terminal bit as a high digit.

For comparison store ten rows $N(a,9-a)$. Apply $N$ to each field to build $\bar b$. Then `Add(a,bar(b),r,1,g)` returns $g=[a\ge b]$ and the modular difference $r$. Write this network as $M(a,b,r,g)$. With $O=000,I=001$, use the following guarded equations. A case on a computed bit always factors into an unconditional producer and a guarded consumer.

```
QR(n,d,q,r) = Divide(n,d,O,q,r)
Divide(n,d,v,q,r) = M(n,d,u,g) Qcase(g,u,n,d,v,q,r)
Qcase(0,u,n,d,v,q,r) = q=v r=n
Qcase(1,u,n,d,v,q,r) = Divide(u,d,inc(v),q,r)
Mul(a,b,l,h) = Times(a,b,O,O,l,h)
Times(a,b,v,w,l,h) = M(b,I,u,g) Product(g,a,u,v,w,l,h)
Product(0,a,u,v,w,l,h) = l=v h=w
Product(1,a,u,v,w,l,h) = Add(v,a,x,0,c) Add(w,O,y,c,0) Times(a,u,x,y,l,h)
```

Guard the Divide step on the tag of v and Times on the tag of w, projecting neither. For Times also wait for x (the next low accumulator) via a tag-guarded forwarding call before the next Times. This prevents a backlog of pending additions. Each continuation writes directly to the original result wires.

For $0\le n,a,b\le999$, $1\le d\le999$, each recursive descent subtracts a positive amount. Induction gives $n=dq+r$, $0\le r<d$ and $1000h+l=ab<10^6$. Thus $12\cdot13=156$ and $157$ divided by $12$ gives $(13,1)$. This deliberately simple multiplication pays for every addition.

### Trial and grid

Use `Zero(r)` testing three digits successively, and `inc(d)` given by `Add(d,I,e,0,0)`. Lists below use nil and cons. `keep` either conses or returns the tail by a bit case.

```
Trials(n,d) = case M(n,d).g of
  0 : []
  1 : case Zero(QR(n,d).r) of
    false : Trials(n,inc(d))
    true  : cons(d,Trials(n,inc(d)))
Prime(n) = case M(n,002).g of
  0 : no
  1 : exactlyTwo(Trials(n,I))
Grid(i,h) = case M(h,i).g of
  0 : []
  1 : cons(pair(i,0),Grid(inc(i),h))
Strike([],p,k) = []
Strike(pair(i,m)::xs,p,k) = case Zero(M(i,k).r) of
  0 : pair(i,m)::Strike(xs,p,k)
  1 : pair(i,1)::Strike(xs,p,Add(k,p).sum)
Sieve(xs,p,h) = case M(h,Mul(p,p).low).g of
  0 : survivors(xs)
  1 : Sieve(Strike(xs,p,Add(p,p).sum),inc(p),h)
```

Use 0 and 1 for false and true on Boolean wires. Here `Add.sum` fixes both exterior carries to zero. `exactlyTwo` tests cons, cons, nil, failing on any mismatch. `survivors` on nil returns nil and on a pair cons uses `keep` on the zero mark and recurses on the tail. Render lists by nil and cons cases with brackets and a comma before each subsequent numeral. This charges every item, including repeated spelling. Trials starts at one for divisors, testing each positive candidate through $n$ exactly once. The quotient recursion takes at most 482 successful subtractions across one list. At 84 the result is $1,2,3,4,6,7,12,14,21,28,42,84$. At 1 it is just 1. The decision excludes 0 and 1 and accepts precisely two divisors.

Read h and start `Sieve(Grid(002,h),002,h)` for $0\le h\le100$. Guard Sieve on the list tag before its square test (factor a shared body), so successive grids never overlap in construction. The last square is at most 121 and its high block is zero. For Trials branch on the zero test before starting the next candidate, keeping only a pending cons on a hit. For Strike put the recursive call inside the selected match arm as displayed. At the C1 bound each new row of 99 marks inherits the previous row and crosses $2p,3p,\ldots$ by advancing the next strike only on equality. No difference of compared indices wraps to zero except equality. Nine passes include redundant composite strides. Every composite through 100 has a factor from 2 through 10 and no prime is struck. The final 25 survivors are therefore exhaustive. Neither labels nor marks arrive with the prompt.

### Euclidean terms and scoped intersection

On C1's two-name schema construct Iplus(circle(A,B),circle(B,A)). For $d=B-A\ne0$ the point $A+d/2+\sqrt3 Jd/2$ is on both circles. Equal squared distances fix the axial component and the positive determinant selects the unique indicated perpendicular component over every allowed field.

Keep C1 I.27 symbolic. Read its equal-angle and opposite-side labels, with the four given names. Separately test transfer on a family displaying opposite sides and **two independent angles** $\alpha=\angle XAB,\beta=\angle ABY$ from $45,90,135$ degrees (cosines $1/\sqrt2,0,-1/\sqrt2$). Ask there for a meeting verdict or, if parallel, a separating certificate. No auxiliary angles appear in C1. Encode the angle information as a tree Equal() or Given(a,b) after checking the public labels. Use a two-atom enum for the X and Y sides. Here is the shared network.

```
Solve(info,A,X,out) = split Meet(info;z) Answer(z,A,X,out)
Meet(info,h) = Difference(info,d) ProductSign(h,d,s) s=positive
Difference(Equal(),d) = d=zero
Difference(Given(a,b),d) = Compare(a,b,d)
Answer(true,A,X,out) = out=meets()
Answer(false,A,X,out) =
  out=certificate([pair(Hplus,J(X-A)),pair(Hminus,J(A-X))])
```

Compare stores the nine signs of $a-b$ for **cotangent codes** $a,b\in\{1,0,-1\}$ in angle order. ProductSign stores the six signs of $\epsilon_h d$ with $\epsilon_X=1,\epsilon_Y=-1$. All signs are enum atoms. Result constructors select the public spelling, with certificate emitting just the C1 list. Invalid premise labels can enforce a clash by incompatible literals on a fresh wire typed by a Boolean consumer.

In an orthonormal frame along $AB$ with $X$ above, let $D=\|B-A\|$. At height $t$ the two abscissas are $ta$ and $D+tb$, since the second ray points below and its reference direction is reversed. The cotangents here are ratios of directed horizontal to absolute vertical components relative to the respective baselines. C1 equality implies equal ratios by equal cosines and positive absolute sines. Opposite sides exclude zero denominators. Meeting requires $t(a-b)=D>0$, excluding height zero. A positive product sign also suffices by taking $t=D/(a-b)$. Thus the side split is exhaustive. At (45,135) the X arm succeeds, at (135,45) X clashes then Y succeeds. The three diagonal pairs and C1 clash twice, the six off-diagonal pairs return true. A constant result fails this family.

For equality the unit directions are opposite. Every displacement $Q-P$ differs from $B-A$ by a multiple of $X-A$. Its projection on $J(X-A)$ is $\det(X-A,B-A)\ne0$, so the emitted opposite normals separate even on the full lines and the two closed regions cover the plane. This proves the stronger certificate obligation independently of the Boolean. Both original C1 geometry schemas alone permit rote answers.

### Spider fusion on open graphs

Take C1's entire input format through twelve vertices, including disconnected components, arbitrary list order, branching and merging, both colors, Hadamards and parallel wires. The guarantee here is **one legal single-wire fusion wherever available**. Other inputs return an internal miss. This is partial coverage of C1 simplification, with no general equivalence decision.

Use vertex records $V(k,a,I,O)$ with kind, phase and ordered input and output wire lists. Boundary ports stay fixed. A wire name is its displayed incidence identity (use the input endpoint of the wire on both sides by following the output link). Copy the public list by nil/cons cases, reading fields individually. Output occurrences bearing the same wire name specify the two ends of one link. In the answer bind wire names by their input occurrences, including the boundary. Every name thus occurs at exactly two ports.

Use these list equations. $+$ on lists abbreviates append, with $[]+y=y$ and $(a::x)+y=a::(x+y)$. Membership tests the head by identity, recurring only on mismatch, with false at nil. $D_e$ copies a list skipping the identical occurrence. `hit` tests membership of successive heads, stopping at the first success or returning false at nil. Record projections are constructor boxes.

```
Insert([],s) = s
Insert(e::es,s) = case member(e,s) of
  false : (e::es)+s
  true  : s
Pass([],s) = s
Pass(v::vs,s) = case hit(v.I,s) of
  false : Pass(vs,s)
  true  : Pass(vs,Insert(v.O,s))
Close([],g,s) = s
Close(_::t,g,s) = Close(t,g,Pass(g,s))
Legal(u,e,v,g) =
  sameSpider(u.k,v.k) and fits(u.I+D_e(v.I)) and fits(D_e(u.O)+v.O)
  and not hit(D_e(v.I),Close(g,g,D_e(u.O)))
Fuse(u,e,v) = V(u.k,Phase(u.a,v.a),u.I+D_e(v.I),D_e(u.O)+v.O)
```

`fits` accepts nil before a fourth cons, rejecting a fourth. Test colors by two nested atom cases accepting green-green and red-red only. Boolean connectives are two-arm cases. Store the sixteen phase triples $(i,j,(i+j)\bmod4)$ in quarter turns. Search in displayed order by the following three nested recurrences, where `some` and `none` are constructors. Each “else” on a search result is a case on its outer tag, returning the successful value unchanged.

```
Find([],g) = none
Find(u::us,g) = Edges(u.O,u,g) else Find(us,g)
Edges([],u,g) = none
Edges(e::es,u,g) = Target(g,u,e,g) else Edges(es,u,g)
Target([],u,e,g) = none
Target(v::vs,u,e,g) = case member(e,v.I) of
  false : Target(vs,u,e,g)
  true  : case Legal(u,e,v,g) of
    false : none
    true  : some(Fuse(u,e,v)::Others(g,e))
Others([],e) = []
Others(w::ws,e) = keep(neitherListContains(w,e),w,Others(ws,e))
```

Start with `Find(g,g)`. Force the frontier tag before each new Pass or Close step via a forwarding case with the same call for both tags. Likewise wait for the complete graph before search. Insert tests a whole output bundle by its first wire. Distinct vertices have disjoint outputs. The only partially seeded vertex is u, which cannot be reached from itself in a DAG. Every other bundle is therefore wholly present or wholly absent. Thus the frontier contains at most 36 vertex outputs in any order. After $j$ passes the accumulated wires include every output reached from another output of $u$ through at most $j$ further vertices, and only reachable wires. Twelve passes suffice by acyclicity. Thus the last test excludes every alternate path to $v$, including a second direct wire. Exactly such a path could become a cycle under contraction. Degree tests enforce both port bounds. No other vertex loses a port. In the common color basis the contracted index forces the two spider indices equal, multiplying their phase factors. For red, the two internal Hadamards cancel. This proves exact map equality including scalar components, independently of leg permutations. For example a $1\to2$ green feeding a $2\to1$ green on one edge gives a $2\to2$ green, adding phases $1,3$ to zero. The unary instance gives the identity map with one fewer vertex.

### Checking the common profile

The following are construction bounds, not measured runtimes. Use separate decimal, geometry and diagram libraries, each with public question dispatch. For decimal take the given word heads as entries and a public question label read from its occurrence. Share the inverse relation by wiring the displayed known addend to its first argument in each question arm. Use typed word, pair and list constructors for the printed formats, with fixed punctuation emitted at the corresponding nodes. Graph output uses the port lists directly with the unchanged boundary. No semantic decoder is available at emission.

**Library.** Here are expansion allowances. Count a case consumer separately, include projections, constants and copies, and count ports with multiplicity. Use a shared nullary-data producer each for O, I and 002 (one result port), share a literal within an arm, and route computed results directly into constructor fields. For question dispatch use a fixed second entry absent on unary prompts, reading it as a word only in binary branches. For graph lists share the same port-list reader with a direction argument.

| Group | Definitions | Arms | Boxes | Ports on boxes |
|---|---:|---:|---:|---:|
| Decimal entry, reading, writing and answer variants | 24 | 56 | 140 | 420 |
| Constants, Add, M, increment, Divide, Times and zero | 18 | 32 | 95 | 330 |
| Trials, prime, list tests, grid, strike, survivors and sieve | 24 | 48 | 125 | 430 |
| Geometry including angle readers and premise tests | 24 | 50 | 120 | 400 |
| Graph entry, readers, list and Boolean helpers | 36 | 76 | 175 | 600 |
| Graph traversal, legality, search and output | 32 | 70 | 190 | 700 |

For example the digit decoder takes ten arms with one literal each, Add uses six boxes and 27 ports, and the product step uses two Add calls, O, a shared zero and a forwarding call. The grid group needs producer and case for Trials, Prime, Grid and Sieve, a remainder case, three length checks, Strike with its equality case, survivors with keep and a list-ready gate. For graphs use tag cases directly for list recursion, a two-reference guard for member's comparison, and one continuation per computed test. Bind both residual lists once in Legal. Allow 192 bytes per library for sorts, header and table signatures with offsets (at most 16 private sorts with 32 variants and 80 fields altogether, two tables). For $d,a,b,r$ the column sums and $u$ row bytes, charge
$$
192+12d+6a+2b+\lceil5r/8\rceil+u
$$
including two directory bytes per definition in $12d$ and a byte of packing slack per arm. Decimal gives 3768 bytes with $u=510$, diagrams 3451 with $u=24$, and geometry 1293 with $u=23$. All fit 4096 bytes.

**Live paper.** At most $12+8r+8r\le140$ fields per live box including its ports and even a separate cell per port. Count pins without incidences separately. Use the following cuts through a run.

* Decimal scalar loops have a single outstanding iteration. Use a tag gate on each updated accumulator as above and on the next candidate before its comparison. A comparison uses the M call, two projections/builds, three complements, a literal and the seven installations for Add including its call. Allow 64 boxes per active scalar step (one comparison, at most two further Adds, constants and dispatch). Allow four such groups simultaneously for outer test, inner loop, increment and pending scalar consumers. Place projections before consumers. In grid creation or crossing one pending list constructor and at most one pair builder per position suffice. The pair uses available head data and is installed before recursion. The next pass waits for the entire list. Trials retains at most one cons per candidate. Even budgeting four pending boxes per position for list construction or printing, plus 128 for entry, exits and temporary substitutions gives $256+400+128=784$ live boxes. Print by recursion on a complete list with one word of at most three digits per node, using the block directly as the source for hundreds/tens cases. If word operations overlap, allow another eight boxes per item (one projection, two cases, three digit constructors, terminator and wrapper), for at most 1584.
* Diagram decoding has at most 72 port positions and 12 vertex positions. Use one raw list label, case, head and tail links, endpoint read, cons and recursion per port, with at most four more boxes for an end marker. Allow 12 per port and 32 per vertex including list ends, record fields and label conversion, plus 64 for entry and boundary. This bounds even simultaneous decoder work by 1312. After decoding, search waits on a single candidate. Find and Edges each leave one result case, Target recurs directly on a miss. Close and Pass gate the next step on the complete frontier. Member, hit and insertion return directly on their result wire. Thus since hit and insertion run sequentially, even charging a pending continuation per level of each traversal gives at most $12+3+12+12+12+3+36=90$. Allow 16 boxes each for opening and dispatch at these levels, plus 128 for the two residuals, two bounded appends, fits, color tests and final hit setup. Each residual or append traverses at most three cons cells, each fits at most four. Finish these tests before descending into closure by guarded conjunction. On success the search unwinds by copies. Others then needs at most 12 filters each with two membership scans of length three, a record opening, two list cases, Boolean combination and keep (under 48 boxes per vertex). No new search runs with it.
* Geometry has at most two child activations of a nonrecursive check. Even the sum of both copies of all its sites is below 256.

Thus allow 1600 live boxes. Reserve 2048 live tree nodes separately. For numbers two rows of at most 100 pairs, cons cells and blocks cost at most 600 nodes, a completed numeric list plus its rendering at most another 600, leaving over 800 for scalar temporaries (at most one per scalar box plus shared constants). For diagrams the graph and its rewrite each use at most 12 records, 84 cons and 25 ends, plus at most 36 frontier nodes and short residuals. Sharing retains tails, and an unreachable frontier is released before another candidate. Geometry uses fewer nodes than sites. Use compact public records (one occurrence per word character, list cell, vertex, field label or endpoint) and at most 512 raw records. Allow 2048 fields for up to 1536 emitted symbols or references and 1024 traversal frames (depth at most 100 list levels plus a word or a fixed record in these witnesses, with comparison, release and emission sequential). A further 1024 fields cover the three frame headers, isolated pins, two suspensions, 32 substitution slots, eight ports of scratch, allocator heads and support summaries. Hence
$$
140(1600)+12(2048)+12(512)+2048+4(1024)+1024
=261888\le P.
$$

**Clock.** Charge scans and output separately. A port can refine once before clash, so an $r$-port installation sees at most $1+r$ dequeues. For ordinary witness boxes allow 2048 ticks each. At eight ports install and retirement cost 260, alias tests 56, wakes 96, nine dispatches 720, cell lifetimes 256, and at most ten guard tests on the enabled firing cost 80. One node lifetime and seven release visits cost at most 248. Insufficient-data sleeps inspect only the discriminant positions. The witnesses never compare two independently built lists. Projections use fresh fields, and any block comparison visits just four values. Bill scopes, initial cells and emission separately within 100000 ticks per run.

* Decimal uses at most 3100 Add activations. Times has at most 1000 comparisons and 1998 accumulator adds. Divide has at most 1000 comparisons and 999 increments. Trials has at most 582 quotient comparisons, 482 quotient increments and 201 outer comparisons and increments. The sieve has at most 199 grid comparisons and increments, 891 strike comparisons, at most 891 strike advances, ten square computations with at most 34 Adds each and at most 30 further comparisons and advances. These are separate prompts. Allow 64 installations per scalar iteration or grid position, at most 1300 such steps including the square loops, plus 10000 for readers, list handling and printing. Each Add has three carry scans of at most six firings each. Charge up to three two-column complement tables per Add with at most three firings each. Thus the cost is at most
$$
(1300\cdot64+10000)2048+3100(18\cdot200\cdot84+9\cdot10\cdot36)+100000.
$$
* For diagrams the bundle test requires one scan per nonempty insertion. At most $36\cdot12^2=5184$ vertex visits occur. Each needs at most four membership scans of at most 36 cons cells. A member step installs the list call, projection and same/different call. All have at most four ports and ground discriminants at first test if projection runs first. With the head and tail freshly projected before that call, each fires once. Even charging four cells per box, the three cost at most $3(148+12+48+48+128+16)=1200$ ticks per cons. Terminal literals and nil cases are extra. Allow 64 other installations per visit (four terminal results of up to two boxes each, three hit steps of four boxes, three append steps of four plus base, Pass and Close with openings, gates and insertion case). Allow 50000 more for $36\cdot12$ target visits at 32 boxes, 36 legal checks with final scans at 600 each, outer search, decoding and output. The sole phase table adds at most four scans. Thus charge
$$
5184(4\cdot36\cdot1200+64\cdot2048)+50000\cdot2048+64\cdot52+100000.
$$
* Geometry uses at most 256 installations and at most four firings per ternary table per arm, bounded by $256\cdot2048+2\cdot4\cdot15\cdot52+100000$.

The respective ceilings are 1,138,457,600, 1,677,775,776 and 630,528 ticks, all below $2^{31}$. These bounds certify only the stated modes and limits.

## 6. The H2 interface

A candidate skill is a named definition with its reachable dependencies, ordered typed boundary, supported ground-port masks and checked relation, progress and cost claims per mask. Compose by wiring, existentially hiding private cells. Fix the ordered interface, public symbols, enum positions, variant order, guard order, box order and port order. Starting at entry, number reachable private declarations on first encounter by depth-first traversal, marking before descent, visiting signatures before bodies and following symbol references in field order. Number formals by position and locals by first use per arm. Sort table rows lexicographically by ordinal tuple using bounded-alphabet radix passes. Discard unreachable syntax for this identity test only. This takes linear time with indexed references. An order-preserving renaming induces the same visits by induction, and matching numbers in equal traversals give the inverse correspondence, including back edges. This identifies structural copies only.

Use one candidate space of well-typed libraries in increasing bit length. On training networks enumerate connected box occurrences, aligning equal labels and port positions. Anti-unify by replacing each differing pair of same-sort terms by a fresh boundary variable, reusing it for repeated pairs. At a mismatch of relation symbols cut the common graph at the incident wires. Factor an occurrence by exposing exactly the wires also used outside or pinned, existentially binding the rest and substituting one call. Existential reassociation proves the same projected relation. Extract a table by enumerating a finite projected relation offline when certified exact and within caps. Change mode by changing which boundary cells are given. All moves require renewed operational checks because queue order, available propagation and costs may change. These are search proposals within the same grammar. No task-specific production, schedule template or generator identifier occurs in it. Compare compressed libraries on the entire training slice, freezing selection before independent evaluation.

For example assign each dequeue and each row probe an event owned by the invocation that installed the box. Child expansions attach to that invocation even when firings interleave. For event class $j$ (canonical site, observed mask and event kind) charge its $k$th occurrence $w_j k^{-\alpha}$, $0\le\alpha<1$. Multiply by $\rho\in(0,1]$ once if its owner or an ancestor is a prepared skill in a certified mode within its automatic-use cap. Sum over events including failed probes and branch work. Trace reconstruction is offline. The weights, caps and discount are modeling parameters. Familiarity never buys extra clock ticks, paper or library bits.
