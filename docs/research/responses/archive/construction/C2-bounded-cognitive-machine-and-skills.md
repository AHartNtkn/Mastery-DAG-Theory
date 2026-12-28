**Tentative baseline for C3–C5 (audited by orchestrator · Revision 2) · Baseline 9dc68b2**

# C2. Bounded cognitive execution and relational skills

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[C1](C1-semantic-relational-input.md) fixes the question, medium and truth conditions. Calibrate the learner separately.
A skill is a repeatable **guarded program with a proved effect**. Its use remains a choice.

## 1. Execution boundary

Write $p$ for the immutable prompt. Before comparing libraries fix one deterministic interpreter, finite label and
slot alphabets, word and instruction widths, public layout, entry convention and limits $(A,P,T,L)$.

- **Attention.** A fixed bank of at most $A$ tagged words contains the entry handles, operands, program counter,
  instruction latch, temporary results, active branch state and all continuations. Empty registers still count.
  A data register holds one small symbol, an opaque occurrence handle (including null), or a sealed return PC.
  Handles admit only copying, identity tests and local access. Return PCs admit only copying and return.
  They cannot be forged, inspected or stored on paper. Each saved continuation occupies a register in $A$.
  For $e$ entries require room in the handle alphabet for $e+T$ distinct observations plus null.
  Each tick introduces at most one new identity. Thus every run prefix, even on oversized raw input, admits consistent
  bounded-width names. These names are a representation bound on the trace, never a searchable history.
- **Paper.** Start with no cells. Each fresh cell has one label and a fixed number of initially empty named slots
  pointing only to owned cells. At most $P$ cells may be allocated. Reuse by overwriting labels or slots, one at a time.
  Blanking a cell neither refunds allocation nor clears other links. Unreachable scratch still counts.
  The answer is the inscription reachable from the submitted paper root. Any extra reachable marks must satisfy C1's format.
- **Clock.** Each instruction below takes one tick, including fetch and ordinary program-counter advance.
  The external meter stops before tick $T+1$. No clock, trace, allocator directory or implicit stack is readable.
  Invalid transfers, illegal operands and insufficient space cost the attempted tick and stop unresolved. Timeout is unresolved too.
- **Library.** A single read-only bitstring of length at most $L$ fixes the entire learner, including initial dispatch,
  guards, constants, policies, code, tables and indexes. Start at the fixed first instruction with only the public entries
  and otherwise null registers. Every prompt-dependent choice must arise from execution. No external hint or free scheduler.

| One tick | Effect |
| --- | --- |
| Copy | Copy one data register or small symbol literal into a register |
| Test or transfer | Branch on equality or inequality of two symbols or two handles, jump, call saving the next PC in a register, or return through a register |
| Observe | Read one label or follow one named slot to a handle or null, on prompt or paper (C1 §3) |
| Inscribe | Allocate one labelled cell, replace one owned label or set one owned slot to an owned handle or null (C1 §3) |
| Probe | Look up two small symbol cues in one declared dense table in $L$ and return one symbol, a calibrated pair or miss |
| Stop | Submit one paper root without feedback or signal unresolved |

A unary index has second dimension one. Pay a descriptor per direction, an address or miss at **every** position
and all payload bits. Holes and out-of-range cues take one tick too. Testing for miss costs another.
Payloads may be shared. Require disjoint code, descriptors, indexes and payload storage with typed references checked at load.
Calls share registers. Saving work, restoring assumptions, failed guards and recomputation pay the same instruction prices.

**Symbolic boundary.** No instruction exposes symbol bits, numerical order or arithmetic. Outside probes, a symbol result
can only come from an observation, a copy or a literal. Branches can select literals, so even a table-free case analysis
pays for its code and tests. Digit succession $0\to1\to\cdots\to9$, $7<8$, $7+8=15$ and phase addition all require charged associations
or composed symbolic work on registers and paper. Even if code packs 47 and 58 into symbols, no primitive adds them.

**Firewall theorem.** For fixed calibration, image and raw prompt, C1 §3's Runtime No-Verdict-Channel Theorem
holds for all prefixes, including cost, failures and termination. Pair initial handles by entry.
Equal instructions on corresponding registers have identical control, symbol results and library responses.
C1 gives corresponding local observations and edits, extending the pairing on allocation. Occupancies and tick counts
therefore agree, including every resource stop. Induct on ticks. No admission check precedes startup.
Varying $W_p$, denotations or the offline evaluator changes none of this. C1's separate provenance audit remains necessary.

## 2. One semantic contract

Declare a skill's public mode, parameter registers, bounded observable guard, body, exits and promised effect.
The guard runs on actual inscriptions and registers, fails without damaging the caller's represented work, and pays for every probe.
A caller must establish any offline use invariant on **all** reachable matching entries. It cannot select calls by that invariant.
A skill may solve only a local obligation. State where it applies nonvacuously, what it produces and what remains unresolved.

At committed boundaries interpret the visible state $s$ offline by a family of obligations and named represented terms.
Fix the reading of each field, including how scratch is ignored, before proving the program. No interpretation drives a transition.
For each obligation specify a candidate universe $U_p$ of pairs $(w,x)$ with $w\in W_p$, and its true subset $\Omega$.
For a task fiber take $x$ to range over typed open tuples and require $x\in X_w(p)$ for truth.
Auxiliaries require their own stated relation and a proof connecting its conclusions to the parent.
Write $\gamma(s)\subseteq U_p$ for candidates allowed by the represented constraints in one scope.
Initially cover $\Omega$. The common invariant preserves true possibilities across the live scopes and the exact meanings
of terms retained for use. Check the following components together on each committed transfer.

1. **Scope.** A narrowing requires $\gamma(s')\subseteq\gamma(s)$ and $\Omega\cap\gamma(s')=\Omega\cap\gamma(s)$.
   For cases require each $\gamma_i\subseteq\gamma(s)$ and $\Omega\cap\gamma(s)\subseteq\bigcup_i\gamma_i$.
   Closed regions may overlap. Claim a partition only with disjointness. A refutation discharges a case only if
   $\Omega\cap\gamma_i=\varnothing$. Forgetting may enlarge $\gamma$ within the enclosing scope and forfeits the lost constraint.
   A pending sibling must remain represented or be regenerated under a proved schedule. No local assumption escapes its scope.
2. **Term.** Replacing a represented $u$ by $u'$ requires definedness and
   $\llbracket u'\rrbracket_w=\llbracket u\rrbracket_w$ for **every** $w\in W_p$.
   For a local rewrite prove this in the enclosing context. A fresh construction proves its declared relation instead.
   Unchanged components retain their readings. Temporary malformed scratch inside a transfer is never a certified exit.
3. **Discharge.** For the single submitted spelling check $F$ and definedness throughout $W_p$. In each realization its value
   must exhaust the singleton fiber for Unique, belong to the fiber for Witness, enumerate it exactly once for Exhaustive list,
   or equal the truth of nonemptiness for Decision. A rewrite alone need not meet a requested size reduction.
   A locally refuted hypothesis alone need not supply the requested certificate.

**Composition.** Induct over committed transfers. Narrowing preserves the true intersection, cases preserve it in union,
refutations contribute the empty set and forgetting can lose precision without excluding truth.
Substitution preserves the term component by equality and the stated context proof. Thus any proved discharge using those
invariants is valid by C1 §2. Empty fibers cannot justify a witness by vacuity. Coverage requires successful discharge
for every $p\in B_q$ at the specified bound. Neither universal semantic verification nor a common proof calculus is assumed executable.

## 3. Cognitive admissibility and its limit

Fix per-skill ceilings $(a,p_*,t,\ell)$ within the overall limits. Require a finite guard and body with the above contract,
a charged reachable code and data footprint at most $\ell$, and successful execution of the advertised transfer
within $(a,p_*,t)$ on every supported entry. Count the entire live caller state, paper and nested work.
Bound rejected guard attempts too. Separately check the complete strategy under $(A,P,T,L)$, counting shared storage once
and repeated execution every time. The same rule covers a directed table, propagator, case routine, rewrite or paper schedule.

**Admissibility and anti-giant-relation theorem.** Every admitted call expands to at most $t$ bounded local instructions
with at most $a$ attended words and $p_*$ allocated cells, with no semantic primitive. For a fixed public encoding of all
$n$-bit inputs and fixed Boolean output convention the number of total functions available under $L$ is at most
$\sum_{j=0}^{L}2^j=2^{L+1}-1<2^{L+1}$, against $2^{2^n}$ truth tables. Hence some function is unavailable if $L+1\le 2^n$.
Indeed inlining the actual trace counts each tick once, including every call, and the state bounds hold at every prefix.
Each image determines at most one total function. This permits compact algorithms and gives no lower bound for a particular sum.

## 4. Replay calibration

Use $A=20$ sixteen-bit words (16 data registers, PC, two instruction words and a probe latch), $P=192$ eight-slot cells,
$T=20\,000$, $L=32\,768$ bits. Per top-level skill keep the space caps and set $t=10\,000$, $\ell=16\,384$.
One tag bit separates 15-bit handles from tagged seven-bit symbols and ten-bit returns. Reserve one symbol for miss.
Attending two digits in each of $m$ columns needs $2m$ registers and fails for $m>8$ under this calibration.

Use 32-bit instructions. A probe fits five opcode/mode bits, eight descriptor address bits, three four-bit registers
(first cue and two destinations) and seven bits for a register selector or literal second cue. Read before writing. Pad unary cues
and single results with a fixed symbol. Miss fills both destinations. Tests allow ten-bit targets and literal symbols or null.
A 32-bit descriptor gives two seven-bit alphabet origins, two four-bit extents minus one and a ten-bit row-major index base.
Addresses count 32-bit slots. Only the interpreter indexes. Labels may be literals. Each 16-bit position holds miss or
a payload offset in 16-bit words. A payload stores two symbols in 16 bits. With $C$ reserved code slots, $D$ descriptors,
$K$ positions and $V$ payloads charge $32(C+D)+16(K+V)$ bits. Examples store one payload per hit.
Even tiled, a direct sum index on $10,\ldots,99$ needs $90^2\cdot16=129\,600$ bits before descriptors or results.

Each image starts at a question root with slots for printed fields. Words run most significant first by successor.
Names use one symbol. Layouts require C1 §3 audit. Fix each image before the instance and charge joint dispatch separately.
Pay $B=5$ ticks for call, read and compare printed template tag, return and submit (six slots including unresolved).
Reserve root and return throughout. Extra registers include reusable tag space. Rely only on stated C1 slice invariants.
Inline blocks and charge loops once in code and every iteration in time. Counts below are for the specified schedules.

### 4.1. Decimal columns

Each total $10\times10$ table costs $32+100\cdot32=3232$ bits. Define $S,M$ by returning units then tens of
$a+b,ab$ respectively, and $D(a,b)=((a-b)\bmod10,[a<b])$ for the inverse direction. These specify stored entries.
Digit cues guarantee hits. Recalling $S(7,8)=(5,1)$ takes one tick. For $K=S$ or $D$ run three probes
$(x,h)\gets K(x,y)$, $(x,y)\gets K(x,c)$, $(c,h)\gets S(h,y)$. A first carry leaves at most 8 and a first borrow at least 1.
The flags cannot both be set. Thus $x=a,y=b$ and incoming $c$ give $s,c'$ with $a+b+c=s+10c'$ or $a-b-c=s-10c'$.
Weighting cancels internal carries or borrows. Each low prefix restricts $\gamma$ modulo the next place value
while retaining the true answer. For inverse use the displayed total first. The promise forces final borrow zero.

Reverse each field into a stack for $3+7m$ ticks (field follow, copy null, then test, read, push, follow, jump and final test).
Push costs three (allocate, link, move head). Initialize output and carry in two ticks. If first head present enter the body,
otherwise test second for exit. Each pop sets zero and tests, then reads and advances if present. Run the three probes,
push and jump. After both exit tests push even a zero forward carry or test inverse borrow. Trim by reading and testing
the leading digit, then following and testing the tail on zero, moving and jumping only if a tail exists.
For lengths $m,n$, $k=\max(m,n)$, trim cost $J$ is six per skipped zero plus two on nonzero or four on a lone zero.
Core cost is $4+12k+\max(0,n-m)+2(m+n)+f+J$ with $f=3$ forward or $1$ inverse.
Use eight extra registers (two heads, output, $x,y,c,h$, blank null). Reuse $y$ for allocation.
Reserve $C=64$ for wrapper, two nine-slot reversals and a 28-slot forward or 26-slot inverse core.
Through width three, exhaustive maxima are 116 ticks and ten cells forward, 122 ticks and nine cells inverse.

| Prompt | Low to high $(s,c')$ | Answer | Cells | Ticks | Bits |
| --- | --- | --- | --- | --- | --- |
| $47+58$ | $(5,1),(0,1)$ | 105 | 7 | $B+34+41=80$ | 5280 |
| $47+?=105$ | $(8,1),(5,1),(0,0)$ | 58 | 8 | $B+41+59=105$ | 8512 |
| $42-18$ | $(4,1),(2,0)$ | 24 | 6 | $B+34+39=78$ | 8512 |
| $999+999$ | $(8,1),(9,1),(9,1)$ | 1998 | 10 | $B+48+57=110$ | 5280 |

For `007` copy in order (field follow, read, allocate, copy tail, follow, then test, read, append, follow and jump
per remaining digit, final test). Append allocates, links and moves tail. Trim to `7` for $B+5+14+1+14=39$ ticks,
three cells and $C=32$ ($1024$ bits). Five extra registers hold cursor, digit, head, tail and new cell.

**Two-by-two product.** Reverse both words and check each nonempty stack by two follows and two null tests.
Unroll two rows. Read and advance multiplier, copy multiplicand head and clear carry. Start row two with a shift zero.
Per digit read and advance, probe $M(a,b)=(v,h)$, $S(v,c)=(s,g)$ and $S(h,g)=(c,0)$, then append $s$.
Since $81+8=89$, carry stays at most eight. Append final carry unconditionally. First allocation and tail copy cost two.
Rows cost $4+7+8+3=22$ and $4+2+16+3=25$. Distributivity gives their shifted sum.
For $12\times13$ feed $[6,3,0],[0,2,1,0]$ directly to the core, trimming $00156$ to $156$.
Pay $B+34+8+47+84=178$ ticks and $4+7+5=16$ cells. Reserve $C=128$ covering $6+18+8+47+28=107$
slots, hence $10\,560$ bits with $M,S$. Twelve extra registers cover original and row heads, tail, cursor,
two digits, carry, two temporaries and blank. Reuse a temporary for allocation.

### 4.2. Through 100

Frame each list in five ticks (allocate opening bracket, copy tail, append closing bracket).

**Sieve of Eratosthenes.** Check printed 100 by field follow, three reads, comparisons and follows, then null test (11).
A $10\times1$ successor table returns $(d+1)\bmod10$ and $[d=9]$ ($352$ bits). Copy tens zero and units two,
allocate a shared tens header and units head, link header and copy tail. Probe units and test wrap. On wrap probe tens
and test overflow, allocating a new header unless overflowing. Append units, link header and jump. On overflow append
a terminal label for 100. Grid construction costs $6+98\cdot2+10\cdot2+9+97\cdot5+3=719$ ticks.
Unroll four passes. Copy head, follow $p^2-2$ links, mark by self-link even on repeats, then unroll $p$ next-link
follows each with a null exit test and jump back to mark after a full stride. For $p=2,3,5,7$ and respectively
$m=49,31,16,8$ strikes pay $1+(p^2-2)+m+2(101-p^2)+(m-1)$ each, totaling $294+253+207+167=921$.
Every composite has a least prime factor among these and lies at or beyond its square. Exactly 74 cells including 100
are marked. Copy cursor and scan (test, follow mark, test, follow next, jump). For each survivor read units, follow
and read tens, test head against tail and tens against zero, appending comma, tens when needed and units.
Including framing and exit test pay $5+2+99\cdot5+25\cdot5+3(24+21+25)=837$ ticks.
Total $B+11+719+921+837=2493$ ticks, $99+10+72=181$ cells. Seven extra registers hold head, tail, two digits,
header, flag and fresh cell. Reserve $C=192$ for $6+11+19+\sum_p(p+1)^2+25=186$ slots ($6496$ bits with successor).

**Decimal trial division.** Start $d=(t,u)$ at $02$ for Prime or $01$ for Div (two copies). At each trial reread $n$
into three digits $R$ (clear three, follow field, then test, shift by two copies, read, follow, jump and final test).
Cost $5+6m$ at width $m$. Since $1\le d\le10$, its square has hundreds $t$ and lower digits from $M(u,u)$.
Subtract the square from $R$ into scratch by §4.1, low first. Product probe, clear borrow, nine probes and borrow
test cost 12. On borrow end the search. Otherwise clear three quotient digits $Q$ and subtract $(0,t,u)$ repeatedly
in place (11 ticks including initialization of borrow and its test). After each success increment $Q$ by three ripple
$S$ probes starting with literal one and jump. After underflow add back $d$ modulo 1000 (clear carry and nine probes).
Thus $n=dQ+R$, $0\le R<d$ at cost $24+15Q$ after the square check. Test remainder digits from units until nonzero.

- **Prime.** Exact division gives no. On a nonzero remainder advance by $(u,t)\gets S(u,1)$ and jump.
  On square failure reject only 0 and 1 (test hundreds and tens for nonzero, then units for 0 and 1). Allocate one Boolean.
  Any composite has a factor in the tested interval and 100 exits at two. At 97 the trials $2,\ldots,9$ give
  quotients $48,32,24,19,16,13,12,10$ and remainders $1,1,1,2,1,6,1,7$. Ten fails the square test.
  Pay $B+2+9\cdot29+8(24+1+2)+15\cdot174+2+1=3097$ ticks and one cell for yes.
- **Div.** On exact division emit $d$ (test for comma and nonzero tens), then compare $Q$ to padded $d$ from hundreds.
  On first mismatch append comma and canonical $Q$ (test hundreds, if present append and jump to tens emission,
  otherwise test tens, always emit units). Before advancing as above exit if $t=1$. Every divisor pair occurs once
  by its smaller member, with squares emitted once. At 84 the nine divisions give $(1,84),(2,42),(3,28),(4,21),(6,14),(7,12)$.
  Quotients sum to 236. Remainder tests, first emissions, comparisons and second emissions cost $21,45,12,66$.
  Pay $B+2+5+10\cdot29+9(24+3)+15\cdot236+21+45+12+66=4229$ ticks and $18+13=31$ cells.

Both reserve $C=128$ and $S,D,M$ ($13\,792$ bits). Common code uses $6+2+10+12+3+11+4+10+3=61$ slots,
plus nine for Prime or $5+11+3+15+3=37$ for Div. Allow 14 extra registers for $R,Q,t,u$, list head and tail,
and four temporaries $v,h,g,c$. Route the three probe outputs to $(v,h),(R_i,g),(c,v)$, using $v$ in place of $R_i$
when testing the square in $Q$. Reuse scratch for cursor and append. Exhaustive maxima through 100 are 3097 ticks
and one cell for Prime, 5112 and 31 for Div. Arithmetic reuse in these traces leaves necessity open for C5.

### 4.3. Euclidean witnesses

Check the template tag and rely on C1's givens. Follow and read each needed name in two ticks.

**I.1.** Allocate four name leaves, two circles and the positive intersection, linking six child slots for
$I_+(c(A,B),c(B,A))$. Thus $P_{\rm run}=7$, $T_{\rm run}=B+4+7+6=22$, $C=32$ ($1024$ bits).
Two names and seven handles suffice beyond wrapper state. For $d=B-A\ne0$, equal distances force projection $d/2$
relative to $A$. Radius $\|d\|$ forces perpendicular coefficient $\pm\sqrt3/2$ along $Jd$.
The positive sign uniquely meets the side test over every allowed field. This proves definedness and both equalities.

**I.27.** Separately from the required Sep fiber, take hypothetical candidates $(w,Z)$ with truth meaning
$Z\in\ell(A,X)\cap\ell(B,Y)$. Split the plane into the **cover** $H_+,H_-$, retaining the boundary in both.
Allocate a meet frame and two pending signed child frames, each linked to its parent. For each child read and check its tag,
follow to the parent and check identity, then construct a pair $(H_\pm,J(X-A))$ from two leaves, difference, rotation,
region and pair (six cells, five links). Mark the child closed and restore the active parent by following its link.
Check both closed marks before discharging meet. Link the two pairs by successor to form the list.
Use three frame handles, one cursor, two names, six construction handles and one retained pair beyond wrapper state.
Unroll both children and retain the first pair in place. With cursor selection and parent relabelling, $P_{\rm run}=3+12=15$,
$T_{\rm run}=B+4+5+2(1+4+11+2)+4+1+1=56$, $C=64$ ($2048$ bits).

The closing rule is justified offline. In C1's basis $e,Je$ the unit directions $u,v$ have opposite first components,
hence second components of equal magnitude and, by opposite sides, opposite signs. Thus $v=-u$ and every tested
$Q-P$ differs from $B-A$ by a multiple of $X-A$. Dotting with $J(X-A)$ yields $\det(X-A,B-A)\ne0$.
This proves both pair conditions and refutes $P=Q=Z$ in each scope. The returned cover witnesses Sep.
The same normal even works globally. Neither the split nor transfer beyond either singleton geometry schema is forced.

### 4.4. ZX simplification

Use the question root with slots for boundary ports and first listed vertex. Vertices link to successor and heads of input and
output port lists. Each internal port links to owner, successor if any and reciprocal wire mate.
For the two chain traces follow root links and vertex successor, read both labels, follow four port heads,
test all four port successors empty and check the three forward mate links by identity.
Including six presence tests for vertices and ports, list-end check and label comparisons pay $6+4+2+4+8+6+2+2=34$ ticks.
Match listed wire order and exact labels $(G_1,G_3)$ or $(H,H)$ in separate images. C1 well-formedness gives reciprocal links.
Build the matched chain on paper for nine allocations and 18 links (three root, one list, four heads, four owners, six mates).
Reuse registers after inspection. Root, two boundaries, two vertices, four ports and three temporaries suffice.

On the copy, fuse the first two listed green spiders when the first's sole output feeds the second's sole input.
This excludes any alternate path between them, preserving acyclicity and both external arity bounds.
Given both vertices and inner heads present, follow first and next, read both labels, follow inner heads, check both singleton tails,
check mate identity and follow both exterior heads ($2+2+2+4+2+2=14$).
Probe a $4\times4$ phase table on green labels $G_i,G_j$ with 16 entries $G_{(i+j)\bmod 4}$ (units of $\pi/2$).
Probe and miss test cost two ticks and check both colours. The table costs $32+16\cdot32=544$ bits.
Allocate the resulting spider, set both heads, copy the second successor by follow and link, and install at root (six ticks).
For each exterior list, test, inspect mate and reciprocal by two follows and a comparison, relink owner,
follow successor and jump. With $d$ exterior ports pay $7d+2$ ticks, including $d$ wire endpoint reattachments via owner slots.
Reserve the same twelve working registers, reusing inner handles for the fresh vertex and cursor.
Contraction identifies the two basis indices, multiplying their phase factors. Thus the new spider has exactly the same tensor,
including scalar factors. In the trace $\pi/2+3\pi/2$ gives phase zero with $d=2$.
Test against $G_0$ in one tick. The unary zero spider is identity.
For the other chain $H^2=\tfrac12\left(\begin{smallmatrix}2&0\\0&2\end{smallmatrix}\right)=I$ by exact cancellation.
In each matched chain set the boundary mates to each other and clear the root list (three ticks).
The bare wire preserves the whole map and strictly reduces vertex count. No other components are permitted by this chain guard.
Green uses ten cells and $B+34+27+14+2+6+16+1+3=108$ ticks. Hadamards use nine cells and $B+34+27+3=69$ ticks.
Reserve $C=128$ per image ($4640$ bits green, $4096$ Hadamard). Port work is linear in degree even with C1's arity cap.
These local successes establish neither full simplifier coverage nor a decision procedure.

## 5. Charged replay interface

For C3/C4 expose the frozen interpreter and encoding, prompt layout, mode and bound, callable guards and footprints,
entry invariants, exit contracts and proofs, and, per image and public input, the ordered instruction trace with operands,
observations, calls, misses, edits, peak attended and allocated counts, ticks, description bits, output or unresolved stop.
Attach C1 acceptance and coverage evidence only offline. Replaying the finite trace checks resource claims independently of semantics.
For C5 pair replays at identical prompts, budgets, initial blank work and meter with and without specified prepared entries.
Charge each controller and library, including replacement work and indexes. Hold other preparations fixed and identify any policy changes.
Report feasibility on both sides and, for two successes, $\Delta=(A,P,T,L)_{\rm used,without}-(A,P,T,L)_{\rm used,with}$. Retain alternatives.
One failed controller cannot establish necessity. The profile imposes no discovery procedure, prerequisite order or objective.
