**Draft Revision 1 — pending orchestrator adversarial audit · Baseline cff7aa7**

# C2. Bounded cognitive execution and relational skills

[C1](C1-semantic-relational-input.md) fixes the question, medium and truth conditions. Fix separately a learner,
including the price of a remembered association, the size of an attended item and the cost of moving one link.
A skill is a repeatable **guarded program with a proved effect**. Knowing how to execute it leaves a choice of when to use it.

## 1. Execution boundary

Write $p$ for the immutable raw prompt and reserve $P$ for paper capacity. Freeze the following before comparing libraries.
Use one deterministic interpreter, finite label and slot alphabets, word and instruction widths, entry convention,
and limits $(A,P,T,L)$. Larger widths or a different public layout constitute a different calibration.

- **Attention.** A fixed bank of at most $A$ tagged words contains the entry handles, operands, program counter,
  instruction latch, temporary results, active branch state and all continuations. Empty registers still count.
  A datum is a small unsigned token, null or one opaque occurrence handle. Only copying, identity comparison and
  the local actions below use handles. No arithmetic, token conversion or synthesis of a handle is possible.
  For $e$ entries require room in the handle alphabet for $e+T$ distinct observations plus null.
  Each tick introduces at most one new identity. Thus every run prefix, even on oversized raw input, admits consistent
  bounded-width names. These names are a representation bound on the trace, never a searchable history.
- **Paper.** Start with no cells. Each fresh cell has one label and a fixed number of initially empty named slots
  pointing only to owned cells. At most $P$ cells may be allocated. Reuse by overwriting labels or slots, one at a time.
  Blanking a cell neither refunds allocation nor clears other links. Unreachable scratch still counts.
  The answer is the inscription reachable from the submitted paper root. Any extra reachable marks must satisfy C1's format.
- **Clock.** Each instruction below takes one tick, including fetch and ordinary program-counter advance.
  The external meter stops before tick $T+1$. No clock, trace, allocator directory or implicit stack is readable.
  Overflow, illegal operands and insufficient space cost the attempted tick and stop unresolved. Timeout is unresolved too.
- **Library.** A single read-only bitstring of length at most $L$ fixes the entire learner, including initial dispatch,
  guards, constants, policies, code, tables and indexes. Start at the fixed first instruction with only the public entries
  and blank data registers. Every prompt-dependent choice must arise from execution. No external hint or free scheduler.

| One instruction | Effect |
| --- | --- |
| Copy or calculate | Copy one word or literal, or add or subtract two unsigned scalars without wraparound |
| Test or transfer | Conditional jump on equality or unsigned order, jump, call saving the next PC in a register, or return through one |
| Observe | Read one label or follow one named slot to its handle or null, on prompt or paper |
| Inscribe | Allocate one labelled cell, replace one owned label or set one owned slot to a handle or null |
| Probe | In one specified dense index, look up one bounded pair of scalar cues and return one token or miss |
| Stop | Submit one root without feedback, or signal unresolved |

Pay a descriptor per cue direction, one index slot per position (payload address or miss), and all stored payload bits.
Out-of-bounds cues and holes cost the same tick as hits. Testing the result costs another tick.
Payloads may be shared. A new direction still needs its own index or a paid computation.
Require disjoint code, descriptors, directional indexes and payload storage, with typed references checked at load time.
There is no other access to stored facts. Calls expose only the same register bank. Save a clobbered continuation
explicitly or forgo that call. Restoring assumptions, backing up data, locating an operand, attempting a guard,
and recomputing an erased value expand into these same actions.

**Firewall theorem.** For fixed calibration, image and raw prompt, C1 §3's Runtime No-Verdict-Channel Theorem
holds for all prefixes, including cost, failures and termination. Pair initial handles by entry.
Equal instructions on corresponding registers have identical control, scalar results and library responses.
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
Each entire image determines at most one total function. Partial runs give no extra functions.
A short algorithm for a large relation remains eligible if its execution fits. Counting gives no lower bound for any particular sum.

## 4. Replay calibration

Use $A=20$ words of 16 bits (15 opaque identity bits or a 12-bit token), $P=192$ cells with eight slots each,
$T=20\,000$ and $L=32\,768$ bits. Reserve 16 addressable registers including returns, one PC, two instruction words
and one probe temporary. Use the same space caps and $t=10\,000$, $\ell=16\,384$ per worked top-level skill.
These are illustrative engineering limits, without a claim of human calibration.

A 32-bit instruction has a six-bit opcode, up to three four-bit registers and a 12-bit literal or descriptor address.
A test instead fits a register, register or immediate operand and ten-bit target (operand mode in opcode).
Slots, labels and scalar second operands may be literals. A 32-bit index descriptor fits two five-bit dimensions and a 12-bit word offset.
Address a row-major index by base plus row times width plus column. Offsets count 16-bit words from the image start.
Use 16 bits per index position and 16 per payload. Thus an image reserving $C$ instruction slots with $D$ descriptors,
$K$ index positions and $V$ payloads costs exactly $32(C+D)+16(K+V)$ bits including unused code reservations.
A literal two-digit sum table for $10,\ldots,99$ already needs $8100\cdot16=129\,600$ payload bits with one stored result
per ordered pair. Even sharing equal results, a direct index alone exceeds $L$ and needs tiling.
A simultaneous carry instruction taking two attended digits per column needs $2m$ data registers at width $m$ before control.
It fails for $m>8$. Packing two arbitrary digit strings needs $\lceil 2m\log_2 10\rceil$ bits. A handle buys only local access.

Each example is a separate image for a task template. One entry points to the displayed question with slots for its fields.
Fix the image before seeing an instance. Using multiple routines together requires one charged image with its own dispatch.
Words run most significant first by successor. Names use one displayed token. All layout choices must pass C1 §3 independently.
Charge $B=5$ ticks for call, tag read, comparison, return and submission, reserving six instructions including failure.
The tag encodes only printed kind and roles. Reserve two registers for root and return, reusing a work register for the tag.
All guards below operate on the stated C1 slices. Malformed raw inputs still run without an admission signal.
Below, counts are conservative upper bounds. A block charged by its straight-line expansion uses at most that many code slots,
counting a loop body once for storage and every iteration for time. All loops include a final test. Helpers inline unless called.

### 4.1. Decimal columns

Store forward $(a,b)\mapsto a+b$ and product $(a,b)\mapsto ab$ as separate $10\times10$ tables.
Inverse $(a,v)\mapsto v-a$ uses $10\times19$, occupied exactly for $0\le v-a\le9$.
Their respective incremental sizes are $3232,3232,4672$ bits. Recall of $7+8=15$ or $15-7=8$ from already loaded
cues costs one probe each plus one miss test. For example $(7,16)$ hits while $(7,17)$ misses in the inverse direction.

- Reverse each operand into a paper stack. Follow its field and initialize the stack. Per digit test, read, push
  (allocate, set successor, move head), follow and jump. Cost $3+7m$ and $m$ cells. Pop with zero extension costs
  at most four (set zero, test, read and advance). Trim a result stack to canonical leading digit in at most six per cell
  (read, test, follow, test tail, move and jump). To canonicalize `007`, copy in order (follow, then test, read, append, follow and jump per digit, exit test)
  and trim to `7`. Zero coefficients contribute nothing. Handle the first digit separately by allocation and tail copy.
  This takes at most $B+2+7\cdot3+6\cdot3=46$ ticks, three cells and $C=32$ ($1024$ bits).
- Forward takes the recalled sum plus incoming $c$, sets $c'=0$, tests against ten and if necessary subtracts ten and sets $c'=1$.
  Inverse with known addend $a$ and displayed digit $s$ sets $v=s+10-c$. If $v<a+10$ take $c'=1$,
  otherwise subtract ten and take $c'=0$. Preset $c'=1$ before the test. Probe $(a,v)$. Both kernels cost at most nine ticks including the miss test.
  Each enforces $a+b+c=s+10c'$. The inverse chooses the unique $v\in[a,a+9]$ congruent to $s-c$.
  Weighting by powers of ten cancels internal carries. The inverse promise forces terminal carry zero.
  After $j$ columns, $\gamma$ restricts answers modulo $10^j$ to the written low digits, retaining the true sum or difference.
- Set output and carry to empty and zero. For $k$ columns until both stacks end pay
  $S(k)=2+k(2+8+9+3+1)+2+3+6(k+1)$ for initialization, tests, pops, kernel, push, jump,
  exit tests, leading carry push even for zero (forward only) and trim. Use two heads, output, two digits, carry and four temporaries.
  Reserve $C=96$ (six wrapper, two reverse blocks of ten and at most $S(1)=42$ for the loop code).

| Instance | Low to high $(\text{digit},c')$ | Answer | Cells at most | Ticks at most | Image bits |
| --- | --- | --- | --- | --- | --- |
| $47+58$ | $(5,1),(0,1)$ | $105$ | $4+3$ | $B+34+S(2)=110$ | $6304$ |
| $47+?=105$ | $(8,1),(5,1),(0,0)$ | $58$ | $5+3$ | $B+41+S(3)=146$ | $7744$ |
| $42-18$ | $(4,1),(2,0)$ solving $18+x=42$ | $24$ | $4+2$ | $B+34+S(2)=110$ | $7744$ |

For two-by-two multiplication reverse both words. Check length two on each stack by two follows and two null tests.
Pop each multiplier digit, copy the multiplicand head and initialize row and carry. Start the second row with a shift zero.
Per digit pop, probe and check, add carry, clear quotient, then repeat test, subtract ten, increment quotient and jump.
Append the remainder **units first** and retain quotient. Append costs at most three including tail maintenance.
Since $81+8=89$, eight iterations suffice. Unroll both rows and both digits, appending final carry only if positive.
One row costs at most $R=4+3+3+2(4+2+2+4\cdot8+1+3)+4=102$ ticks.
For $12\times13$, rows $36,120$ feed $[6,3],[0,2,1]$ to the adder. Inputs, rows and $0156$ before trim use $4+5+4=13$ cells.
Time is at most $B+34+8+2R+S(3)=351$. Keep the original heads, first row and current tail in four extra registers during row work.
Reserve $C=288$ since $6+20+8+2R+S(1)\le288$. With both forward and product tables this costs $15\,680$ bits.
Distributivity justifies the shifts. Any two-by-two input uses at most $4+7+5=16$ cells and $351-S(3)+S(4)=380$ ticks.

### 4.2. Through 100

Read a numeral into $n$ by a field follow, zero initialization and per digit test, read, five additions
($2n,4n,8n,10n,10n+d$), follow and jump, costing $N(m)=3+9m$. Build lists by allocating an opening bracket,
copying its tail and finally appending a closing bracket. Append costs three (allocate, link, advance), so framing costs five.
Call Emit on a copied number $1\ldots100$. Compare head to tail to decide comma. Handle 100 by three literal appends.
Otherwise count tens by repeated subtraction, skip a zero tens digit and append units. Including copy, call and return pay
$E=3+4+1+1+4\cdot9+1+1+6=53$ per number. Reserve 32 instructions for both paths including the call site.
Keep list head, tail, number, quotient, new cell and return in six registers.

**Batch sieve of Eratosthenes.** Store $(p,p^2)=(2,4),(3,9),(5,25),(7,49)$ as code literals in four unrolled passes.
After reading 100, make a one-row grid with labels $2,\ldots,100$. First cell, head copy and counter cost three,
then 98 iterations of test, append, increment and jump plus exit test cost $6\cdot98+1$.
Each pass sets cursor, position and next strike. For each position test end and target, follow successor, increment and jump.
On equality write zero even on repeats and add $p$ to target. Strike counts are $49+31+16+8=104$.
Read every cell, emitting nonzero labels. The least prime factor of any composite through 100 is in the four and strikes
from its square. Hence 74 distinct composites vanish from consideration and all 25 survivors are prime.
Paper is $99+46$ digits/labels plus 26 punctuation cells, totaling 171. Time is bounded by
$B+N(3)+4+6\cdot98+4(4+5\cdot99)+2\cdot104+5+2+5\cdot99+25E=4658$.
Readout uses cursor setup, test, read, zero test, follow and jump. Reserve $C=160$ ($5120$ bits),
covering wrapper 6, reader 12, grid 10, passes $4\cdot11$, framing 5, scan 7 and Emit 32.
Use four scan registers beyond Emit. The stored bases work because 11 squared exceeds the bound.

**Single decision.** Divide by setting $(r,q)=(n,0)$ and while $r\ge d$ subtract $d$, increment $q$ and jump.
Cost $D(n,d)=3+4\lfloor n/d\rfloor$. Reject $n<2$, skip bases $\ge n$, reject any exact division, otherwise accept.
At 97 the four literal bases yield quotients $48,32,19,13$ and remainders $1,1,2,6$.
One Boolean cell suffices and $T_{\rm run}\le B+N(2)+1+\sum_{d\in\{2,3,5,7\}}(2+D(97,d))+2=497$.
Reserve $C=80$ ($2560$ bits) for wrapper, reader, four blocks of nine and both answer exits. Three arithmetic registers suffice.

**Divisors.** Set $d=s=1$, loop while $s\le n$, divide, and on zero remainder emit $d$ and also $q$ if unequal.
Advance $s$ by $d$, increment $d$, add new $d$ to $s$ and jump, maintaining $s=d^2$.
Every pair has exactly one smaller-or-equal representative. At 84 nine divisions give
$(1,84),(2,42),(3,28),(4,21),(6,14),(7,12)$ as hits. Use $18+13=31$ cells and at most
$B+N(2)+5+3+\sum_{d=1}^9(7+D(84,d))+12E=1704$ ticks for both tests, optional equality test and advance.
Reserve $C=96$ ($3072$ bits) for wrapper, reader, framing, loop ($3+7+7$), Emit and second call site.
Five registers hold $n,d,s,r,q$ across Emit. The reader needs cursor, digit, $n$ and doubling temporary.
Through 100 both scans fit even allowing ten divisions of 403 ticks each, 20 emits and 81 output cells.

### 4.3. Euclidean witnesses

Use C1's symbolic templates. Follow and read each needed name for two ticks. The guard checks the template tag,
with the displayed givens guaranteed on its C1 slice. No coordinates, intersection test or theorem oracle is available.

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
With explicit cursor selection per child and parent relabel at discharge, $P_{\rm run}=3+12=15$,
$T_{\rm run}\le B+4+5+2(1+4+11+2)+4+1+1=56$, $C=64$ ($2048$ bits).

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
Require listed order along the wire for this guard. C1 well-formedness gives reciprocal links.
Build the matched chain on paper for nine allocations and 18 links (three root, one list, four heads, four owners, six mates).
Reuse registers after inspection. Root, two boundaries, two vertices, four ports and three temporaries suffice.

On the copy, fuse the first two listed green spiders when the first's sole output feeds the second's sole input.
This excludes any alternate path between them, preserving acyclicity and both external arity bounds.
Given both vertices and inner heads present, follow first and next, read and check both green labels, follow inner heads, check both singleton tails,
check mate identity and follow both exterior heads ($2+4+2+4+2+2=16$).
Phase labels $0,\ldots,3$ add modulo four in at most three ticks. Allocate a fresh spider, set both heads,
copy the second successor by follow and link, and install at root (six ticks).
For each exterior list, test, inspect mate and reciprocal by two follows and a comparison, relink owner,
follow successor and jump. With $d$ exterior ports pay $7d+2$ ticks, including $d$ wire endpoint reattachments via owner slots.
Reserve the same twelve working registers, reusing inner handles for the fresh vertex and cursor.
Contraction identifies the two basis indices, multiplying their phase factors. Thus the new spider has exactly the same tensor,
including scalar factors. In the trace $\pi/2+3\pi/2$ gives phase zero with $d=2$.
The unary zero spider is identity. For the other chain $H^2=\tfrac12\left(\begin{smallmatrix}2&0\\0&2\end{smallmatrix}\right)=I$ by exact cancellation.
In each matched chain set the boundary mates to each other and clear the root list (three ticks).
The bare wire preserves the whole map and strictly reduces vertex count. No other components are permitted by this chain guard.
Green uses ten cells and at most $B+34+27+16+3+6+16+3=110$ ticks. Hadamards use nine cells and $B+34+27+3=69$ ticks.
Reserve $C=128$ per image ($4096$ bits). The port loop exhibits linear work in degree even though C1 caps arities.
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
