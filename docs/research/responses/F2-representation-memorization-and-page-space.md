# F2 — Representation, table skills and written ink

> **About an earlier comparison.** This analyzes Lean definitions that have since been removed or cut down. The present comparison is in [InkDAG.lean](../../../src/lean/InkDAG.lean). “Current” and “existing” below refer to the earlier definitions, so check a claim against the present ones before relying on it.

**Draft · revision 2**

A decimal addition table for one output with 200 rows costs 200 deliberate units cold, two after learning its two carry cases, and 200 after learning every row separately. The carry can sit on either side of the sheet. The proposal charges for each piece coordinated at a single site. A whole familiar relation can serve as one piece.

On a common binary port, grouping four bits saves 39 ticks and five marks per block over two successive binary additions, including conversion. It takes 2,163 deliberate units to study cold against 35. A direct three-input binary method uses still less ink. These comparisons concern supplied programs under explicit learning and retrieval hypotheses.

## 1. Acquisition as a minimum partition

Fix common [machine](../../../src/lean/InkMachine.lean) limits, positive prices, task ports and menus. Write \(t,d,s,f\) for tick, deliberate unit, shared slot and private focus prices. The [modeling boundaries](../results/modeling-boundaries.md) leave transfer and coordination to the experiment.

**Identity.** For acquisition, identify directed row sets under one common permutation of the input columns, retaining arity, every glyph and the output. Offsets implement the interface. For execution and licensing keep exact offsets and complete token spelling. Rewiring can change what a program does.

**One lesson rule.** Freeze automatic keys from mastered outlines at entry. For a table \(T\) with \(k\) ports including its target, define \(a(T)\) as follows.

* An automatic table equal to the whole relation up to that symmetry gives zero.
* Otherwise partition the rows into the fewest pieces. Each piece is a raw row or a whole automatic table of the same arity, aligned by one permutation for that piece. Count each use once. An unfamiliar empty relation costs one.
* Groups by either operand, sum, doubles or carry all qualify. A piece bringing even one extraneous row cannot be used in that alignment. Overlapping groups require a disjoint selection. A one-row fact is an ordinary inference lesson, useful independently. In a larger join it occupies one place just like a raw row.

Lean builds partitions by concatenation, row reordering and adjacent column exchanges. A join charges each child at least one, so any bracketing sums the leaf counts. Column permutations distribute through concatenation. Thus each trained leaf is used intact, and conversely every such partition yields a derivation. Canonical target rows are distinct, so multiplicities forbid double coverage. Empty leaves never improve a nonempty optimum. Adjacent exchanges generate every permutation by moving each desired column into place in turn. Replacing prior tables independently by equivalent ones preserves derivations by substitution in both directions. This symmetry concerns table demand alone. Surrounding guards, callable fragments and movement still depend on the program.

Use \(a\) in both direct work and private load in [SkillModel](../../../src/lean/SkillModel.lean). An unfamiliar guard and body pair costs one, an automatic pair zero. Motion has no key. Standalone table investment and peak are
\[
 I=(k+1)t+a d,\qquad P=ks+a f.
\]
Suspended frames add their own load. Simultaneous coordination of the pieces is a modeling hypothesis. Sequential instructions take a maximum for load and sum for work. All sites count, even inside unentered loops. Only a new lesson can use newly gained familiarity. Candidates supply no partition or price. Minimization specifies ideal study demand and may be expensive to compute.

### What a cap forces

If all automatic tables of this arity have at most \(b\ge1\) rows, a derivation of cost \(a\) covers at most \(b\max(1,a)\) rows. Induct on the derivation, adding the two bounds at a join. For \(r>b\) this forces \(a\ge\lceil r/b\rceil\). With only singleton preparation the exact cost for \(r>1\) is \(r\), even after studying every alternative output for every cue. This covers both 1,000 one-input facts and 1,024 ten-input facts. A cap below \(ks\) bars the site. Otherwise put \(c=\lfloor(C-ks)/f\rfloor\). One lesson increases the maximum size at that arity, starting the bound at one, by at most a factor \(\max(1,c)\). A larger carrier cannot evade the peak.

**Cumulative bound from empty mastery (paper proof).** For a nonempty target, start at its first occurrence up to symmetry and follow minimizing partitions backward. Trace each trained piece to the first prior site teaching it up to symmetry, counting a shared site just once. This finite dependency graph has \(h\) sites with positive counts \(p_i\le c\) in study order. Let \(g\) count distinct pairs of output and input multiset among target rows. Each such pair needs a raw occurrence and each nonroot site needs a reference. All sites have the same arity. Hence
\[
 r\le\prod_i p_i\le c^h,\qquad
 \sum_i p_i\ge g+h-1,\qquad
 I\ge h(k+1)t+(g+h-1)d.
\]
The product follows by bounding the largest available piece successively. Multiple references each count. The bound concerns learning this relation. A different algorithm earns its own trace.

For \(g=r>1\), including all one-input tables of that size, \(c<2\) is impossible. For \(c\ge2\) the least site count is \(h=\lceil(r-1)/(c-1)\rceil\). Teach up to \(c\) rows, then the preceding group with up to \(c-1\) new rows at a time. This attains both the site and investment bounds.

A linear investment bound in raw rows would be false across growing limits. Take ten ordered pairs of input columns with values 01 and a constant output. Teach two rows differing by reversal of the first pair. At each subsequent step unite the preceding group with its copy exchanging the next pair. Ten sites with two pieces each yield 1,024 rows. With any number of pairs the same construction doubles the row count at each site within sufficiently large common limits. This is genuine reuse under the proposed symmetry. The price grants free realignment of a whole association and measures no permutation description length.

### Retrieval and ink

Require a blank target and every input present. The empty tuple is complete. Return a glyph exactly when the complete tuple's output set is a singleton. Missing support, conflict, a blank operand or an occupied target causes failure. Index the listed rows by complete cue, storing a conflict flag for a second distinct answer. A trie with fixed-alphabet direct transitions needs at most one new node per operand per row. One transition per sampled input, a freshness sample and a deposit give \(k+1\) ticks with \(k\) shared slots. This assumes indexed recognition with terminal status available on arrival. Rows determine the index. Physical index construction time and storage are outside this learner model. The Lean filter specifies the answer without a host running-time guarantee. Rival fan counts other fluent menu methods.

**Written marks** are additive across assessments. A successful fill contributes one, motion and control zero. Suspension preserves counts. Induction on successful evaluation gives exactly that many fresh sites, since each fill changes only a blank and body and continuation run in sequence. On one finite display, final and peak occupied sites equal initial support plus marks. Study has a symbolic outline and contributes zero physical marks. Along a demand path, writes of 10 and 50 consume 60 marks, while 40 and 40 consume 80. With inputs of size 100 and 20 the respective peak occupancies are 110 and 140. Occupancy is a separate observation. A diagonal of \(n\) deposits still costs \(n\) marks even in a bounding box of area \(n^2\). No finite-sheet fit follows.

## 2. Integration and certification

A key is automatic exactly when it occurs directly in a mastered outline. A method is licensed through a nonempty complete spelling inside a mastered carrier and membership in the shared menu. The machine supplies a demand function of automatic keys that decreases weakly under inclusion and vanishes on known keys. The same function prices direct sites and distinct keys in each frame. Investment, work, fan and marks add. Study peak and live load take maxima. Use the ordinary peak projection, `measure`, `toInterpreter`, `toPortCandidate` and `Contracts.compile` with arbitrary entrants.

* Equal fluent closures for ideals give equal automatic keys by containment, hence identical measures and interpreter behavior. Equal demands alone need not confer equal licenses. All direct keys and suspended guards of a licensed Ink run are automatic by accounting and containment. Splitting a trace at a fixed mask conserves work, peak and marks. Study order can change investment and frontiers.
* Each successful run fits its outline's live load at the same mask. Iteration can increase both work and ink without bound. A single accepted call is insufficient. `PassNode` fixes a method before quantifying over inputs. `passNode_total` and `totalAt_iff_solves` connect passage to full-domain correctness.
* For an ideal entrant, readiness tests each prescribed lesson whenever offered at any cap-reachable state. Take the one-input chain above with \(c=2\), starting with two rows and ending with at least three. Offer only the full method on a functional table's supported cues. With a blank target and a limit accepting all charges, the chain delivers from empty at \(2s+2f\). Every cover matters because omitting the immediate predecessor leaves at least three pieces. With the same vertices and no order, a successful study sequence exists but the required final vertex is offered cold at entry. Readiness fails. No smaller vertex spells it. For a general enabling cover, every ancestor must fit at its own prior state. Antitonicity then gives reachability both with and without the cover tail and through the target with it.

## 3. Cross-base constructions

Use only unit moves, finite tables and occupancy sweeps. Expand every fixed repetition in the code and list all valid input tuples for each specified local output, reordering columns and rows canonically. Freeze one sufficiently rich alphabet for each comparison. A binary port can restrict the external display to two glyphs. A machine with only two glyphs cannot hold a decimal digit in one cell.

There is a control limit. From equal cursor and occupied support, two successful runs of the same program fill the same sites in order. Induct on the evaluations. A successful fill always adds its designated fresh target, and tests and retests see only occupancy. Consequently no program can produce two different required unary lengths with blank tails from the same initial shape and cursor. The following ports allow fixed widths or shape-determined output.

### Separating digit density from conversion

Write \(A_B=2B^2\) for the rows in each directed two-digit addition table with a carry bit. At native radix \(B\ge2\), representing all values below \(M>1\) at a fixed width requires \(n_B=\lceil\log_B M\rceil\) digits by counting strings and positional expansion. For two padded operands with a low-word result, one seeded carry, an occupied-digit sweep, two output fills per column and one unit move, work is \((4+14n_B)t\) and new ink \(1+2n_B\). The seed is a nullary constant (two ticks), exit two ticks. Study costs \(16t+(2+2A_B)d\) and peaks at \(5s+(1+A_B)f\). The two other bindings are seed and guard. Thus a larger base with fewer columns saves both resources at increased cold investment and peak. Width ties give no such savings. These are different native displays, so this calculation alone cannot witness a common-port improvement.

### A common binary port with exact costs in both directions

Fix \(m\ge2\) and \(B=2^m\). Use the mathematical task on tuples \((n,x,y,z)\) with positive \(n\) divisible by \(m\) and \(0\le x,y,z<2^n\). Return \((x+y+z)\bmod 2^n\). This is an unbounded word arithmetic task. For several group widths use multiples of their least common multiple. Display exactly \(n\) low-bit-first columns numbered from zero, rows 0, 1, 2 for the operands. Require exactly the \(n\) result bits on row 3 with blank tail. The submission convention can return a word with its length, invalid for malformed ink, and acceptance checks length and value. There is no summing, regrouping or padding in readout. Start at the origin. Use the same alphabet of at least \(B\) glyphs, radius at least \(\max(10,m)\), arity at least \(\max(5,m+1)\), row bound at least \(\max(24,2B^2)\). All unspecified sites start blank.

Use stride \(p=1\) for native and \(p=m\) for grouped. The following describes finite expanded code, with no calls to an arithmetic oracle.

1. Deposit zero at \((-p,8)\) and \((-p,10)\) with two nullary tables. Sweep while the cursor site is occupied.
2. In the grouped body only, for each input row write its next \(m\) bits as one digit at the current column in rows 4, 5, 6 respectively. Each table lists every bit tuple with target \(\sum_{i<m}2^i b_i\). In the native body read the original bits directly.
3. Add the first two digits and the previous row-8 carry. Write residue and quotient modulo the working radix to rows 7 and 8. Add the row-7 digit, third operand and previous row-10 carry analogously to rows 9 and 10, using row **3** in place of row 9 for native output. Each output is a separate table on the same three operands, using the carry at horizontal offset \(-p\). The directed rows list exactly the two carries and all digit pairs, with quotient meaning floor division. The most significant outgoing carries are written and charged.
4. In the grouped body write the \(m\) bits of row 9 to row 3 at offsets \(0,\ldots,m-1\), one \(B\)-row table per bit. Move east \(p\) unit steps in either body. Return and retest.

All table row lists are canonically sorted after assigning operands to physical offsets. All reads are complete and the target is fresh by construction. At column \(jp\), put \(R=2^p\). The first \(j\) intermediate digits encode \((x\bmod R^j+y\bmod R^j)\bmod R^j\), with their outgoing carry giving the quotient of that truncated sum by \(R^j\). The second chain does the same for the intermediate low word and the low part of \(z\). This holds initially by the seeds. Euclidean division of each next digit sum establishes both recurrences, and unpacking is inverse to packing on every tuple. The low \(jp\) output bits are therefore exact even if the first addition overflowed. The rank \(n/p-j\) decreases on return. At zero rank the first blank exits and the tail is unchanged. This gives a successful finite fuel witness for every input, without an input-width bound on study.

Let \(N=n/m\). The following rows are counts before prices. The final test is outside the iterations.

| Component | Native per bit, ticks / writes | Grouped per block, ticks / writes |
|---|---:|---:|
| Input conversion | 0 / 0 | \(3(m+2)\) / 3 |
| Two sum and carry pairs | 20 / 4 | 20 / 4 |
| Output conversion | 0 / 0 | \(3m\) / \(m\) |
| Motion, true test and return | 4 / 0 | \(m+3\) / 0 |
| Both seeds and exit, once per call | 6 / 2 | 6 / 2 |

In a cold outline each sweep has one test and one return, with its body once. Each packer and each projection has \(B\) rows. The two seeds and guard add three. Thus
\[
 D_m=3+3B+4A_B+mB.
\]
For a one-vertex course from empty mastery on each side, take a shared menu containing both complete methods. Neither complete sweep occurs inside the other. Thus fan is zero. With a single enclosing sweep the shared return slot and guard focus persist throughout the body.

| Coordinate | Native | Grouped |
|---|---:|---:|
| Investment | \(28t+35d\) | \((33+7m)t+D_md\) |
| Acquisition peak | \(5s+9f\) | \(\max((m+2)s+(B+1)f,\ 5s+(1+A_B)f)\) |
| Execution work | \((6+24n)t\) | \((6+(7m+29)N)t\) |
| Live | \(5s\) | \(\max(m+2,5)s\) |
| Fan | 0 | 0 |
| New ink | \(2+4n\) | \(2+(m+7)N\) |

The initial \(3n\) marks are common. Unpacking peaks at \(3s+(B+1)f\), below the arithmetic peak. The native binding count is \(3+4A_2\). Grouping saves work iff \(17m>29\), ink iff \(3m>7\). At \(m=2\) it saves work but spends more ink. At \(m=3\) it saves both with equal live. At \(m=4\) the study bill is \(61t+2163d\), peak \(\max(6s+17f,5s+513f)\), work \(57t\) against \(96t\) per four bits, ink 11 against 16. Base 16 also spends one extra shared slot. Comparing two grouped methods, the per-bit slopes are \(7+29/m\) and \(1+7/m\), both strictly decreasing while the cold bill grows.

**Two separators.** Use a singleton cohort with empty mastery and a terminal request with downward coordinate bounds equal to one side's table as a function of the logged input. Set its cap to that side's peak. That course studies its sole vertex and passes, including readiness. The other must study its sole vertex to gain any menu method. The native limit excludes grouped investment, and the grouped limit excludes native work for all \(m\ge2\). This proves incomparability for tests admitting both observations. No method selection after seeing the input is used.

With a separate external scalar budget valuing investment and execution work equally and ink at \(\lambda\ge0\) per mark, for \(q\) calls of the same width and sufficient peak and live caps, grouping is strictly cheaper exactly when
\[
 qN[t(17m-29)+\lambda(3m-7)]>(5+7m)t+(D_m-35)d.
\]
Each call repeats conversion and pays for every mark. This inequality gives no unrestricted dominance.

**Try a stronger native method.** Seed zero at \((-1,8)\), sweep east with output on row 3 and use a single row-8 carry in \(\{0,1,2\}\) for three bits. The sum is at most five, so this set is closed. Two five-port fills, one move, test and return cost 16 ticks and two marks per bit. One seed and exit give \(4+16n\) ticks and \(1+2n\) marks. Each table has \(3\cdot 8=24\) rows. Study costs \(18t+50d\), peak \(6s+25f\), live \(6s\). At \(m=4\) grouping still saves ticks for positive multiples of four, but loses on ink. The common alphabet admits this rival. It can be added to all menus without becoming fluent in either one-vertex course. This example rules out inferring a general page advantage from digit count alone.

### Decimal arithmetic through a binary port

Here is a separate fully local construction so that the power-of-two example does not assume decimal conversion away. Take \(n=3q,\ q\ge1\), two nonnegative \(n\)-bit operands with sum below \(2^n\), task ordinary addition. Inputs occupy \(x=1,\ldots,n\) low bit first on tracks 0 and 1, output must occupy \(x=-1,\ldots,-n\) low bit first on track 0 with blank further tail. Start at \((1,0)\). A band has six tracks, with track \(i\) at vertical coordinate \(6j+i\) in band \(j\). Use ten glyphs, radius seven, arity four and row bound 200 or larger. The signed coordinates distinguish input from output. All other sites start blank. Read only the negative half of track 0 as a word with length, rejecting malformed answers.

**Forward.** Seed decimal carry zero at \((1,-1)\). Sweep east on track 0 and step west once to the high bit. While the cursor on track 0 is occupied, let \(w=n-3j\) be the invariant current width and \(\ell=w-3\). Widths and indices here describe cursor positions for the proof, never machine variables.

* For each word write the value of its high three bits at \(x=w-2\) on tracks 2 and 3 respectively. It is below ten. Move three west. While track 0 is occupied, process the current bit \(b\) of each word with its remainder \(r\) one column to the east. Write \((2r+b)\bmod10\) on the corresponding remainder track and \(\lfloor(2r+b)/10\rfloor\) on the same word's input track one band below. Move west. Each result uses a separate two-input table. This visits \(\ell\) bits and ends at \(x=0\).
* At \(x=1\) the two remainders are decimal digits, including when \(\ell=0\). Add them with the preceding band’s carry at that column, depositing decimal sum and carry on tracks 4 and 5 at \(x=1\). From the unchanged cursor at \(x=0\), move six south and one east, sweep east along the new track 0 and step west. This ends at the next high bit or \(x=0\) for an empty quotient.

Long division is exact by the prefix recurrence \(2(10Q+r)+b\). The three leading quotient bits are zero, and the next row contains exactly \(\ell\) bits including leading zeros. After \(q\) bands the operands have been divided by \(10^q>2^n\). The sum fits, so the last decimal carry is zero. Track 4 now holds \(q\) padded decimal digits in increasing significance down the page.

**Backward.** At \(x=0\) on track 0 of band \(q\), sweep while the preceding band's digit at relative offset \((1,-2)\) exists. In band \(j+1\) the negative side of track 0 contains the higher prefix of the sum in \(\ell=n-3(j+1)\) bits. Copy that decimal digit to \(x=0\) on track 2 of the current band. Sweep while there is a bit one west on track 0. Given that bit \(b\) and current track-2 carry \(c\), write \((10b+c)\bmod2\) one west on track 0 of the preceding band and \(\lfloor(10b+c)/2\rfloor\) one west on current track 2. Move west. At the end write the three low-to-high bits of the remaining carry in the next three western sites on the new binary row. These three one-input tables only need cases 0 through 7. Move three west and six north, then sweep east over the new bits to \(x=0\).

Indeed the new prefix is \(\lfloor(x_{\rm in}+y_{\rm in})/10^j\rfloor<2^{n-3j}\), so the residual after \(\ell\) bits is below eight. The carry within the sweep never exceeds nine. This implements Horner evaluation \(10H+\text{digit}\) using only fresh targets. Negative columns avoid the forward region, and track 2 at column zero was unused. At band zero the guard samples \((1,-2)\), distinct from the seed, and exits. Both outer loops take \(q\) iterations. All inner scans have finite occupied runs followed by a blank. The output has the prescribed width and no further bits.

**Audit of conversion.** An occupied run of length \(u\) with a one-step body costs \(4u+2\). Put \(L=\sum_{j=0}^{q-1}(n-3j-3)=3q(q-1)/2\).

| Interval | Ticks | Writes |
|---|---:|---:|
| Seed, initial high-bit search, west step and two outer exits | \(2+4n+2+1+4\) | 1 |
| Forward band | \(13+(20\ell+2)+10+(10+4\ell)+3\) | \(4+4\ell\) |
| Backward band | \(3+(12\ell+2)+9+9+(4(\ell+3)+2)+3\) | \(4+2\ell\) |

Forward starts with two five-tick fills and three moves. Four four-tick fills, one move and loop overhead give 20. Repositioning costs eight moves plus a scan. Backward starts with a three-tick copy. Two four-tick fills, one move and loop overhead give 12. The three high bits cost nine ticks and repositioning uses nine moves before the scan. Totals are \(9+4n+78q+40L\) ticks and \(1+8q+6L\) fresh cells. Even a short final decimal register can require quadratic conversion ink.

The cold outline has seven guards. The initial west step counts separately. Its ticks are
\[
 2+4+1+(13+20+10+12+3)+(3+12+9+9+4+3)=105.
\]
Count the guards, seed, two packers, six mixed tables, two adders, copy and three projections. Investment is
\[
 105t+(7+1+2\cdot8+6\cdot20+2\cdot200+10+3\cdot8)d=105t+578d.
\]
The adders peak at \(5s+201f\), nested mixed steps at \(5s+22f\). Live is \(5s\). The second quotient target is at \((0,7)\) relative to the cursor. The six-track band spacing therefore requires radius seven in this layout. Both constructions assume the stated width divisibility. Neither supplies a partial-block phase.

### Unary and amortization

A unary input of \(u\) tallies already occupies \(u\) cells. Consider unary doubling with two output tracks interpreted as two consecutive tallies per occupied column. Sweep east from the origin over contiguous input on row 0, placing output on rows 1 and 2. Two nullary fills, one move and loop overhead cost \(8u+2\) ticks and \(2u\) new cells. The required output alone forces those \(2u\) writes. A working base cannot compress that obligation. This port fixes the two-track convention for everyone.

For a fixed port and a repeated internal operation, let \(C_T,C_P\) be measured extra conversion ticks and deposits including positioning, and let \(\Delta_T,\Delta_P\) be the native minus converted internal costs per repetition, including routing. For additive identical segments on one write-once sheet the exact tests are \(h\Delta_T>C_T\) and \(h\Delta_P>C_P\). If either saving is nonpositive, a positive corresponding overhead cannot be recovered. For variable widths sum the actual segment differences. Reuse is available only within the same execution with the converted data still accessible. A sequence of independent calls cannot amortize conversion through mastery. Nor does a unary display alone guarantee convertibility back to an exact unary tail under occupancy-only control.

## Scope of verification and open questions

The delta checks the six-coordinate ordered cost, Ink lawfulness, measure antitonicity, both fluency invariance theorems, enabling reachability, frontier readiness, interpreter and candidate exactness, and totality against the real port contract. The table proofs establish existence and optimality of the minimum, transfer, symmetry under arbitrary sequences of adjacent exchanges and row permutations, the size and singleton bounds, the standalone bill and the carrier peak. The machine, prices and ports are common experimental inputs. The abstract laws alone would allow an uninformative machine.

The separate arithmetic unit checks the listed decimal offsets and port distinctness, the binary offset range, local arithmetic, packing, width shrinkage, schedule totals and selected cold counts. The program invariants, correspondence of those schedules with execution, cumulative dependency count, support accounting and separating tests are paper arguments. Full Lean proofs linking concrete programs to `Ink.eval` and compiled passage remain open. The empirical questions are whether whole-group realignment is free, whether integration requires simultaneous attention, and over which limits indexed recognition is credible.

## Appendix A. Exact core delta

Use the five files in `src/lean/` at `37a4d5a501e8663d2dc214bf29df266ff62f5ddc`. Copy them to a fresh temporary directory. Apply this zero-context unified diff there with `patch -p0` and save Appendix B as `Arithmetic.lean`. With `LEAN_PATH=.`, run `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 lean -DwarningAsError=true -o NAME.olean NAME.lean` there for Order, Comparison, TaskContract, SkillModel, InkMachine and Arithmetic in that order. All six units use only Std and the listed local imports. The core and application are separate.

```diff
--- SkillModel.lean
+++ SkillModel.lean
@@ -11 +11 @@
-/-- An interval's ticks, direct binding, shared slots, and private activation frames. -/
+/-- An interval's ticks, direct binding, shared slots, private activation frames and mark count. -/
@@ -16,0 +17 @@
+  marks : Nat
@@ -27,0 +29,3 @@
+  demand : (Key → Prop) → Key → Nat
+  antitone : ∀ {a b : Key → Prop}, (∀ k, a k → b k) → ∀ k, demand b k ≤ demand a k
+  automatic : ∀ (a : Key → Prop) k, a k → demand a k = 0
@@ -58 +62 @@
-/-- Work, simultaneous live load, and cue fan for one activity. -/
+/-- Work, simultaneous live load, cue fan and marks for one activity. -/
@@ -63,2 +67,3 @@
-
-/-- Cumulative study investment and peak, and assessment work, load, and fan. -/
+  marks : Nat
+
+/-- Cumulative study investment and peak, and assessment work, load, fan and marks. -/
@@ -70,0 +76 @@
+  marks : Nat
@@ -75,3 +81,3 @@
-def zero : SkillCost := ⟨0, 0, 0, 0, 0⟩
-
-/-- Work and fan accumulate, while concurrent load takes the larger peak. -/
+def zero : SkillCost := ⟨0, 0, 0, 0, 0, 0⟩
+
+/-- Work, marks and fan accumulate, while concurrent load takes the larger peak. -/
@@ -80 +86,2 @@
-    first.work + second.work, max first.live second.live, first.fan + second.fan⟩
+    first.work + second.work, max first.live second.live, first.fan + second.fan,
+    first.marks + second.marks⟩
@@ -85 +92,2 @@
-    first.work ≤ second.work ∧ first.live ≤ second.live ∧ first.fan ≤ second.fan
+    first.work ≤ second.work ∧ first.live ≤ second.live ∧ first.fan ≤ second.fan ∧
+    first.marks ≤ second.marks
@@ -88,4 +96,4 @@
-def studyCharge (effort : Effort) : SkillCost := ⟨effort.work, effort.live, 0, 0, 0⟩
-
-/-- Assessment contributes work, live load, and fan. -/
-def assessCharge (effort : Effort) : SkillCost := ⟨0, 0, effort.work, effort.live, effort.fan⟩
+def studyCharge (effort : Effort) : SkillCost := ⟨effort.work, effort.live, 0, 0, 0, 0⟩
+
+/-- Assessment contributes work, live load, fan and marks. -/
+def assessCharge (effort : Effort) : SkillCost := ⟨0, 0, effort.work, effort.live, effort.fan, effort.marks⟩
@@ -97,2 +105,2 @@
-  zero_add := by rintro ⟨_, _, _, _, _⟩; simp [zero, add]
-  add_zero := by rintro ⟨_, _, _, _, _⟩; simp [zero, add]
+  zero_add := by rintro ⟨_, _, _, _, _, _⟩; simp [zero, add]
+  add_zero := by rintro ⟨_, _, _, _, _, _⟩; simp [zero, add]
@@ -103 +111 @@
-    rintro _ _ _ ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
+    rintro _ _ _ ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩
@@ -105 +113 @@
-      Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›⟩
+      Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›⟩
@@ -107 +115 @@
-    rintro _ _ _ _ ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
+    rintro _ _ _ _ ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩
@@ -110 +118 @@
-      by omega, Nat.add_le_add ‹_› ‹_›⟩
+      by omega, Nat.add_le_add ‹_› ‹_›, Nat.add_le_add ‹_› ‹_›⟩
@@ -128,0 +137,7 @@
+/-- Deliberate demand against the automatic keys at entry. -/
+def cold (mastered : MasteryState Program) : Key → Nat :=
+  computation.demand (easy computation mastered)
+
+noncomputable def momentWork (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
+  weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold computation mastered)).getD 0
+
@@ -130,9 +145 @@
-/-- A cold key requires one deliberate binding. -/
-noncomputable def cold (mastered : MasteryState Program) (key : Key) : Nat :=
-  if easy computation mastered key then 0 else 1
-
-private noncomputable def momentWork (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
-  weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold computation mastered)).getD 0
-
-open Classical in
-private noncomputable def momentLive (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
+noncomputable def momentLive (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
@@ -145 +152,2 @@
-    trace.foldr (fun moment peak => max (momentLive computation weights mastered moment) peak) 0, 0⟩
+    trace.foldr (fun moment peak => max (momentLive computation weights mastered moment) peak) 0, 0,
+    (trace.map Moment.marks).sum⟩
@@ -197,4 +205,2 @@
-  have coldBelow key : cold computation later key ≤ cold computation earlier key := by
-    by_cases known : easy computation earlier key
-    · simp [cold, known, easy_mono computation grows known]
-    · simp [cold, known]; split <;> omega
+  have coldBelow := computation.antitone (a := easy computation earlier)
+    (b := easy computation later) (fun _ => easy_mono computation grows)
@@ -208 +214 @@
-    | some key => simpa using coldBelow key
+    | some key => simpa [cold] using coldBelow key
@@ -231 +237 @@
-private theorem live_le_iff (mastered : MasteryState Program) (trace : Trace Key) (bound : Nat) :
+theorem live_le_iff (mastered : MasteryState Program) (trace : Trace Key) (bound : Nat) :
@@ -585,2 +591 @@
-    funext key
-    simp only [cold, propext (sameEasy key)]
+    exact congrArg computation.demand (funext fun k => propext (sameEasy k))
--- InkMachine.lean
+++ InkMachine.lean
@@ -53,4 +52,0 @@
-/-- Each sampled operand must match its column or be blank. -/
-def agrees (samples : List (Option (Glyph limits))) (columns : List (Glyph limits)) : Bool :=
-  (samples.zip columns).all fun (observed, glyph) => observed.isNone || observed == some glyph
-
@@ -65,2 +61,2 @@
-  let samples := table.inputs.map (sample board)
-  let support := table.rows.filter fun row => agrees samples row.2
+  let samples ← table.inputs.mapM (sample board)
+  let support := table.rows.filter fun row => samples == row.2
@@ -85,3 +81,3 @@
-def walk : Event limits := ⟨1, none, 0, []⟩
-
-/-- Inference samples the ports, scans every row, and deposits the resulting glyph. -/
+def walk : Event limits := ⟨1, none, 0, [], 0⟩
+
+/-- Inference samples the ports, recognizes a complete cue, and deposits the resulting glyph. -/
@@ -91 +87 @@
-  ⟨ports + ports * table.rows.length + 1, some key, ports, [[key]]⟩
+  ⟨ports + 1, some key, ports, [[key]], 1⟩
@@ -96 +92 @@
-  ⟨2, some key, 1, [[key]]⟩
+  ⟨2, some key, 1, [[key]], 0⟩
@@ -105 +101 @@
-  ⟨1, none, 1, [[Code.sweep guardOffset body .stop]]⟩
+  ⟨1, none, 1, [[Code.sweep guardOffset body .stop]], 0⟩
@@ -148,0 +145,138 @@
+abbrev Row (L : Limits) := Glyph L × List (Glyph L)
+
+-- Exchange adjacent inputs at depth i, acting uniformly on every row.
+def exchange {α : Type} : Nat → List α → List α
+  | 0, a :: b :: xs => b :: a :: xs
+  | i+1, x :: xs => x :: exchange i xs
+  | _, xs => xs
+
+def turn (i : Nat) (r : Row limits) : Row limits := (r.1, exchange i r.2)
+
+inductive Assembly (known : Code limits → Prop) (width : Nat) :
+    List (Row limits) → Nat → Prop where
+  | raw (rs) (small : rs.length ≤ 1) : Assembly known width rs 1
+  | trained (t : Table limits) (size : t.inputs.length = width)
+      (seen : known (.inferAt t .stop)) : Assembly known width t.rows 0
+  | join {xs ys a b} (left : Assembly known width xs a) (right : Assembly known width ys b) :
+      Assembly known width (xs ++ ys) (max 1 a + max 1 b)
+  | reorder {xs ys a} (h : Assembly known width xs a) (p : xs.Perm ys) :
+      Assembly known width ys a
+  | swap {xs a} (h : Assembly known width xs a) (i : Nat) :
+      Assembly known width (xs.map (turn i)) a
+
+variable {A B : Code limits → Prop} {w n : Nat} {rs : List (Row limits)}
+
+theorem transfer (h : Assembly A w rs n)
+    (move : ∀ t : Table limits, t.inputs.length = w → A (.inferAt t .stop) →
+      Assembly B w t.rows 0) : Assembly B w rs n := by
+  induction h with
+  | raw rows small => exact .raw rows small
+  | trained t size seen => exact move t size seen
+  | join _ _ l r => exact .join l r
+  | reorder _ p ih => exact .reorder ih p
+  | swap _ i ih => exact .swap ih i
+
+theorem fromRows (A : Code limits → Prop) (w : Nat) (rs : List (Row limits)) :
+    Assembly A w rs (max 1 rs.length) := by
+  induction rs with
+  | nil => exact .raw [] (by simp)
+  | cons r tail ih =>
+    cases tail with
+    | nil => exact .raw [r] (by simp)
+    | cons s rest =>
+      have h := Assembly.join (.raw [r] (by simp)) ih
+      rw [show max 1 1 + max 1 (max 1 (s :: rest).length) =
+        max 1 (r :: s :: rest).length by simp; omega] at h
+      exact h
+
+private theorem least {p : Nat → Prop} (h : ∃ i, p i) :
+    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
+  obtain ⟨i, hi⟩ := h
+  induction i using Nat.strongRecOn with
+  | ind i ih =>
+    by_cases lower : ∃ j, j < i ∧ p j
+    · obtain ⟨j, lt, hj⟩ := lower
+      exact ih j lt hj
+    · exact ⟨i, hi, fun j hj => Nat.le_of_not_gt fun lt => lower ⟨j, lt, hj⟩⟩
+
+noncomputable def load (A : Code limits → Prop) (w : Nat) (rs : List (Row limits)) :=
+  (least (p := Assembly A w rs) ⟨_, fromRows A w rs⟩).choose
+
+theorem optimum (A : Code limits → Prop) (w : Nat) (rs : List (Row limits)) :
+    Assembly A w rs (load A w rs) ∧ ∀ j, Assembly A w rs j → load A w rs ≤ j :=
+  (least (p := Assembly A w rs) ⟨_, fromRows A w rs⟩).choose_spec
+
+open Classical in
+noncomputable def demand (A : Code limits → Prop) : Code limits → Nat
+  | .inferAt t .stop => load A t.inputs.length t.rows
+  | k => if A k then 0 else 1
+
+theorem demand_antitone (grow : ∀ k, A k → B k) (k : Code limits) :
+    demand B k ≤ demand A k := by
+  unfold demand
+  split
+  · exact (optimum B _ _).2 _ (transfer (optimum A _ _).1
+      (fun t size seen => .trained t size (grow _ seen)))
+  · split <;> split <;> grind
+
+theorem demand_automatic (A : Code limits → Prop) (k : Code limits) (h : A k) :
+    demand A k = 0 := by
+  unfold demand
+  split
+  · exact Nat.eq_zero_of_le_zero ((optimum A _ _).2 0 (.trained _ rfl h))
+  · simp [h]
+
+theorem exchange_twice {α : Type} (i : Nat) (xs : List α) :
+    exchange i (exchange i xs) = xs := by
+  induction i generalizing xs with
+  | zero =>
+    match xs with
+    | [] | [_] | _ :: _ :: _ => rfl
+  | succ i ih => cases xs <;> simp [exchange, ih]
+
+theorem load_reorder (A : Code limits → Prop) (w : Nat) {xs ys : List (Row limits)}
+    (p : xs.Perm ys) : load A w xs = load A w ys :=
+  Nat.le_antisymm ((optimum A w xs).2 _ ((optimum A w ys).1.reorder p.symm))
+    ((optimum A w ys).2 _ ((optimum A w xs).1.reorder p))
+
+theorem load_swap (A : Code limits → Prop) (w i : Nat) (xs : List (Row limits)) :
+    load A w xs = load A w (xs.map (turn i)) := by
+  refine Nat.le_antisymm ((optimum A w xs).2 _ ?_)
+    ((optimum A w _).2 _ ((optimum A w xs).1.swap i))
+  have twice : turn (limits := limits) i ∘ turn i = id := by
+    funext r
+    simp [Function.comp, turn, exchange_twice]
+  simpa [List.map_map, twice] using ((optimum A w (xs.map (turn i))).1.swap i)
+
+theorem assembly_bound {b : Nat} (pos : 1 ≤ b)
+    (prior : ∀ t : Table limits, t.inputs.length = w → A (.inferAt t .stop) → t.rows.length ≤ b)
+    (h : Assembly A w rs n) : rs.length ≤ b * max 1 n := by
+  induction h with
+  | raw rows small => simpa using Nat.le_trans small pos
+  | trained t size seen => simpa using prior t size seen
+  | join l r ih jh =>
+    rw [List.length_append, Nat.max_eq_right (by omega), Nat.mul_add]
+    exact Nat.add_le_add ih jh
+  | reorder _ p ih => rwa [← p.length_eq]
+  | swap _ _ ih => simpa using ih
+
+theorem jump_bound (A : Code limits → Prop) (t : Table limits) {b : Nat} (pos : 1 ≤ b)
+    (prior : ∀ u : Table limits, u.inputs.length = t.inputs.length →
+      A (.inferAt u .stop) → u.rows.length ≤ b) (larger : b < t.rows.length) :
+    t.rows.length ≤ b * demand A (.inferAt t .stop) := by
+  have h := assembly_bound pos prior (optimum A _ t.rows).1
+  change t.rows.length ≤ b * load A t.inputs.length t.rows
+  rw [Nat.max_def] at h
+  split at h
+  · exact h
+  · simp at h; omega
+
+theorem shattered (A : Code limits → Prop) (t : Table limits)
+    (prior : ∀ u : Table limits, u.inputs.length = t.inputs.length →
+      A (.inferAt u .stop) → u.rows.length ≤ 1) (many : 1 < t.rows.length) :
+    demand A (.inferAt t .stop) = t.rows.length := by
+  apply Nat.le_antisymm
+  · simpa [demand, Nat.max_eq_right (Nat.le_of_lt many)] using
+      (optimum A t.inputs.length t.rows).2 _ (fromRows A _ _)
+  · simpa using jump_bound A t (b := 1) (by decide) prior many
+
@@ -150 +284,4 @@
-def machine (limits : Limits) : Computation (Board limits) (Code limits) (Code limits) (Token limits) where
+noncomputable def machine (limits : Limits) : Computation (Board limits) (Code limits) (Code limits) (Token limits) where
+  demand := demand
+  antitone := demand_antitone
+  automatic := demand_automatic
@@ -451,0 +589,56 @@
+theorem tableStudy (t : Table limits) (m : MasteryState (Code limits)) (prices : Weights) :
+    let k := t.inputs.length + 1
+    let a := demand (easy (machine limits) m) (.inferAt t .stop)
+    study (machine limits) prices m (.inferAt t .stop) =
+      ⟨prices.tick * (k+1) + prices.bind * a, prices.slot * k + prices.focus * a, 0, 1⟩ := by
+  simp [study, SkillModel.measure, machine, outline, lookup, SkillModel.momentWork, SkillModel.momentLive,
+    cold, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
+
+theorem relocate (A : Code limits → Prop) (t u : Table limits)
+    (width : t.inputs.length = u.inputs.length) (moves : List Nat)
+    (rows : (moves.foldl (fun xs i => xs.map (turn i)) t.rows).Perm u.rows) :
+    demand A (.inferAt t .stop) = demand A (.inferAt u .stop) := by
+  let w := u.inputs.length
+  have loop (xs : List (Row limits)) :
+      load A w xs = load A w (moves.foldl (fun ys i => ys.map (turn i)) xs) := by
+    clear rows; induction moves generalizing xs with
+    | nil => rfl
+    | cons i rest ih => exact (load_swap A w i xs).trans (ih _)
+  simp only [demand, width]
+  exact (loop _).trans (load_reorder A _ rows)
+
+theorem carrierPeak (prices : Weights) (m : MasteryState (Code limits))
+    (p : Code limits) (t : Table limits) (e : Event limits) (mem : e ∈ outline p)
+    (direct : e.direct = some (.inferAt t .stop)) :
+    prices.slot * (t.inputs.length+1) +
+      prices.focus * demand (easy (machine limits) m) (.inferAt t .stop) ≤
+      (study (machine limits) prices m p).live := by
+  have localBound : momentLive (machine limits) prices m (lookup t) ≤
+      momentLive (machine limits) prices m e := by
+    induction p generalizing e with
+    | stop => simp [outline] at mem
+    | move _ _ ih =>
+      rcases List.mem_cons.mp mem with rfl | h
+      · cases direct
+      · exact ih e h direct
+    | inferAt u rest ih =>
+      rcases List.mem_cons.mp mem with rfl | h
+      · cases direct; exact Nat.le_refl _
+      · exact ih e h direct
+    | sweep off body rest ib ir =>
+      rcases List.mem_cons.mp mem with rfl | h
+      · cases direct
+      rcases List.mem_append.mp h with child | tail
+      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp child
+        refine Nat.le_trans (ib x hx direct) ?_
+        simp only [momentLive, List.map_cons, List.sum_cons]
+        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
+          (Nat.mul_le_mul_left _ (by omega))
+      rcases List.mem_cons.mp tail with rfl | h
+      · cases direct
+      · exact ir e h direct
+  have le := (SkillModel.live_le_iff (machine limits) prices m (outline p) _).mp
+    (Nat.le_refl _) e mem
+  simpa [momentLive, lookup, cold, machine, List.eraseDups, List.eraseDupsBy,
+    List.eraseDupsBy.loop, study] using Nat.le_trans localBound le
+
```

## Appendix B. Arithmetic.lean

```lean
import Std

namespace Arithmetic

abbrev Point := Int × Int
def localAt (r : Nat) (p : Point) : Bool := p.1.natAbs ≤ r && p.2.natAbs ≤ r

-- Target first, operands in mathematical order.
def pack3 : List (List Point) :=
  [[(-2,2),(-2,0),(-1,0),(0,0)], [(-2,3),(-2,1),(-1,1),(0,1)]]
def divide : List (List Point) :=
  [[(0,2),(1,2),(0,0)], [(0,6),(1,2),(0,0)],
   [(0,3),(1,3),(0,1)], [(0,7),(1,3),(0,1)]]
def add10 : List (List Point) :=
  [[(1,4),(1,2),(1,3),(1,-1)], [(1,5),(1,2),(1,3),(1,-1)]]
def times10 : List (List Point) :=
  [[(-1,-6),(-1,0),(0,2)], [(-1,2),(-1,0),(0,2)]]
def finish3 : List (List Point) :=
  [[(-1,-6),(0,2)], [(-2,-6),(0,2)], [(-3,-6),(0,2)]]
def seed : List (List Point) := [[(0,-1)]]
def copyDigit : List (List Point) := [[(0,2),(1,-2)]]
def decimalSites :=
  seed ++ pack3 ++ divide ++ add10 ++ copyDigit ++ times10 ++ finish3
def guards : List Point := [(0,0),(1,-2),(-1,0)]
def ticks (sites : List (List Point)) := (sites.map fun ps => ps.length + 1).sum
def forward (l : Nat) :=
  ticks pack3 + 3 + ((ticks divide + 1 + 3)*l + 2) + ticks add10 + 8 + (4*l + 2) + 3
def backward (l : Nat) :=
  ticks copyDigit + ((ticks times10 + 1 + 3)*l + 2) + ticks finish3 + 9 + (4*(l+3)+2) + 3
def writes (l : Nat) := pack3.length + l*divide.length + add10.length +
  copyDigit.length + l*times10.length + finish3.length

theorem decimalBounds :
    (guards ++ decimalSites.flatten).all (fun p => localAt 7 p) = true ∧
    decimalSites.all (fun ps => decide (ps.length ≤ 4 ∧ ps.Nodup)) = true := by decide

theorem addition (B a b c : Nat) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    let v := a+b+c
    v%B < B ∧ v/B ≤ 1 ∧ v%B + B*(v/B) = v := by
  dsimp
  refine ⟨Nat.mod_lt _ (by omega), ?_, Nat.mod_add_div _ _⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr
  omega

theorem decimalStep (b r Q : Nat) (hb : b < 2) (hr : r < 10) :
    let v := 2*r+b
    let u := 10*b+r
    v/10 < 2 ∧ 2*(10*Q+r)+b = 10*(2*Q+v/10)+v%10 ∧
    u/2 < 10 ∧ u = u%2 + 2*(u/2) := by dsimp; omega

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | m+1, v => v%2 :: unpack m (v/2)
def pack (bits : List Nat) := bits.foldr (fun b v => b+2*v) 0

theorem roundtrip (m v : Nat) (h : v < 2^m) : pack (unpack m v) = v := by
  induction m generalizing v with
  | zero => simp at h; simp [pack, unpack, h]
  | succ m ih =>
    rw [Nat.pow_succ] at h
    change v%2 + 2*pack (unpack m (v/2)) = v
    rw [ih _ (by omega)]; omega

theorem shrinks (v l : Nat) (h : v < 2^(l+3)) :
    v/10 < 2^l ∧ v/2^l < 8 := by
  rw [Nat.pow_add] at h
  exact ⟨by omega, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)⟩

theorem outlines (m : Nat) :
    2*2 + (4*5 + 1 + 3) = 28 ∧
    2*2 + (3*(m+2) + 4*5 + 3*m + m + 3) = 33 + 7*m ∧
    ticks decimalSites + 7*3 + (1+1) + (3+1+8+1) + (1+9+1) = 105 := by
  exact ⟨rfl, by omega, by decide⟩

theorem grouped (m : Nat) (h : 2 ≤ m) :
    3*(m+2) + 4*5 + 3*m + m + 3 = 7*m+29 ∧
    7*m+29 < 24*m ∧ (3+4+m < 4*m ↔ 3 ≤ m) := by omega

theorem bands (q : Nat) :
    let widths := (List.range q).map (3*·)
    ticks seed + (4*(3*q)+2) + 1 + 4 + (widths.map forward).sum +
      (widths.map backward).sum = 9 + 4*(3*q) + 78*q + 40*widths.sum ∧
    seed.length + (widths.map writes).sum = 1 + 8*q + 6*widths.sum ∧
    2*widths.sum + 3*q = 3*q*q := by
  induction q with
  | zero => decide
  | succ q ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, forward, backward, writes, ticks, seed, pack3, divide,
      add10, copyDigit, times10, finish3, List.length_cons, List.length_nil,
      Nat.mul_succ, Nat.succ_mul] at ih ⊢
    omega

theorem binaryOffsets (m i y : Nat) (hi : i < m) (hy : y ≤ 10) :
    [(0,↑y),(↑i,↑y),(-1,↑y),(-↑m,↑y)].all (localAt (max 10 m)) = true := by
  simp [localAt]; omega

theorem packBits (bits : List Nat) (h : ∀ b ∈ bits, b < 2) :
    pack bits < 2^bits.length ∧ unpack bits.length (pack bits) = bits := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨lt, eq⟩ := ih (fun v hv => h v (by simp [hv]))
    have hb := h b (by simp)
    change b+2*pack bs < 2^(bs.length+1) ∧
      (b+2*pack bs)%2 :: unpack bs.length ((b+2*pack bs)/2) = b :: bs
    rw [Nat.pow_succ, show (b+2*pack bs)/2 = pack bs by omega, eq]
    exact ⟨by omega, congrArg (· :: bs) (by omega)⟩

theorem binaryCalls (m n N : Nat) (width : n = m*N) :
    2*2 + (4*5+1+3)*n + 2 = 6 + 24*(m*N) ∧
    2*2 + (3*(m+2)+4*5+3*m+m+3)*N + 2 = 6 + (7*m+29)*N ∧
    2 + 4*n = 2 + 4*(m*N) ∧ 2 + (3+4+m)*N = 2 + (m+7)*N ∧
    2 + (2*6+1+3)*n + 2 = 4 + 16*n ∧ 2+(2*6+1+3) = 18 := by
  rw [show 3*(m+2)+4*5+3*m+m+3 = 7*m+29 by omega, show 3+4+m = m+7 by omega]
  omega

theorem coldCounts :
    3 + 4*(2*2^2) = 35 ∧ 3 + 3*16 + 4*(2*16^2) + 4*16 = 2163 ∧
    2 + 2*(3*2^3) = 50 ∧
    7 + 1 + 2*8 + 6*20 + 2*200 + 10 + 3*8 = 578 ∧
    33 + 7*4 = 61 ∧ 7*4 + 29 = 57 := by decide

theorem direct (a b z c : Nat) (ha : a < 2) (hb : b < 2) (hz : z < 2) (hc : c ≤ 2) :
    let v := a+b+z+c
    v ≤ 5 ∧ v/2 ≤ 2 ∧ v = v%2 + 2*(v/2) := by dsimp; omega

end Arithmetic

```
