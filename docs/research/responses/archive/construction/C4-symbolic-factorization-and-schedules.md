**Tentative baseline (audited by orchestrator · Revision 1) · Baseline b0c4ba3**

# C4. Symbolic factorization and mode schedules

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

[C3](C3-finite-slice-skill-discovery.md) compares finite sets of continuations at a cut.
Here we compare **open expressions**. Leave unread words, point assignments or exterior wires free.
One proof can justify every use of a small transfer, even when those parameters have infinite range.

## 1. From an open obligation to an image

Take an audited [C1](C1-semantic-relational-input.md) input, a sound offline certificate checker and a
[C2](C2-bounded-cognitive-machine-and-skills.md) calibration. Keep C1's finite public bound per task.
A uniform result over widths is a theorem about a family of tasks. Even one schema can require universal reasoning.
No fixed C2 budget promises execution at unbounded width.

Fix before search the cuts allowed by the medium, term and state bounds, certificate rules and fuel,
and a finite set of ways to traverse, store and emit inscriptions. These are search parameters.
Audit expanded meanings and generation rules. A checker may validate a proposed substitution.
A solving substitution supplied as an axiom, special production or annotation invalidates discovery.

1. Cut at typed ports. Write $R_h(w,z)$ for the obligation after public history $h$ with remaining ports $z$ free.
   To summarize by a finite code $q(h)$ prove $R_h(w,z)\iff D_{q(h)}(w,z)$ on the stated support.
   Generate successors by substitution of one boundary event and normalization. Intern equal forms.
   Prove the initial reading, each successor and the terminal interpretation. Incomplete normalization can cost states.
2. For an open output enumerate bounded fillings from the public grammar. Check definedness and the required
   relation for construction, equality in every permitted context for replacement. For cases enumerate covers
   and certify each local conclusion under its own assumption. A directed answer may select just one witness.
   All checks quantify over **every** compatible realization, with one public choice of spelling.
3. Project certified actions onto observable cues. Keep a common action per cue on its reachable support,
   or compile a paid refinement of the guard. Discard unresolved conflicts. A proof split on an unseen sign
   licenses no runtime branch. Lower finite maps to probes or tests, terms to allocations and links,
   repeated cuts to cursor loops and open cases to saved frames. Verify register use and exits.
4. Fix readings of committed states before verification. Check C2 Scope, Term **and** Discharge together.
   Keep pending siblings available and prove the meanings of all retained terms. Edits are private until commit.
   Check format, definedness and the full answer condition at submission. Failed guards preserve represented
   caller work. Here a failed top-level attempt stops unresolved.

**Soundness.** Induct over executed transfers. Initially cover the true fiber. A factored cut preserves it
exactly. Narrowings preserve its intersection with the scope, cases do so in union. A refuted branch contributes
nothing, and a context equality preserves the represented value. Hence discharge proves C1 acceptance.
Require termination and resource bounds separately. For fixed image and raw input, pairing corresponding
handles through each C2 instruction proves identical observations, charges and stops under arbitrary hidden
verdict changes, even outside the slice. No discovery, proof or grading operation runs on the learner.

**Zero-ALU replay.** Use C2 §4 with $(20,192,20000,32768)$ and charge even the complete enclosing runs
against $(20,192,10000,16384)$. All 20 words count. Register 0 starts at the printed question root,
others null. Use C2's layouts with fixed template fields, successor words, ordered term children and explicit
graph ports. Tags 20,21,24,25,26 encode printed requests. All digit and phase arithmetic uses charged probes.
With $C$ instructions, $D$ descriptors, $K$ index positions padded even per table and $V$ interned symbol
pairs, charge $32(C+D)+16(K+V)$ bits. One tick per decoded instruction, including Stop.
Python 3.11.0rc1 checks in /tmp used one wall-clock measurement per search, excluding compilation and replay.

## 2. Two routes to a decimal separator

Use C1 Unique on $x+y=z$, open $z$ or $y$, with $x\le z$ in the latter mode. Both presentations
fix ordinary natural addition and canonical most-significant-first words. They define Add on words by
applying the same relation to three readings. Neither supplies a recurrence relating their digits.

* Count place units independently. Position $i$ contributes $d_i10^i$ by decimal regrouping.
  Appending suffix $w$ to a prefix of value $X$ gives $10^{|w|}X+\sum_i d_i10^i$ by reindexing.
* Read a string by successive decimal extensions, each adding a units digit to ten times the previous value.
  $[\epsilon](X)=X$, $[\mathrm{digit}_j(t)](X)=[t](10X+j)$. Start a whole word at zero.
  Compute the affine coefficients from $(1,0)$ by $(a,b)\mapsto(10a,10b+j)$ in printed order.
  Induction on the suffix proves equality to the first reading. Each search used its own coefficient evaluator.

**Frozen search.** Try both traversals and each digit $d$ as terminal padding on all three ports.
Decode by stripping terminal pads down to one digit and undoing traversal. The canonical two-character
words $1d$ and, for $d\ne0$, $d1$ refute 19 codecs. Reverse with pad zero round-trips at all lengths
by canonicality. Allow one extra output place, at most two live residuals and 1,000 digit triples per residual.
Use only affine substitution, collection, integer gcd divisibility and exact row comparison.

Start with three empty suffixes. Prepend each digit triple in lexicographic order to each new representative.
Substitute its three readings into Add with arbitrary natural prefixes $X,Y,Z$. Collect the row
$AX+BY+CZ+c=0$. Discard if $\gcd(A,B,C)\nmid c$, otherwise divide the whole row by that gcd.
Keep the first representative of each new row and queue it. Equality transports to every further extension
since prepending another digit substitutes the same decimal extension into each free prefix.
This searches residuals on values. Canonical spelling is handled separately at the endpoints.

Both runs found $(1,1,-1,q)$ for $q=0,1$, represented by the empty cut and $(1,9,0)$.
Both are inhabited and distinguished by the all-zero continuation. Of 2,000 extensions, 1,800 failed
divisibility. The other 200 projected uniquely onto each mode's two cues and state, filling all 400 cells
identically (powers 4.293 ms, fold 3.636 ms including projection). No whole addition examples entered fitting.
Writing the event as $(a,b,c)$, the resulting edge to $r$ satisfies $a+b+q=c+10r$.
Thus the same separator becomes carry on cues $(a,b)$ and borrow on $(a,c)$.

After $i$ emissions with low parts $X_i,Y_i,Z_i$, weighting cancels interior states to give
$X_i+Y_i=Z_i+10^i q$. Narrow the open value modulo $10^i$ to its emitted part. The edge equation
determines that digit uniquely, retaining the true singleton. Exhausted fields contribute zeros.
After both fields end a borrow would imply $x>z$. One extra blank pair therefore resets both modes,
emitting the last carry or zero. Trim leading zeros down to one digit. Exact equality and Unique follow.

**Replay.** Use C3 §5's registers. PCs 0–5 read tag, test forward then inverse, fail or load both fields.
PCs 6–20 push both words to stacks and set state zero. At 21 set empty, load each cue or pad and clear
empty on each pop. At 32 branch on mode then state, probe once, jump to 42 except forward state zero
which falls through. Prepend output, loop to 21 if nonempty, require reset, trim at 47 and submit at 53.
With $(C,D,K,V)=(54,4,400,20)$ the image costs 8,576 bits. For lengths $m,n$, $k=\max(m,n)$,
let $j$ count probes except forward state zero. Trim cost $J$ is 6 per skipped head plus 2 on nonzero or 4 on lone zero.
Counting both reversal loops and $k+1$ events gives $P=m+n+k+1$ and
$T=9+[\text{inverse}]+10(m+n)+12(k+1)+j+J$. At $x=z$ of width $b$, $j=b+1,J=6b+4$ attain the bounds
$3b+1,39b+27$. Hence this image covers both full slices through $b=63$ and exceeds paper at 64.

| Forward → answer | $P,T$ | Missing → answer | $P,T$ |
|---|---:|---|---:|
| 47+58 → 105 | 7,89 | 47+?=105 → 58 | 9,126 |
| 999+999 → 1998 | 10,122 | 999+?=999 → 0 | 10,144 |
| 0+0 → 0 | 4,63 | 0+?=0 → 0 | 4,66 |
| 9+100 → 109 | 8,105 | 99+?=100 → 1 | 9,132 |
| 123456789+987654321 → 1111111110 | 28,320 | 1+?=100000000 → 99999999 | 20,254 |

## 3. Euclid over every oriented Euclidean plane

Use C1's symbolic figures and Witness formats over every ordered field in which positives have square roots.
The printed schema fixes the assertions. Replay needs only the root tag and named fields it actually visits.
Code depends on roles, so consistent renaming works. No coordinate or computed point is displayed.

**I.1.** Test the two names, then both signs in order $+,-$ on all four ordered name slots of two circles,
lexicographic with $A$ first. This exhausts point terms of intersection depth at most one.
In units of $AB$ put $A=0,B=1$ on the first axis. For slots $p,q,s,t$ set
$d=s-p,\ r^2=(q-p)^2,\ R^2=(t-s)^2$. Require $d^2r^2R^2>0$.
Subtracting circle equations forces the coefficient $x=(d^2+r^2-R^2)/(2d^2)$ along the center displacement.
The squared coefficient along its quarter-turn must be $h^2=r^2/d^2-x^2>0$.
Exactly one signed root has the requested side since the determinant is $\pm d^2\sqrt{h^2}$.
Test $(p+xd-a)^2+h^2d^2=1$ for each $a=0,1$. These rational tests prove definedness and membership.
Of 34 candidates four passed (0.172 ms). First was $I_+(c(A,B),c(B,A))$, with $x=1/2,h^2=3/4$.
The opposite sign and exchanged center order are equally licensed.

**I.27.** Request C1's list witnessing Sep. Normalize the givens independently of any vector proposal.
In an oriented orthonormal frame put $A=0,B=(b,0),X=(u,v)$ with $b>0,v\ne0$.
The unit directions of $AX,BY$ have opposite first components by the angle given. Their second components
have equal squares by normalization and opposite signs by the side given. Hence $Y=B-\lambda X$ with
$\lambda=\|Y-B\|/\|X-A\|>0$. The converse holds too. This hand proof licenses Python's parametrization.

Enumerate vector terms of at most two operations. These are all 16 ordered differences (including zero)
and their quarter-turns. Vector addition first fits at three. Visit subtrahend then minuend in $A,B,X,Y$ order.
For arbitrary line parameters $s,t$ expand
$$
n\cdot(Q-P)=n\cdot(B+t(Y-B)-sX)\quad\text{in }\mathbb Z[b,u,v,\lambda,s,t].
$$
Certify any single nonzero monomial using only $b,v,\lambda$. This sufficient test proves separation
even before region restriction. It may miss a certificate relying on inequalities inside a particular region.
Four vectors passed, $\pm J(X-A),\pm J(Y-B)$. The first, $J(X-A)$, gives $-bv\ne0$.

Pair each success with $K^2$, $H_+$ or $H_-$, where $H_\pm=\{Z:\pm\det(B-A,Z-A)\ge0\}$.
Try lists through length two with repetitions. Require both signs covered. Both strict sides exist and all regions include the boundary.
Of $1+12+144=157$ lists, 116 passed (0.303 ms including vector search and controls).
Bare “no” fails Witness syntax. Every singleton half-plane attempt failed, even with a valid vector.
Take the first success for each of the plane and ordered $(H_+,H_-)$ shapes.

Keep the Sep obligation live. Separately hypothesize a common point $Z$. Split its universe $(w,Z)$ by the
listed cover, with boundary overlap. In each frame $P=Q=Z$ would force zero against certified separation.
Thus each child has empty true intersection. Closing all children discharges meet. The emitted list itself
witnesses Sep in every realization. The whole-plane result shows why the split is optional.

**Lowering.** Read and compare tag, submit (three ticks), with one extra Fail slot. Follow and read each
distinct name used, four ticks here. Allocate trees preorder, linking each child on completion.
I.1 takes seven cells and six links. For a list of $k$ pairs allocate meet and all region child
frames with parent links ($1+2k$ ticks). Retain their handles. Per child copy its handle to cursor,
read/test tag, follow/check parent identity, build the six-cell five-link pair, mark closed and follow back (18).
Read/test all closed marks, mark the restored parent closed and link the pairs by successor ($2k+1+k-1$).
Only the list is reachable at submission. Registers 1–5 hold parent, children, cursor and temporary,
6–7 names, 8–14 tree cells including both retained pair roots. Tag mismatch fails in three ticks.

| Image | $C$ | $(A,P,T,L)$ |
|---|---:|---:|
| I.1 | 21 | (20,7,20,672) |
| I.27 plane | 32 | (20,8,31,1024) |
| I.27 split | 55 | (20,15,54,1760) |

## 4. Exact ZX simplification

Use C1's exact complex maps, including disconnected scalar factors. Cut on ordered bit indices.
For $0\le m,n\le3$ enumerate every allowed vertex $m\to n$ and every sequential patch
$m\to k\to n$, $1\le k\le3$, with all intermediate ports joined in order. Try strictly smaller
targets from the single vertices, the empty scalar at $(0,0)$ and the wire at $(1,1)$.
No source label is paired with a preferred target. Search all C1 labels at each legal arity.

Construct tensors directly from C1. In units of $\pi/2$, $G_a$ contributes 1 at all-zero indices
and $i^a$ at all-one indices, adding when both hold. A red $X_a$ entry at combined bit string $s$ is
$(1+i^a(-1)^{\mathrm{popcount}(s)})/(\sqrt2)^{m+n}$ by expanding the Hadamards.
For each pair multiply and sum over all $2^k$ internal strings. Use Gaussian integer numerators over
$(\sqrt2)^e$, $e\le12$. Scale numerators by $2^{6-\lfloor e/2\rfloor}$, retaining parity of $e$
except on zero. This key is exact by irrationality of $\sqrt2$. Compare only within the same boundary.

Index the 129 singles by key. Only unary $G_0,X_0$ match a wire.
Of $33^2+2(32^2)=3137$ pairs, 1715 matched at least one target, giving 1949 hits.
Intersect target labels across legal arities for each source label pair. Keep a source-family block
only if one target family works for every cue pair. Try zero vertices, green, red, Hadamard in order,
taking the first matching label within family. Construction, contraction and grouping took 30.145 ms.
The only total blocks were green–green, red–red and Hadamard–Hadamard.
Install the first four-by-four block (green), the wire block and the matching unary identity.
Here is the actual probe payload by row and column phase, showing just the output phase.

| $a\backslash b$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 0 | 1 | 2 | 3 |
| 1 | 1 | 2 | 3 | 0 |
| 2 | 2 | 3 | 0 | 1 |
| 3 | 3 | 0 | 1 | 2 |

Indeed a shared wire identifies the two green summation bits. Their factors multiply, even with no exterior
legs. Unary $G_0=I$ and $H^2=\frac12\left(\begin{smallmatrix}2&0\\0&2\end{smallmatrix}\right)=I$.
Boolean composition of the full support of $H$ would miss cancellation. Zero-leg $G_0,G_2$ give 2 and 0,
both distinct from the empty scalar 1. Python checked these controls exactly. Equality at every exposed
index preserves every enclosing contraction by substitution into the finite sum, without a scalar quotient.

**Paid copy, PCs 0–66.** Use C2 §4.4's ordered vertex list. The root acts as first source and last sink,
with boundary ports of null owner. Registers 0–1 hold public and paper roots, 2–3 corresponding owners,
4–5 ports, 6–10 lookup scratch. Test the tag. Allocate root and boundaries, link and initialize cursors (9
including guard). Copy each vertex and both port lists in order with owner links, then reset cursors.
A nonempty list of length $r$ costs $g(r)=7r$ including traversal, $g(0)=2$.
Scan sources including root, following mates on the prompt. Locate each internal sink by parallel walks
from both roots to its owner, then to its input port. Set reciprocal paper mates and advance.
For $v$ vertices with arities $m_j,n_j$ in list order, the two passes cost
$$
P_0=3+v+\sum_j(m_j+n_j),\qquad
T_0=13+\sum_j(7+g(m_j)+g(n_j))+6(v+1)+11+
\sum_{j=1}^v\sum_{i=1}^{m_j}(14+3j+4(i-1)).
$$
The 13 includes the final list check and reset. The boundary sink costs 11.
This quadratic lookup avoids any free public-to-paper dictionary.

**Owned patch, PCs 67–119.** Require a faithful copy. Follow and test the first two listed vertices,
read labels, check first output and second input lists present and singleton, and test mate identity.
Follow exterior heads and remaining vertex list, probe and test miss (21 ticks through PC 87).
Registers 2–7 hold vertices, labels and inner ports, 8 scratch, 9–11 exterior heads and remainder,
12–13 results and cursor. Failure before mutation reaches Fail. On miss test both Hadamard labels
and jump to splice (three ticks on success). On hit allocate the result, install heads, successor and
root link (five). For each exterior list copy cursor, test, set owner, follow next and jump until null.
This costs $4+4d$ for $d=m+n$ exterior ports. All their mates remain intact.
Test for $G_0$, then only on equality test exterior lists for singleton in order, stopping at first failure
(one tick for empty, three otherwise per list visited). Splice unary identity or the Hadamard pair by
following both exterior mates, linking them reciprocally and setting the root list to the remainder (five).
Submit in one tick. The sole inner connection precludes an alternate path between the vertices.
Contraction preserves acyclicity and allowed arities. Splicing shortcuts an existing path.
Only complete edits commit. The reachable graph preserves the map and has strictly fewer vertices.

$(C,D,K,V)=(120,1,16,4)$ costs 4192 bits with payloads $(G_a,0)$.
Hadamards add 30 ticks to the copy. Green adds one cell and $32+4d$ ticks plus singleton checks and any splice.
At $v\le12$ even rejected guards fit $P\le88,T\le2778+62$ by the formulas and arity cap.

**Replays.** For each $h$ try all 16 phase pairs on a listed $h\to1\to h$ green pair.
At zero use a disconnected pair beside the boundary wire, at one a chain. At two and three append
$X_0:1\to h,X_2:h\to1$ in that list order, wired before and after the pair respectively in port order.
Check output labels, list, owners and reciprocal wiring. Columns give nonzero / zero resulting phase ticks.

| $h$ | $T_0$ | $P$ | $T$ |
|---:|---:|---:|---:|
| 0 | 94 | 8 | 126 / 127 |
| 1 | 121 | 10 | 161 / 172 |
| 2 | 303 | 20 | 351 / 354 |
| 3 | 390 | 24 | 446 / 449 |

The unary $(G_1,G_3)$ and $(H,H)$ chains both yield the bare wire, the latter at $P=9,T=151$.
A unary red pair $(X_0,X_0)$ stops unresolved at $9,144$. This is a local simplifier with an explicit
support restriction on list order, connectivity and labels. It cannot cover C1's full simplification task.

## 5. Linked rows and limits

For [C5](C5-mode-aware-mastery-dag-and-scaling.md) take one inline transfer per decimal direction,
one per geometry request and one guarded patch with both ZX exits. Keep loaders and routing private.
Rehearse each in its listed successful contexts from blank with empty prepared support. For a fluency
workload require the corresponding mastered transfer at deployment. Support counts it once, ticks every time.
Regenerate traces by prompt and image from the blocks above, recording PCs, operands, observations, edits and stops.
Use a terminal row only for a workload it covers. The 65 ZX successes cannot stand for all of C1.

Take two mutually exclusive whole-image storage atoms, one per Sep policy. Read tag into free register 15,
test 24,25,26 in order and fall through to Add. Keep all guards. Place descriptors at slots 58–62 after Add,
relocate the other code, then place padded indexes and shared payloads. Charge the whole union once.
Split gives $(254,5,416,24)$ or 15328 bits, plane $(231,5,416,24)$ or 14592 bits.
Paper and attention stay fixed per prompt. Add 2 ticks for I.1, 3 for Sep, 4 otherwise.
Unit-weight sums for the listed forward, inverse, I.1, split Sep and ZX contexts are respectively
719, 742, 22, 57 and 17827 linked. Plane Sep costs 34. Both images passed 77 linked comparisons each,
checking relocated control, register observations up to fresh renaming, allocations, final paper and stops.

Each geometry schema permits memorization. To test an edge from I.1 to I.2, I.9 or I.10 requires
further tasks and priced replays with and without that preparation. No prerequisite follows here.
With finite candidate and checker fuel the search terminates, treating unknown as uncertified.
Cut width, term depth and tensor boundary can make search exponential. Agreement on two decimal readings
gives no general invariance theorem. Arbitrary C1 predicates need not be decidable. Exhausting a grammar
or failing a resource check proves no general impossibility or global optimum.
