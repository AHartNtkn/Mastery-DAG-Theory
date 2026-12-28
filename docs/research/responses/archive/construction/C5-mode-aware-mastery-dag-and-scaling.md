**Tentative baseline (audited by orchestrator · Revision 1) · Baseline bac66ee**

# C5. Mode-aware mastery DAGs from charged schedules

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

Forward sums can make multiplication fit a library even when a different index makes it faster.
A compulsory order can secure a saving or restrict a choice the learner already had.
We optimize both compulsory and exactly faithful orders directly from replay schedules and their supports.

## 1. What mastery buys

Fix [C1](C1-semantic-relational-input.md) tasks, bounds and presentation, [C2](C2-bounded-cognitive-machine-and-skills.md)
calibration and a finite discovered catalogue. Each $s\in H$ names a repeatable transfer with a public mode,
observable guard, supported entry invariant, exits and proved effect. Keep each realizing program and certificate.
Group implementations only at a common contract. Mastery makes an installed implementation callable.
Every use still pays the actual ticks. Acquisition measures the work of performing specified rehearsals
with earlier transfers available. It predicts neither learning time nor how automaticity develops.

**Interface.** Fix a finite rehearsal workload per skill and a terminal workload per task or jointly routed group.
Each row $a$ for one such head is one whole strategy with

* a support $U_a\subseteq H$ of prepared transfers, excluding the head itself for rehearsal,
* a set $B_a$ of physical storage atoms and a replay for every required input,
* a price $p_a$, here a positive rational weighted sum of the replay tick counts.

Derive support by tracing the prepared entries actually used over the workload, including inlined accesses
to the same exported tables. Check every call's live context. A mastered implementation has already undergone
preparation, but its complete execution and storage must be included in the row.
A copied index with the same role still uses that transfer. A separately compiled replacement can avoid it
by paying for its own operations. Neither mathematical equivalence, offline discovery ancestry, coincident
payloads nor a declared dependency earns credit. Freeze the cut between exported transfers and private work
with the discovery evidence. Results are relative to that cut. If the same work is also allowed as unprepared
execution, include that replay. An equally cheap independent implementation defeats a claimed strict saving.

Use one blank start per public prompt. Check all C1 discharges and C2 local ceilings, including rejected guards,
live caller state, continuations and detached paper. Require peak attended words, allocated cells and ticks
within $(A,P,T)$ on each run, including tighter head limits. Filter failures before optimization.
Group indistinguishable requests under one strategy. No selection by prompt or hidden verdict outside paid code.

**Linking hypothesis.** Atom $k$ costs $l_k$ bits. Split code, guards, dispatch, descriptors, padded directions,
indexes, holes and interned payloads into disjoint charged storage. Include any mandatory footprint $B_s^0$ per skill.
Choose repertoire $V\subseteq H$ and installed inventory $B\supseteq\bigcup_{s\in V}B_s^0$ together,
with $\ell(B)=\sum_{k\in B}l_k\le L$. Reserve this capacity throughout. Only $M\subseteq V$ is mastered.
Require that all compatible selections link at the stated costs, with fixed-width addresses in range.
A list of mutually exclusive atom pairs can express conflicting implementations.
Each rehearsal strategy can be fixed before its workload. All terminal choices must compile into one fixed C2 image.
Include its dispatcher in the charges. Installing other compatible atoms cannot change a row's trace or price.
These are obligations on the catalogue, including shared implementation choices across rows.

Write $\mathcal A_j(B,M)=\{a\text{ for }j:B_a\subseteq B,\ U_a\subseteq M\}$ and
$$
f_j(B,M)=\min_{a\in\mathcal A_j(B,M)}p_a,\qquad \min\varnothing=+\infty .
$$
Use $f_s$ before acquiring $s$, and $f_q(B,V)$ at deployment. Retain all alternatives behind the minimum.
At fixed installation each price is antitone in mastery by inclusion. Installed bits alone confer no prepared access.
For a marginal, hold all other mastery fixed, compare replays at identical prompts and caps and record
$(\Delta A,\Delta P,\Delta T,\Delta L)$ as without minus with for two successes, or report failure separately.
Fixed reservation has $\Delta L=0$. If relinking, identify both policies and charge each new union.
An unavailable row in one installation says nothing about another installation at the same cap.

## 2. Attainable preparations and compulsory orders

Fix $(V,B)$. Start empty and add $s\in V\setminus M$ whenever $f_s(B,M)<\infty$.
Let $\mathcal K$ contain all endpoints. Append one history to another, skipping held elements.
Antitonicity proves union closure. An attainable background omitting $s$ enables it exactly when it contains
some inclusion-minimal attainable enabling set for $s$. These sets can include ancestors of direct calls.
Keep the row rules as a compact representation of the preparation order $(\mathcal K,\subseteq)$.

**Faithfulness theorem.** Assume $V$ attainable. The following are equivalent.

1. Attainable sets and next additions are exactly those of a prerequisite DAG on $V$.
2. $\mathcal K$ is closed under intersections.
3. Each $s$ has a unique minimal attainable enabling set $C_s$.

DAG states are order ideals, closed under intersection. If two distinct minimal backgrounds enable $s$,
intersect their extensions by $s$. A history there would enable $s$ inside their intersection, contradicting minimality.
With uniqueness, every history acquiring $s$ has already acquired $C_s$. Thus $u\in C_s$ implies
$C_u\subsetneq C_s$ by a history of $C_s$. Membership defines a strict order. Every attainable set is an ideal,
and linear extension reaches every ideal, with precisely the indicated next steps. This also proves uniqueness.
If $V$ is unreachable no DAG on all of $V$ works. Two independent roots each sufficient for a third skill
give the basic obstruction. Either root can precede the third alone, while the third cannot start.

**Compulsory design.** Allow a strict order $<$ on $V$ with $P_s=\{u:u<s\}$, covers $E$, and finite
$f_s(B,P_s)$ at every head. These prerequisites guarantee affordable rehearsal at every enabling ideal.
Require strict help on every cover
$$
(u,s)\in E\quad\Longrightarrow\quad f_s(B,P_s\setminus\{u\})>f_s(B,P_s). \tag{H}
$$
Both backgrounds are ideals because $u$ is maximal in $P_s$. Exactly the rows avoiding $u$ survive.
Thus every cheapest row must use $u$. Closing any selection of cheapest rehearsal supports recovers the order,
since their arcs lie in it and contain every cover. Indirect pairs impose restrictions without claiming direct savings.
A faithful order satisfies (H) by infeasibility. A designed order can restrict native choices for savings.
One price per head preserves all enabling prices iff $f_s(B,P_s)=f_s(B,V\setminus\uparrow s)$ for each $s$,
by antitonicity between the least and greatest enabling ideals ($\uparrow s$ includes $s$).
Otherwise keep the row decoder. Later mastery can erase a marginal.

## 3. Objective and transfer audit

Minimize over installations, repertoires and compulsory orders with all terminal prices finite
$$
J=\lambda |V|+\rho\sum_s |P_s|+
\sum_{s\in V}\Phi_s(f_s(B,P_s))+\sum_q\alpha_q f_q(B,V).
$$
Choose positive rational weights in common effort units. Price inventory, every restriction on histories,
the worst enabling rehearsal for each head and repeated use. Hard bounds protect every prompt.
Use $\Phi_s(d)=d$ unless specified. Report any minimizer. For exact preservation additionally impose §2 faithfulness
to the chosen installation's attainable family. It need not minimize the unrestricted compulsory objective.

**M2–M5 as audited in [R3](R3-backend-audit-and-reintegration.md) §§1–6.**

* Strict orders correspond to unique reduced DAGs. Birkhoff recovery applies verbatim to their ideal lattices.
  Join-irreducibles are precisely principal ideals since every ideal is the union of those of its maxima,
  and a union covering a generator contains it in one summand. Inclusion recovers the order.
  For native preparations apply §2 first. Fixed installation and history-independent availability matter.
* Convex overload transfers with a new lower bound. Take $R_s$ the cheapest retained rehearsal ignoring support
  and global capacity (a head with no rows cannot be selected). For $0\le\beta\le1$, $c_0>0$, $\gamma\ge0$ use
  $\Phi_s(d)=\beta R_s+d-R_s+\gamma[d-\max(c_0,R_s)]_+$.
  Slopes 1 and $1+\gamma$ preserve minima and strict help. Test raw bounds first.
* Witness sufficiency transfers by equality of priced inputs. Freeze discovery or prove transported identity
  of skills, rows, wiring, supports, references and footprints. Preserve failures, ceilings, per-stratum masses
  and weighted sums and all required maxima per row. Substitution preserves every feasible order and key.
  Equal replay vectors within strata can share mass after coverage proof. A sample cannot certify full coverage.
* Priced separability transfers for disjoint dictionaries with local prices, product feasibility and additive cost.
  Then no foreign cover passes (H), local orders glue and minima add. A common $L$ can forbid two individually
  fitting six-bit images at ten bits. Sharing three bits makes their union fit and couples their marginal storage.
  Account for the union jointly unless product feasibility is proved. Disjoint task names prove neither condition.
* Finite minimization and rational scaling transfer. R3's cut tariffs and competitive search ledgers supply no C2 rows.
  No automaticity discount or culmination rule follows. If extra mastery changes dispatch costs or recency changes
  choices, prove the row representation anew. The set argument alone does not cover those mechanisms.

## 4. Exact compilation by chosen calls

R3 tabulated a head against every absent, selected or earlier status of each other skill and tasks against masks.
That costs up to $h3^{h-1}+c2^h$ rows for $h$ skills and $c$ terminal groups before order search.
Here compute $D_t$, the possible proper ancestors of $t$ by reachability in the union of rehearsal support arcs.
Cycles in that union are allowed. Put $y_{tt}=0$. Use Boolean variables and the following constraints.

1. Select skills $x_s$, installed atoms $b_k$ and rows $z_a$. Sum $z$ per rehearsal head to $x_s$,
   per terminal group to one. Imply every base atom from $x_s$, every row atom and every $x_u$ for $u\in U_a$
   from $z_a$. Impose the bit cap and $b_i+b_j\le1$ for each incompatible pair.
2. Use $y_{it}$ only for $i\in D_t$. For each rehearsal row $a$ of $t$ and $u\in U_a$ impose
   $z_a\Rightarrow y_{ut}$ and $z_a\land y_{iu}\Rightarrow y_{it}$ for every $i\in D_u$.
   Propagating around a selected cycle would force a zero diagonal true.
3. Minimize $\lambda\sum x+\rho\sum y+\sum_a w_a z_a$ with $w_a=\Phi_s(p_a)$ for rehearsal,
   $w_a=\alpha_q p_a$ for terminal rows. Return the transitive reduction of the chosen rehearsal calls.

**Exactly faithful option.** For each $u\in H$ test reachability without $u$ using bits $d_{ut}$ for $t\ne u$.
For each rehearsal row of $t\ne u$ avoiding $u$, imply $d_{ut}$ from the conjunction of $x_t$,
all its row atoms and all $d_{uv}$ for $v\in U_a$. Require $y_{ut}\Rightarrow\neg d_{ut}$ wherever $y$ exists.
Any such closed set contains everything attainable avoiding $u$, by induction. The least one is exactly those skills,
by iterating additions from empty. Thus every ordered pair must be compulsory in all native histories.
The chosen calls already realize every ideal, giving equality. Conversely a faithful order admits these least sets.

**Optimality theorem.** On §1's linkable finite class this program and full strict-order minimization have
identical feasibility and minimum, in each version. Every optimum decodes to an optimal DAG and every optimal DAG lifts.

* Given an admissible order, select cheapest rows at its predecessor sets and at deployment.
  By (H) their closure is the order, so setting $y$ to it gives exactly the stated cost.
* Conversely the selected calls are acyclic and $y$ contains their closure by path induction.
  At optimum $y$ equals this closure since shrinking to it preserves every implication and $\rho>0$.
  Every selected row is affordable there. A cheaper available row can replace it without adding any pair,
  strictly improving the objective. If a cover fails (H), an equally cheap row avoids its tail.
  Substitute it and close again. No new pair appears and that cover cannot survive by a longer path.
  The strict pair saving contradicts optimality. Faithfulness already forces (H) in the constrained version.
  Thus reprice and replace failed covers until stable even for a capped incumbent. Strict descent on a finite
  set terminates, yielding an admissible design at weakly lower cost.
  Keep installation fixed during comparisons. Unused atoms can finally be trimmed since all chosen rows survive,
  no cheaper row appears and every realized ideal remains attainable.

**Size.** Let $m$ count atoms, $g$ incompatible pairs, $R,F$ the retained rehearsal and terminal rows,
$I=\sum_s|B_s^0|+\sum_a|B_a|$ and $Y=\sum_t|D_t|$. Before presolve the compulsory model has
$h+m+|R|+|F|+Y$ bits and exactly
$$
h+c+1+g+I+\sum_{a\in F}|U_a|+
\sum_{a\in R}\sum_{u\in U_a}(2+|D_u|)
$$
constraints. Faithfulness adds $h(h-1)$ bits and $Y+\sum_{a\in R}(h-1-|U_a|)$ clauses,
each of length at most $2+|B_a|+|U_a|$ for row $a$, or two for a pair. $Y\le h(h-1)$.
Compute reachability by one graph search per skill. No subsets are compiled. The bound is polynomial in the
explicit schedules and incidences. Discovery, joint controller generation and exact integer search can still be exponential.
Scale rational coefficients exactly and check expression ranges. On timeout report the solver lower bound
and, if available, the improved incumbent in the same units. Only proved equality certifies optimality.

## 5. Arithmetic integration

Checks in `/tmp` used `/usr/bin/python3` (3.10.12), OR-Tools CP-SAT 9.8.3296, one worker, seed zero.
All weights are one, overload off. We reconstructed block replays from
[C3a](C3-finite-slice-skill-discovery.md) §§5–6 and [C3b](C3b-compositional-skill-discovery.md) §§3–6.
Optimality covers 001, three Mul implementations, six direct decision images and two main orbit images.
We did not rerun discovery or the original instruction interpreter.

**Cut and workloads.** $S,D$ are the directed column transfers exported by 001, respectively $F_q(a,b)$
and $I_q(a,z)$ for state $q=0,1$. Rehearse them in their full forward and two inverse contexts.
$M$ is the product controller and $Q$ the Prime decision contract. Rehearse each on its entire slice once.
Terminal workloads repeat these runs once, requiring the corresponding mastered entry plus its row support.
This fluency requirement forces all four vertices on the full workload.
The forward-only variant omits both inverse assessments at deployment, leaving $D$ available at its rehearsal cost.
Even with both cue indexes resident, only rehearsed directions are available as prepared transfers.
C3b uses exported probes without calling the 001 word routine. Prepared Mul and forward scan probe $S$.
Inverse orbit probes $D$ alone, though it stores both directions. All other rehearsals have empty support.

Rebuild all 400 cells by the certified units and carry or borrow equations. Check forward scan against every
inverse cell and both replacements against all forward cells. Intern the eleven columns in first $(q,b)$ order.
Replay by counting decoded instruction blocks, grading all canonical outputs for givens of width at most two
and decisions through $N$. For Mul the interned version saves $[q=1]$ per column and iteration adds
$1+4i-[q=1]$ at selector position $i$. For Prime a forward scan adds $7+2u$ ticks for recovered digit $u$.
Direct decision classes come from equal label vectors. The following are standalone counts before joint dispatch.

| Workload in row order | Peak paper | Peak ticks | Sum ticks |
|---|---:|---:|---:|
| Add 10,000 / missing / Sub 5,050 each inverse | 7 | 95 / 106 / 106 | 898282 / 489685 / 489685 |
| Mul 10,000 prepared / iterated / interned | 6 | 987 / 2447 / 953 | 4736161 / 8473906 / 4661762 |
| Prime 100 RR / RQ / RE / QR / QQ / QE | 1 | 10 / 11 / 12 / 11 / 12 / 13 | 1000 / 1091 / 1127 / 1091 / 1182 / 1163 |
| Prime 100 inverse / scan | 1 | 495 / 3135 | 18558 / 99161 |
| Prime 120 inverse / scan | 1 | 597 / 3839 | 25950 / 142967 |

**Joint image.** Keep C3's $A=20,P=192$, whole-image ceiling 16384 bits and 10000 ticks per run, tightened below.
Read the printed tag into register 15, test Prime then Mul, fall through to 001. This register is unused or
overwritten before use. Add 96 bits and 2 ticks per Prime prompt, 3 otherwise. Retain all original guards.
Charge $32(C+D)+16(K+V_c)$ as in C3a. The base is $96+58(32)+2(3264)+320=8800$ bits
including both index pairs and the twenty common payloads. Incremental Mul costs in table order are 2080/3056/4176 bits.
Direct Prime adds 2144/1664/1552/1888/1632/1584, less 16 for shared $(10,0)$ with either nonprepared Mul.
Inverse adds 1728, scan 4000. Even 001 with iterated Mul and scan has $3+58+61+125+8=255$ code and descriptor slots.
Require one realization per controller. Solving even the relaxation allowing distinct rehearsal and terminal choices
gave matching choices. Enumeration of all 24 or 6 linked pairs confirmed both solver versions in 19 regimes.
Reachable states equalled ideals for each winning installation. Selected results follow, with $T=10000$ unless shown.

| $N$ | $L$ cap | $T$ | $V$ | Mul / Prime | Bits | Covers | Proven $J$ |
|---:|---:|---:|---|---|---:|---|---:|
|100|12432| |SDMQ|prepared / RE|12432|S→M|13410889|
|100|12544| |SDMQ|prepared / RQ|12544|S→M|13410817|
|100|13024| |SDMQ|prepared / RR|13024|S→M|13410635|
|100|14512| |SDMQ|interned / RE|14512|none|13262090|
|100|16384| |SDMQ|interned / RR|15104|none|13261836|
|120|13000|990|SDMQ|prepared / inverse|12608|S→M, D→Q|13460616|
|120|13000|960| |infeasible| | | |
|120|16384|960|SDMQ|interned / inverse|14704|D→Q|13311817|
|120 forward only|16384| |SMQ|prepared / scan|14880|S→M, S→Q|11675309|
|120 forward only|16384|990|SDMQ|interned / inverse|14704|D→Q|12302147|
|120 forward only|13000| |SDMQ|prepared / inverse|12608|S→M, D→Q|12450946|

At 120 the direct keys fail on 101. At 119 scan versus inverse gives $(0,0,3242,2272)$ after joint relinking
with prepared Mul, $L=16384,T=10000$ and $S$ held. Standalone with forward tables the bit delta is $7584-8576=-992$.
At 13000 bits and 990 ticks neither Mul replacement fits. With room, interning costs 2096 more joint bits
but saves 74399 ticks per sweep. Iteration loses even on joint bits. Without inverse assessment, scan avoids
$979370+3(10100)=1009670$ rehearsal ticks but needs 3841 ticks at peak. The edges certify this catalogue's
preparation requirements. C2 alone does not compel separate rehearsal before a legal probe.

## 6. Solver checks on synthetic prices

**Strict-order oracle.** For $h=5,6,7$ index modulo $h$. Atoms $r,u,v$ cost 2,3,4. Price equals peak, $T=23$.
Skill $i$ can use raw $r$ at 8 for zero or $20+i$ otherwise, predecessor $i-1$ with $u$ or $i-2$ with $v$
at 4 each, or both with $uv$ at 1. Forward requires $h-1$ at prices $(4,9)$ with $(u,v)$,
inverse $h-2$ at $(14,4)$. Independently enumerate fitting inventories and strict orders on subsets by adding
a new maximal point over each ideal, requiring its label to be greatest among the resulting maximal points.
This gives unique recursion. Test minima and (H) at insertion since later additions preserve the past. For faithfulness
compare reachable sets with ideals. Check objective and membership of $(V,E,B)$ among all minimizing triples.

At $L=5$ both versions give chains from 3 through $h-1$ at 48/55/63. At $L=9$ compulsory winners
are chains 0234/0245/02456 at 35/38/44, faithful minima 38/44/45. For compulsory orders at $h=5,L=9$ joint price 3
ties chain 0234 and fork $0\to2\to\{3,4\}$ at 37. At 4 only the fork wins. $h=7,L=9,T=7$ has no root.
All 15 comparisons passed, including infeasibility.

**Scale.** Use $w=10,20$ cyclic strands $i$ from zero, five skills $A$ through $E$ indexed $k=0,\ldots,4$.
Each owns $32(5+((3i+k)\bmod5))$ bits and shares 160 within strand. Adjacent pairs $2j,2j+1$ share another
128 for B. $L=1200w,T=190$. Write price (also peak) followed by support, offsets relative to $i$, % for remainder.

* A $45+i\%5$ raw, B $64+i\%7$ (A), C $190+5(i\%4)$ raw / 185 (A) / $90+(7i)\%31$ (B).
* D 170 (C) / $85+(11i)\%31$ (C,B+1), E 150 (D) / 117 (D,B+2) / $95+(13i)\%31$ (D,B−1).
* Forward 140 (E) / $90+(3i)\%19$ (E,B), inverse 175 (D) / $100+(5i)\%19$ (D,B+1).

| $h$ / order | Rows / atoms | Variables / constraints | Compile / solve s | Skills / covers / pairs | Bits | $J=$ bound |
|---|---|---|---|---|---:|---:|
|50 compulsory|133 / 65|428 / 691|0.0078 / 0.0144|43 / 49 / 119|11872|7105|
|100 compulsory|265 / 130|855 / 1381|0.0145 / 1.0263|88 / 100 / 247|24000|14148|
|50 faithful|133 / 65|2878 / 5318|0.0437 / 0.0193|43 / 33 / 57|11872|8362|
|100 faithful|265 / 130|10755 / 19836|0.1593 / 0.0599|88 / 68 / 118|24000|16770|

All four proved optimal. Relaxing only storage to $1344w$ gives compulsory minima 6485/13081,
only time to 205 gives 6886/13859. Times cover model construction and solver calls on supplied profiles.
These are structured optimization tests. Only §5 has C2 replay evidence. No general solve-time bound follows.
