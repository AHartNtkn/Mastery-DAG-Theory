**Tentative solution (unapproved working baseline; Revision 1 audited by orchestrator) · Baseline a7d8ac3**

# R2c. Propositions, tasks, and skills

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

Two constructions below answer the **same midpoint request**. One proves equality of the half angles.
The other intersects two open segments and proves no angle equality at all.
Only the first exports the angle proof for a later client. That difference survives even in a plane with a unique midpoint.

## 1. What can be inferred?

Fix admissible [R0](R0-non-cheating-theory-input.md) data $(T,R,Q)$.

* A **proposition** here is a mathematical claim $F(\vec x)\models_T\exists\vec y\,H(\vec x,\vec y)$.
  Keep the hypothesis domain and the witness relation there, extensionally in every $T$-model at the given sorts,
  up to renaming. Validity alone would identify all theorems. A proof and a witness selector are extra data.
* A **task** $q\in Q$ specifies names, input fields and formats, givens, requirements, answer formats and a test $B$.
  Each admitted spelling tuple $u$ gives the obligation $K_u\models_T\exists\vec y\,B([u],\vec y)$ over **values**.
  Indeed every initial realization extends along a successful R0 run, so take the values of its in-scope answer spellings.
  Keeping only some goal conjuncts gives component claims. These claims forget how witnesses are represented.
* A **construction route** here is a checked R0 §2 derivation with represented roots and goal evidence.
  Use [R1b §5](R1b-cold-start-discovery.md) backward slices, retaining entire binders and literal pointer goals.
  A successful [R2b §3](R2b-mastery-dependent-search.md) **search route** additionally records ordered attempts,
  choices and checks up to fresh renaming, with debits alongside. A slice alone proves no Wake reach bound.
* A **citation** $P\to P'$ records an invocation of $P$ in a specified proof of $P'$.
  A proof collection ordered by earlier results gives a citation DAG. Expand the uses for replay.
  The resulting premise wires point to actual receipts, even when a textbook names no lemma.
* A **skill** is a nonempty open piece of a checked solution DAG as in
  [R1a §§1–2](R1a-derived-skills-and-coupled-library-learning.md). The guard matches typed resources,
  identity partitions, exact term supports, literal imports and external probes. Rigid replay exports all results,
  including fresh tuples with their whole heads. Identify by open graph isomorphism preserving these data,
  actions, ordered operands and wires. A skill serves $q$ if an instance factors a checked solution of $q$.
  Compose by literal wiring and fresh renaming. Induction over the replay extends each realization for every
  legal joint witness choice. Different name tokens may denote the same point.
  As in [R2a](R2a-peer-reversible-moves.md), a client's choice of export or direction is a use of the graph.

**Non-collapse.** In R0 §4 decimal addition take two requests with raw inputs and the same sum equation,
one accepting raw words and one requiring canonical output. The value obligations agree at every input.
The canonical construction serves both, yet only the raw request accepts `0105` for `47+58`.
Conversely a single request can carry several claims, e.g. each radius equation below and their joint realization.
Sections 3–4 witness one task with two nonisomorphic whole skills and one open skill used across tasks.
Identifying by proposition or even full task would give one answer to whether the angle receipt is exported.
The two graphs give different answers.

**Preparation.** In a selected R1a §3 plan draw $s\to t$ exactly for a written reference $\ell$ to $s$
inside definition $t$. Strict expansion size orders the DAG. Its ancestors are compulsory for that preparation.
At a tie-broken minimum or after inlining cleanup every such site satisfies $R_\ell<D_s-h$,
comparing the maximum invocation cost with the child's preparation cost net of its header.
Otherwise one-level inlining preserves primitive prefixes, exposes instructions costing at most $D_s-h$,
and cannot raise surviving reserves. It reduces the unfolded call count. The inequality alone cannot pay for setup.

For search fix the R2b context, mode, observation $o$, cap $K$ and best-branch or committed-policy convention.
Write $C_M(o)$ for minimum prefix cost witnessing $o$ under that convention, infinite if absent.
A gain $C_{M\cup\{s\}}(o)\le K<C_M(o)$ for allowed states witnesses local help.
Within a family of allowed states, $s$ is compulsory for $o$ by $K$ iff some state succeeds
and $C_M(o)>K$ at **every** state lacking $s$. A single gain generally leaves other states untested.

## 2. The entire geometry input

Use [E5 §1](../../E5-euclid-zx-and-adversarial-domains.md) for the subject and later proof comparison.
Take points, nonnegative lengths and unsigned angles in the intended real plane.
Write $xy=d(x,y)$, $\alpha(x,o,y)$ for angle at $o$ (zero on a zero arm), and $0,+,<$ on lengths.
$D$ is apartness, $N$ noncollinearity, $O(a,r,c)$ incidence of $c$ on the circle of center $a$ and radius $r$.
$R(o,b,p)$ means $p=o+t(b-o)$ with $b\ne o,t>0$. $B(a,m,b)$ means strict betweenness.
$H(a,b,o,f)$ places $o,f$ in opposite open half-planes of line $ab$.
$I(a,o,b,f)$ means $N(a,o,b)$ and $f-o$ is a strictly positive combination of $a-o,b-o$.

**Public interface.** Only point variables, denoting themselves. Each row declares symbolic names, one given
and one output leaf with two goal atoms. No input fields, constructors, format restrictions or required tests.

| Names | Given | Output | Acceptance |
|---|---|---|---|
| $a,b$ | $D(a,b)$ | $c$ | $ac=ab,\ bc=ab$ |
| $a,o,b$ | $N(a,o,b)$ | $f$ | $I(a,o,b,f),\ \alpha(a,o,f)=\alpha(b,o,f)$ |
| $a,b$ | $D(a,b)$ | $m$ | $B(a,m,b),\ am=bm$ |

**Laws.** Universally close each row separately. Commas conjoin. Only $r,s$ range over lengths.
Expand $S(a,b,r)$ as $D(a,b),\ ab<r+r$, $U$ as $xo=yu,\ zo=wu$ and $V$ as $H(a,b,o,f),H(o,f,a,b)$.
Numbers index this audit only.

| | Premises | Head |
|---|---|---|
| 1 | $D(a,b)$ | $0<ab$ |
| 2 | $0<s$ | $r<r+s$ |
| 3 | $S(a,b,r)$ | $\exists c\ (O(a,r,c), O(b,r,c), N(a,c,b))$ |
| 4 | $S(a,b,r), N(a,o,b)$ | $\exists f\ (O(a,r,f), O(b,r,f), H(a,b,o,f))$ |
| 5 | $O(a,r,c)$ | $ac=r$ |
| 6 | $N(a,o,b)$ | $\exists p\ (R(o,b,p), O(o,oa,p))$ |
| 7 | $N(a,o,b), R(o,b,p)$ | $N(a,o,p)$ |
| 8 | $N(a,o,b)$ | $D(a,b)$ |
| 9 | $H(a,b,o,f)$ | $D(o,f)$ |
| 10 | $D(a,b), D(o,f), ao=bo, af=bf$ | $H(o,f,a,b)$ |
| 11 | $V$ | $I(a,o,b,f)$ |
| 12 | $I(a,o,p,f), R(o,b,p)$ | $I(a,o,b,f)$ |
| 13 | $I(a,o,b,f)$ | $\exists m\ (B(a,m,b), R(o,f,m))$ |
| 14 | $B(o,m,f), ao=bo, af=bf$ | $am=bm$ |
| 15 | $U,\ xz=yw$ | $\alpha(x,o,z)=\alpha(y,u,w)$ |
| 16 | $U,\ \alpha(x,o,z)=\alpha(y,u,w)$ | $xz=yw$ |
| 17 | $R(o,b,p)$ | $\alpha(b,o,z)=\alpha(p,o,z)$ |
| 18 | $R(o,f,m)$ | $\alpha(a,o,f)=\alpha(a,o,m)$ |
| 19 | | $xy=yx$ |
| 20 | $V$ | $\exists m\ (B(a,m,b), B(o,m,f))$ |

**Warrant.** This compass permits a common radius at different centers and selection across a marked line.
For 3–4 put the centers at $(\pm ab/2,0)$. The heights $\pm\sqrt{r^2-(ab/2)^2}$ are both available.
Law 6 takes $t=oa/ob$. Positive rescaling preserves noncollinearity, interiority and angles (7,12,17,18).
For 10 and 14 the difference $d(a,x)^2-d(b,x)^2$ is affine in $x$. For distinct $a,b$ its zero line
separates them by opposite signs and two distinct zeros determine it. Any segment between zeros stays in it.
Neither fact constructs a point. In 20 each open segment meets the other's line by sign change.
The lines have a unique intersection, giving one common point. Its two strict convex combinations imply 11.
Conversely normalize the positive coefficients in $I$ to sum to one for 13.
The cosine rule gives 15–16 including collinear cases, with zero arms handled directly.
The other laws express length, apartness and incidence facts. These are local plane laws for arbitrary configurations.

**R0 §3.** Each joint head shares one witness throughout. Point outputs mark the witness laws.
Their premises and the goals mark $D,N,H,I,R,B,O$, lengths, angles and order, reaching all remaining laws.
Each prompt has just the empty field tuple, realized by a distinct pair or noncollinear triple.
Coincidence or collinearity separates each sole given. To separate goal atoms, take one center as answer
then the other, a strict interior nonbisector then the opposite of the internal bisector on perpendicular arms,
and a noncentral interior point then an equidistant point off the base, respectively.
Section 3 supplies uniform represented answers. No proof order, method label or dependency enters the triple.

**Whole-law independence.** Here are finite structures, one per row index $i$, falsifying exactly law $i$.
Use points $\{0,1\}$ (include $2$ for 14,16), lengths and angles each $\{0,1,2\}$, zero $0$.
Default $d=1$, $\alpha(x,o,z)=d(x,z)$ using the current $d$,
$r+s=\min(r+1,2)$ if $s=1$ and $0$ otherwise, $(<)=\{01,12,22\}$ in pair notation.
$O(a,r,c)$ iff $r=1$. All other predicates full. $Z$ denotes the singleton all-zero tuple of the indicated arity.
Use argument orders above, in particular $N(a,o,b), R(o,b,p), H(a,b,o,f), I(a,o,b,f), B(a,m,b)$.

| $i$ | Changes from defaults |
|---|---|
| 1 | $<$ empty |
| 2 | $(<)=\{01\}$ |
| 3 | $O,N$ empty |
| 4 | $D,H,I=Z$, $N$ iff $a=b=0$, $R$ iff $p=b$ |
| 5 | $O$ full |
| 6 | $D,N$ iff $a=b$, $H,I$ iff $a=b$ and $o=f$, $R$ iff $o=b=p$ |
| 7 | $N$ iff $o=b$ |
| 8 | $D,H,I$ empty |
| 9 | $D,N$ empty |
| 10 | $H$ iff $o=f$ |
| 11 | $I$ empty |
| 12 | $D,N,H,I=Z$, $R$ iff $o=p=0$ |
| 13 | $N,R$ iff $o=0$ |
| 20 | $B$ iff $m=a$ |

For 14–19 start with every predicate except equality empty, including $<$. Write $\delta$ for discrete distance.
For 14 set $d=\delta$ and $B$ full. For 15 set $\alpha(x,o,z)=x$. For 16 set $d=\delta,\alpha=0$.
For 17 and 18 set $d=\delta$, $R$ full and $\alpha(x,o,z)=\delta(x,o)$ and $\delta(z,o)$ respectively.
For 19 set $d(x,y)=x$. On two discrete points the incident lengths determine the third by parity.
These are abstract models. For example 14 fails at $o=f=2,a=m=0,b=1$.
Checked in memory for every $i$ by enumerating each law's universal assignments and testing, whenever all premises held,
whether one witness assignment satisfied every head atom. All 400 model–law checks against the replay declarations
gave the failure sets $\{i\}$, also reproduced by independent enumeration from these tables.

## 3. Four checked derivations

The following names describe replayed regions **after** specifying the input. Take a fresh token at each binder,
retain its entire head and cite the indicated receipts. Reverse equations by explicit symmetry and chain by transitivity.

**Apex $E(a,b)$, 5 actions.** From $D(a,b)$ use 1 and 2 at $r=s=ab$ to get $ab<ab+ab$.
Use 3 at $r=ab$ for $c$ with both incidences and $N(a,c,b)$. Use 5 twice for $ac=ab,\ bc=ab$.
Finish at $c$ for I.1. In each midpoint run name that same local result $o$.

**Angle construction $G(a,o,b)$, 25 actions.** Import only $N(a,o,b)$ on three point tokens.

1. Use 6 for $p$ with $R(o,b,p),O(o,oa,p)$, then 7 and 8 for $N(a,o,p),D(a,p)$.
   Apply 1 and 2 on $ap$. Apply 4 on $a,p$ at radius $ap$ opposite $o$, getting $f$ with
   $O(a,ap,f),O(p,ap,f),H(a,p,o,f)$.
2. Apply 5 twice, reverse $pf=ap$ and chain with $af=ap$ for $af=pf$.
   Use 19 for $ao=oa,po=op$ and 5 for $op=oa$. Chain to $po=oa$, reverse and chain to $ao=po$.
3. Use 9 for $D(o,f)$ and 10 for $H(o,f,a,p)$. With both sides established, 11 gives $I(a,o,p,f)$.
   Use 12 with the marked ray to get $I(a,o,b,f)$.
4. Take reflexivity $fo=fo$. Apply 15 (SSS) to $(a,o,f),(p,o,f)$.
   Use 17, reverse $\alpha(b,o,f)=\alpha(p,o,f)$ and substitute at the right root of the SSS receipt.
   This gives $\alpha(a,o,f)=\alpha(b,o,f)$. Finish at $f$ for I.9.

**Route A, I.10.** Use $E$, then $G$ on its noncollinearity receipt. From $I(a,o,b,f)$
use 13 for $B(a,m,b),R(o,f,m)$. Reverse $bo=ab$ and chain to $ao=bo$.
Apply 18 at $a$, reverse and chain with the angle export of $G$, then apply 18 at $b$ and chain again.
Thus $\alpha(a,o,m)=\alpha(b,o,m)$. Take $mo=mo$ by reflexivity.
Law 16 (SAS) on $(a,o,m),(b,o,m)$ gives $am=bm$. Finish at $m$.

**Route B, I.10.** Use $E$, then 4 with the same $S(a,b,ab)$ and $N(a,o,b)$ for the opposite apex $f$.
Apply 5 twice for $af=ab,bf=ab$. Reverse the second equation of each radius pair and chain,
first for $ao=bo$, then $af=bf$. Use 9 for $D(o,f)$ and 10 for $H(o,f,a,b)$.
Together with $H(a,b,o,f)$ this licenses 20 for one $m$ with $B(a,m,b),B(o,m,f)$.
Apply 14 along $of$ for $am=bm$. Finish at $m$.

Freshness alone would permit coincident apices. Here the side receipt licenses separation in the plane.
Abstract replay uses only the positive facts $H,D$, with no assumption of semantic inequality.
In the plane A's marked $p$ equals $b$ in value. The operational distinction is the actual
mark, interiority, SSS and SAS evidence versus the two betweenness receipts and segment inference.
No difference of final point or even of drawn bisecting line is needed.

**Finish and check.** Emit the point token, read its leaf, prove the defining equation and reverse it.
Substitute the pointer for the token once per answer occurrence, left to right in goal order.
In memory [the kernel](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/primitive.py) checked each action.
[`slice_run` and `verify`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/replay.py) retained every action and replayed from fresh sources
with exact roots and literal goals. Both midpoint certificates used the same request.
Duplicating the first side citation in 20 or citing the first side length for the angle in 16 failed literal premise matching.
Reversing terminal receipts failed all four checks.

| Construction | Before Finish | Finish | Total | Maximum witness depth |
|---|---:|---:|---:|---:|
| Apex | 5 | 6 | 11 | 1 |
| Angle | 25 | 7 | 32 | 2 |
| A | 40 | 7 | 47 | 4 |
| B | 16 | 7 | 23 | 3 |

These are proof witnesses for R1a. In particular the midpoint depths exceed R1b's primitive depth-two bound.

## 4. What the corpus pays to prepare

Ran [production Sleep](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/sleep.py) in memory on the slices in table order.
Use unit weights, $c=\lambda=h=1,\rho=3/2,b=e=d=1/16$. Report **ticks** (16 per unit).
At each call charge $24+\sum(p_s+g_s)+a_i$ over all matching resource types, counting each passing skill once.
Reserve the maximum over actual unfoldings of a written call. Setup per definition is $16(1+N_t)$ plus child reserves.

**One copy each.** Sleep called $G$ twice, $E$ three times and the four-action leaf prefix of Finish four times.
Their respective guards take three names and $N$, two names and $D$, or just one name.
There is one graph per focus type, so the calls cost 29, 28 and 26.
Setup is $16(26+6+5)=592$. Replay is $32\cdot16+2\cdot29+3\cdot28+4\cdot26=758$.
Thus $16J=1350$ against 1808 raw. The apex proof serves both the apex and midpoint tasks.
All calls are in runs. There are **no preparation edges**.

**Two copies of that sequence.** Repetition models frequency only. Each run now calls one whole graph.
These definitions have only point ports and a single literal import each, with no term slots or external probes.
The two-name graphs all pass on the apart pair. Both three-name graphs pass on the noncollinear triple.
Hence retrieval costs $24+3(2+1)+3=36$ or $24+2(3+1)+2=34$ respectively.

| Definition | Expanded | Direct raw | Child | Setup ticks |
|---|---:|---:|---|---:|
| $G$ | 25 | 25 | — | 416 |
| A | 47 | 22 | $G$ | 402 |
| Angle | 32 | 7 | $G$ | 162 |
| B | 23 | 23 | — | 384 |
| Apex | 11 | 11 | — | 192 |

Setup 1556 plus replay $2(3\cdot36+34)=284$ gives $16J=1840$ against 3616 raw.
Both $G$ references reserve $34<416-16=400$. Inlining either alone costs 366 extra ticks.
Rigid repricing and single-call inlining checks confirmed the plan. This is a feasible local result, with no global optimality claim.

**Neither relation implies the other.** E5 records the citation of I.9 in the I.10 proof followed by A.
B solves the identical task without $G$ or any angle calculation. Even A alone cost 752 ticks entirely raw.
Its unique SSS vertex permits at most one occurrence of $G$, hence at most one reachable written call to it.
R1a's unit-weight single-use lemma excludes that choice in every minimum.
Conversely one can write A with every step explicit and no named lemma citation.
The primitive graphs, guards and prices stay fixed, including the selected $G\to\mathrm A$ in the repeated corpus.
The other edge is $G\to\mathrm{Angle}$, internal to the construction of a single proposition.
A textbook citation DAG cannot recover these preparation decisions.
