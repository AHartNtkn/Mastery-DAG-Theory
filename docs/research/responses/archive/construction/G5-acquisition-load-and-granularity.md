# G5 · What makes a skill too large for one lesson?

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft comparative evidence for [Problem 2](../briefs/G5-acquisition-load-and-granularity.md). No unified design selected.** The lowest feasible Grade 4 ceiling was **300.2** when every visit counted (L0) and **195** for each alternative. On the letter tasks the longest scan alone needs at least **5,533** under L0. All three alternatives fit the whole course at 60.

At the same Grade 4 ceiling of 195, counting distinct steps (L1) or pooling repetition across the exercise (L3) left Subtraction, Compare and both rounding skills without introductory lessons. Counting each doubling per step (L2) gave all four a start, often just one example. None of these courses connected Addition to Multiplication or Subtraction to Division or Remainder.

The same implementations can support 57 or 107 stages at the original prices, with the longer course cheaper. Search and implementation choice can change the teaching as much as the load law. Keep both visible in Problem 3 before choosing a design. These results do not calibrate human learning.

## How to read the comparisons

This is a finite experiment under [A1](A1-apex-unified-mastery-dag.md)'s compulsory order. A stage assesses either the full skill or a proper subset cut out by a threshold of zero or a power of two on ticks, paper cells, loop trips or distinct lookups. An introductory stage means a selected proper subset. More such stages need not mean a better sequence. A single exercise can clear the threshold, and two scopes need not be nested. Counts of links refer to immediate prerequisites. Components ignore edge direction. An isolate is a stage with no links in either direction.

For each curriculum add real ticks on the sample, twice the bits in the linked library, 150 per stage, one per ordered prerequisite pair including inherited pairs, and $N+\gamma\max(0,N-50)$ per lesson at its remaining peak $N$. Use $\gamma=8$ unless indicated. Varying that slope tests the price of difficult lessons against a fixed real execution price. A common numerical ceiling compares the laws on the same scale for new one-off steps. It does not calibrate human effort. No skill name, arithmetic property, input width or desired link enters a load, price or feasibility rule.

**Starting courses.** I took G4's structurally agreeing implementation choices and rebuilt the lessons. For each skill in dependency order, enumerate introductory subsets in increasing size, assuming matching full skills are available, keeping the cheapest local lesson list found before order costs. Then give each lesson its available preparation and prune redundant immediate prerequisites until each helps strictly. Recheck the resulting order and price including inherited pairs. This is a heuristic for starting the full search. It can miss a better order or better sharing across skills. The full search can freely change implementations. I also exchanged implementations between runs and rebuilt the orders. This separates effects of the law on the same work from the effects of finding different work to do.

## Exact feasibility on this sample

| Law | 100, 150, 190 | 195 | 250 | 300.1 | 300.2 and above |
|---|---|---|---|---|---|
| L0 | No | No | No | No | Yes |
| L1, L2, L3 | No | Yes | Yes | Yes | Yes |

These are feasibility thresholds, independent of price. A verified course remains feasible at every higher ceiling. All four loads here are multiples of a tenth.

**Lower bounds.** Grant each skill all potentially available full calls. For one possible implementation, examine its nonempty assessment subsets in increasing size, marking a subset reachable if it fits with every reachable strict subset granted. This gives at least as much help as any valid earlier sequence by induction. Even treating every visited lookup as useful can only lower the cost. Where multiple tasks could share a skill, allow perfect familiarity on exposed work until the membership is settled. Each assessment must occur for the first time somewhere, so local coverage cannot excuse it there. Discard impossible alternatives and repeat with the remaining possible calls. At 300.1 the A1 readiness check exhausts Reduce fraction. At 194.9 the analogous count calculation exhausts Mixed Add for each nonlinear law. The verified courses at 195 close those bounds.

**Independent linear check.** Choose one alternative per task. For each active skill give it every matching called skill in full, and repeatedly take the cheapest remaining subset including full until full is reached. At a proposed ceiling, if even the cheapest next subset fails, no admissible order can progress. If one fits, granting it cannot hurt. The largest cost encountered up to full is thus an optimistic threshold. When a skill blocks a lower ceiling, exclude only combinations keeping that exact local membership and adding no new matching called skill. This is safe because fewer calls cannot improve preparation. After 119 rounds the remaining choices below 300.2 were exhausted. This test relaxes linkage and strict help. The positive certificate checks both.

**At 300.2** a verified course has 120 stages, 70 introductory stages, 117 immediate links, 15 components and three isolates. It executes 7,148,436 ticks and stores 180,800 bits. Reduce fraction peaks at 300.2. Introductory counts are 2 1 1 1 1 / 3 2 2 / 2 3 in the order below. The largest set of equivalent descriptions has 27. Subtraction now directly prepares Remainder. Division with remainder prepares Divisors and primality. Addition still does not prepare Multiplication, and Subtraction does not prepare Division with remainder. Exact divide and Multiplicative comparison share one skill. The shared stages are not prerequisites between those two labels. This course fails G4’s optional structural agreement check. Its feasibility alone cannot establish that the Remainder link is necessary.

## Grade 4 · holding the work fixed

All rows in this first comparison use **3,976,954 real ticks, 147,616 linked bits and 49 full skills** on the same 691 assessments. Each has ten weak components. Every row connects Multiplicative comparison → Exact divide. None connects Addition → Multiplication or Subtraction → Division with remainder or Remainder.

Read the ten numbers as **introductory stages before full mastery**. The groups are Addition, Subtraction, Compare, rounding to tens and hundreds / Multiplication, Division with remainder, Remainder / Divisors, Primes up to. Zero means the course goes straight to the full skill. The last column gives the largest number of equivalent descriptions on any introductory stage.

| Law | H | Extra price above 50 | Peak | Total / intro | Links / isolates | Introductory stages by skill | Most descriptions |
|---|---:|---:|---:|---:|---:|---|---:|
| L0 | 450 | 0 | 424 | 59 / 10 | 57 / 9 | 1 0 0 0 0 / 1 1 1 / 1 2 | 15 |
| L0 | 450 | 8 | 341.2 | 107 / 58 | 115 / 3 | 2 1 1 1 1 / 3 2 3 / 2 3 | 22 |
| L0 | 450 | 80 | 341.2 | 117 / 68 | 125 / 1 | 2 2 1 1 1 / 4 2 3 / 3 3 | 22 |
| L1 | 200 | 8 | 195 | 66 / 17 | 67 / 9 | 1 0 0 0 0 / 1 2 2 / 2 2 | 22 |
| L2 | 250 | 8 | 195 | 103 / 54 | 113 / 4 | 2 1 1 1 1 / 3 2 2 / 2 3 | 22 |
| L3 | 210 | 8 | 210 | 68 / 19 | 69 / 9 | 1 0 0 0 0 / 2 2 2 / 2 3 | 22 |

**Why the original collapse is not forced.** At the original prices, the 107-stage L0 course costs 4,325,243.7. G4's verified 57-stage course with these same implementations costs 4,353,194.9. The saving of 27,951.2 is only 0.64% of the latter score. A search stopping at 1% can leave a large difference in teaching unresolved. Raising the price from 8 to 80 gains ten more stages but connects no additional components. A lower count of isolates alone would reward adding introductory lessons even to otherwise separate skills.

**What a stage description means.** G3's S799 selects just two of twelve Primes up to exercises. Each of its 15 tests selects that same set, including ticks ≤ 4,096 and loop trips ≤ 64. One test suffices for display. They are alternative names for one lesson. Their equivalence can break when new examples arrive. All four laws keep S799 on G4's implementation choices. Even 22 descriptions occur on the single-example stage S798. Interpreting a resource limit as a useful curriculum title is a separate problem.

### Can prices buy the missing links?

For each standalone public implementation in the G4 start, try changing just that task to each available alternative calling an installed skill. Rebuild the lessons throughout the course under L0 at H = 450. The table compares the cheapest checked change found per target to keeping the original implementation and rebuilding by the same procedure. Positive amounts are additional **whole-course** cost at the indicated price.

| Extra price | Multiplication | Division with remainder | Remainder |
|---|---:|---:|---|
| 0 | +8,561.7, Addition helps | +17,753.8, Compare helps | No feasible change found |
| 8 | +25,432.7, Addition helps | +35,557.7, Subtraction helps | No feasible change found |
| 80 | +175,798.2, Addition helps | +196,326.1, Subtraction helps | No feasible change found |

At 8 the Multiplication change takes 3,981,960 ticks and 147,104 bits. It uses 115 stages and splits the graph into 16 components. The Division change takes 3,981,114 ticks and 152,736 bits, with 111 stages and 12 components. Both buy real preparation while disrupting other clients. With the original Divisors implementation depending on Remainder, changing Remainder alone leaves up to 49,032 ticks there even after the other full skills in G4’s single-change test. The first exposure would cost at least 4,903.2 for that example with perfect familiarity. See [G4's substitution check](G4-reuse-duplication-and-identity.md). This does not exclude a coordinated change. The tested prices give no evidence that either added link pays for itself in isolation.

## Grade 4 · allowing different implementations

The L2 and L3 searches found faster work. I exchanged both sets of choices across all laws and rebuilt the lessons. The table uses the L2 choices consistently, with **1,045,012 ticks, 147,808 bits, 50 full skills and 13 components** in every row. Multiplicative comparison prepares Exact divide. Neither Addition nor Subtraction supplies any of the three requested links. The column groups are the same as above.

| Law | H | Peak | Total / intro | Links / isolates | Introductory stages by skill | Score |
|---|---:|---:|---:|---:|---|---:|
| L1 | 195 | 195 | 68 / 18 | 66 / 10 | 1 0 0 0 0 / 1 2 2 / 3 2 | 1,374,255.6 |
| L1 | 450 | 203 | 67 / 17 | 65 / 10 | 1 0 0 0 0 / 1 2 2 / 3 2 | 1,374,144.1 |
| L2 | 195 | 195 | 107 / 57 | 114 / 4 | 2 1 1 1 1 / 3 2 2 / 3 3 | 1,390,589.6 |
| L2 | 450 | 278.8 | 105 / 55 | 112 / 4 | 2 1 1 1 1 / 3 2 2 / 3 3 | 1,388,850.0 |
| L3 | 195 | 195 | 69 / 19 | 67 / 10 | 1 0 0 0 0 / 2 2 2 / 2 3 | 1,377,857.3 |
| L3 | 450 | 210 | 68 / 18 | 66 / 10 | 1 0 0 0 0 / 2 2 2 / 2 3 | 1,377,806.3 |

The second set of choices, found by L3, changes how Remainder From Quotient is computed. Those choices give equal prices and counts except that L1 and L3 each have nine isolates. Prices compare courses **within** a law at fixed weights. The two uses of the same ceiling do not imply equal experienced effort. Changing the ceiling from 195 to 450 changes the number of stages but leaves these ten counts unchanged for each law.

**What got faster.** Primes up to drops from 3,266,565 to 671,347 ticks, primality from 216,308 to 38,423, Divisors from 188,718 to 30,870 and Missing addend from 2,454 to 1,463. Primes up to still calls primality. Primality and Divisors now work independently of Remainder, and Missing addend has its own implementation. The faster choices also pass G4's structural agreement test. Agreement allows a skill to work alone. Under L0 even the faster standalone primality and Divisors each need over 600 units at perfect familiarity on their longest exercises. The cheaper physical choices are therefore unavailable at 450. Under L1–L3 they save 2,931,942 ticks for 192 extra bits but separate more of the curriculum.

**Are the stages useful?** At H = 195, L2 selects nested sets of 1 → 10 → 23 assessments for Addition, 1 → 16 → 28 → 34 for Multiplication, 4 → 7 → 12 for Division, 2 → 4 → 12 for Remainder and 1 → 2 → 8 → 12 for Divisors. Compare starts with two examples. Subtraction and both rounding skills start with one. That first Addition lesson is just 0 + 0. The next admits all examples taking at most 128 ticks. For 3 + 8, 100 + 170 and 675432 + 1284567, cold L0 loads are 57, 130, 352. L1 gives 51, 66, 74, L2 gives 57, 106, 167 and L3 gives 53, 74, 90. The peak cold subtraction loads under L1, L2 and L3 are 63, 140 and 76. All fit at 195. L2 buys an introductory stage on price. L1 and L3 advance straight from 0 + 0 to full Addition. L1's three introductory multiplication examples are selected by at most two distinct lookups. The sample shows sensitivity to exercise length but supplies no criterion for sufficient practice or a place-value syllabus.

On the faster Primes up to implementation S799 itself is absent. Its two inputs, bounds 0 and 9, reappear together as S719 with eight equivalent descriptions. L2 adds bounds 31 and 33 next, then reaches all twelve. Its very first stage, just bound 0, has 21 equivalent descriptions. A different lesson number can mask nearly identical teaching.

**Search sensitivity.** L1 at 200 initially kept the slower G4 choices. At 195 the faster starting course survived the full search and cut the score by over 2.9 million despite the tighter limit. Before rebuilding, the L2 search at 250 returned 58 stages (8 introductory), 53 links and 10 isolates at 1,399,247.8. The L3 search at 210 returned 54 (4 introductory), 49 links and 9 isolates at 1,380,690.6. Both had the faster physical totals and 13 components. Neither staged the five foundational skills or Multiplication. Even the tighter 195 courses above beat those prices under their respective laws. So an apparent collapse in one time-limited run cannot establish a preference of the objective.

## What changes in a lesson

Use the same checked work and possible lessons as [A1 §§2–4](A1-apex-unified-mastery-dag.md). A step is identified by its executed site and successor. A lookup uses the directed table, both cues and the response. A previous narrower lesson covers its own examples. A mastered called skill covers its checked calls, a partial skill only its exact practiced inputs. Take the union, even for nested calls. On the remaining visits, grant familiarity only where A1 permits it, including the replay test for useful lookups. The benchmark allows one probe trial. A missed witness can make work look new.

For **each assessment separately**, let $U$ count remaining visits by key and $V$ count just the unfamiliar ones. Write $T(X)=\sum_k X_k$ and $D(X)=|\{k:X_k>0\}|$. Charge

$$
0.1 F(U)+0.9 F(V).
$$

The lesson load is the maximum over its assessments. Use the same ceiling $H$ for every lesson in a run. A prerequisite must strictly lower this maximum when all other earlier stages remain available. The order is compulsory. A saving need not be essential for feasibility.

| Law | $F(X)$ | What a learner pays for |
|---|---|---|
| L0 | $T(X)$ | Every visit, exactly A1 |
| L1 | $D(X)$ | One charge per key, at the unfamiliar rate if any visit is new |
| L2 | $\sum_{k:X_k>0}(1+\lfloor\log_2 X_k\rfloor)$ | Each key and each doubling of its visits |
| L3 | $D(X)+\lfloor\sqrt{T(X)-D(X)}\rfloor$ | Distinct steps plus one shared allowance for sustained repetition |

L3 tests a separate effort for keeping a long exercise going. It grows without a fixed cap and makes no claim to measure working memory. The split into two counts matters when the same key is familiar inside one call and new elsewhere. For eight uncovered visits with one new, L2 costs $0.1(4)+0.9(1)=1.3$. Calling the entire key familiar would give 0.4. Charging two independent groups can perversely raise load on learning one visit, for example splitting three new visits into two new and one familiar costs 2.1 instead of 2.

**Why the calculation works.** For a fixed choice of implementations and target, more preparation only decreases both count vectors coordinate by coordinate. Each function is nondecreasing, including L3 since the repeat count is $\sum_k\max(X_k-1,0)$. Maxima preserve this direction. Plateaus can erase a strict saving. A1's ordinary counts by prerequisite sets suffice for L0. Two visits with identical eligibility could be one key twice or two keys once each. L1 distinguishes those. L3 distinguishes three visits to one key from three visits to three keys. Four visits split 3+1 or 2+2 also differ under L2. Keep the key alongside both eligibility conditions, apply the conditions first, then sum across all surviving pieces of that key before pricing. This also works with [the compact solver](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/solver.py) because its call segments retain key counts. Pricing segments independently would let call boundaries change the answer. Use the same calculation for every withheld prerequisite. A linear lower bound on first exposure cannot prune nonlinear searches.

**What can fool each law.** Consider a loop that visits one step 10, 100 or 10,000 times, with all other work fixed. The following are isolated repetition tests, with the whole count new. Fully familiar costs are one tenth.

| Law | 10 | 100 | 10,000 | Failure |
|---|---:|---:|---:|---|
| L0 | 10 | 100 | 10,000 | Copying the same mark can exhaust a lesson even after perfect practice. |
| L1 | 1 | 1 | 1 | An exhaustive retry loop looks as easy to acquire as a single attempt. Width alone adds nothing. |
| L2 | 4 | 7 | 14 | 64 and 127 tie. Four sites visited 16 times cost 20 against 7 for 64 visits to one site. The same amount of work can look cheaper in a loop. |
| L3 | 4 | 10 | 100 | One repeated step among ten keys and ten equally repeated steps cost the same at equal total visits. Coordination can disappear. |

All four ignore visit order at equal counts and eligibility. Alternating two operations can cost the same as finishing one before starting the other. All also inherit the lesson maximum. A hundred assessments each using a different new lookup can have the same peak as one. Storage still prices tables, and real time still prices brute force. Neither measures how many separate facts a learner must acquire in one lesson.

## Where the work goes

I reconstructed [G3](G3-apex-grade4-vs-math-academy.md)'s 63-stage curriculum and verified its score of 4,375,200.4. The 58 family labels share 54 public tasks. The 691 distinct assessments each count once. For this diagnostic only, grant every other installed full skill before each task and no local practice. This measures the scope for call coverage, even when the chosen order grants less.

| Per assessment | Min | Q1 | Median | Q3 | Max |
|---|---:|---:|---:|---:|---:|
| Cold ticks | 45 | 132 | 257 | 569 | 657,131 |
| Distinct step keys | 42 | 90 | 151 | 202 | 415 |
| Distinct lookup keys | 0 | 3 | 6 | 21 | 416 |
| Ticks per distinct key | 1 | 1.30 | 1.73 | 2.89 | 894.06 |
| Loop trips | 0 | 6 | 12 | 33 | 36,979 |
| Uncovered ticks | 45 | 98 | 114 | 145 | 3,721 |

Quartiles take ranks 172, 345 and 517 from zero. Of 3,977,305 ticks, calls can cover 3,829,582. Primes up to alone accounts for 3,266,565 ticks, with 10,195 left across twelve assessments. The largest remaining single exercise is Product Then Divide at 3,721, where the chosen public comparison skill differs from the one used internally. The [G4](G4-reuse-duplication-and-identity.md) starting choices address that mismatch. The corpus therefore mixes long repetition, mismatched prior teaching and short exercises with many distinct steps.

| H | Cold exercises over H | Still over H after calls | Example obstruction across all alternatives under L0 |
|---|---:|---:|---|
| 450 | 229 | 70 | Feasible with preparation |
| 250 | 350 | 98 | Reduce fraction after eliminating unavailable earlier skills |
| 190 | 430 | 121 | Mixed Add |
| 150 | 485 | 158 | Mixed Add and Primes up to |
| 100 | 593 | 478 | Also Division with remainder, Divisors and others |

The counts are exercises, not failed lessons. The last column uses the solver's optimistic first-exposure check on the entire catalogue. Independently, even granting all possible calls and treating every visited lookup as useful, Mixed Add needs at least 195 under **all four** laws. Its nine retained alternatives have optimistic thresholds of 195 or 198 under each nonlinear law. A tight common ceiling can therefore fail on the variety of new work in a short exercise even after compressing repetition.

## Letter and graph control

Fit all 20 nonempty words of length one or two over ABCD for each task. Badge emits A for initial A or B, otherwise B. Recolor, Stencil, Print and Stripe replace ABCD letter by letter with CADB, BBAC, ABCB and DCBA respectively. Proof sheet returns a two-slot graph containing Recolor and Print. The examples supply no decomposition. Print can also be obtained by applying Stencil to Recolor. Discovery found 13, 3, 3, 6, 2 and 6 alternatives respectively in that order.

Assess four cyclic starts at lengths 1–5 for every task except Stripe, including some fitting examples. For Stripe use four starts at lengths 1, 2, 4, 8, 16 and one at 128, 512, 3,072. This gives 123 assessments, 666 traces and 176 possible lessons, with a 120,000-tick clock. This is a scale test. It supplies no estimate of generalization to unseen words.

Every feasible row below spans **29 to 55,330 ticks**, costs **81,140 real ticks and 8,944 linked bits**, and has **four weak components**. Counts are stages / introductory stages, direct prerequisites and isolated stages. The last column names the two skills directly preparing Proof sheet. There are no other cross-skill links. At 45 all four fail (L0 already fails at 450). At 195 and 450 the three nonlinear courses also pass the structural agreement check.

| Law | H | Stages / intro | Links | Isolates | Introductory lessons | Proof sheet |
|---|---:|---:|---:|---:|---|---|
| L0 | 60, 195, 450 | infeasible | — | — | — | — |
| L0 | 6,000 | 13 / 7 | 11 | 0 | One each, two for Stripe | Recolor, Stencil |
| L1 | 60, 100 | 6 / 0 | 2 | 3 | None | Recolor, Stencil |
| L1 | 195, 450 | 6 / 0 | 2 | 3 | None | Recolor, Print |
| L2 | 60 | 12 / 6 | 10 | 0 | One each | Recolor, Stencil |
| L2 | 100, 195, 450 | 11 / 5 | 9 | 1 | All except Badge | Recolor, Print |
| L3 | 60 | 7 / 1 | 3 | 2 | Stripe only | Recolor, Stencil |
| L3 | 100, 195, 450 | 7 / 1 | 3 | 2 | Stripe only | Recolor, Print |

The two choices for Proof sheet reflect different implementations. Equal scores for the two L1 courses preclude attributing the change to the ceiling. L0's zero isolates include skills linked only to their own earlier lessons. A low isolate count can exaggerate integration.

**Stripe exposes the difference.** At lengths 4, 128, 512 and 3,072 the same scan takes 106, 2,338, 9,250 and 55,330 ticks. L1 stays at 48 throughout. L2 rises through 82, 187, 229 and 272. L3 rises through 55, 95, 143 and 283. These are cold loads. The fastest long scan has no called skill to cover it, so even complete familiarity costs L0 at least 5,533 at first exposure. L0 uses lengths one then up to two before full Stripe. L2 jumps from length one to full at a remaining load of 38. L3 jumps from lengths one and two to full at 28.3. Even the laws sensitive to length skip all intermediate long practice here. Introductory stages have at most five equivalent descriptions in these courses.

## Checks and reproduction

Repository `f69197c`. From its root, use the temporary files in this workspace. The launcher sets Python 3.10, bytecode off, the G4 dependencies, fixed hash seed and single-thread numerical libraries. The Grade 4 process caps virtual address space at 3,200 MiB. Its input is the SHA-256 checked G3 fitting checkpoint `/tmp/apex-g3-fitting-routes.pickle`, with G4’s structural choices from `/tmp/g4log`. G3's sample and acceptance tests are rebuilt. The 818 initial alternatives yield 9,888 compact records and 5,400 possible stages.

```sh
bash /tmp/g5/run /tmp/g5/grade.py > /tmp/g5/repeat
bash /tmp/g5/run /tmp/g5/subset.py > /tmp/g5/exchanges.log
bash /tmp/g5/run /tmp/g5/controls.py control > /tmp/g5/letters
bash /tmp/g5/run /tmp/g5/cmore.py control > /tmp/g5/letters-more
bash /tmp/g5/run /tmp/g5/replay.py > /tmp/g5/checked
bash /tmp/g5/run /tmp/g5/replay.py control > /tmp/g5/checked-control
```

The last two commands replay saved courses without relying on parallel search to repeat its choices. Files under `/tmp` are ephemeral. The individual measurements are in `/tmp/g5/scale.tsv`. The exchange script reads the saved choices from `/tmp/g5/log` and uses the same assessments and just the alternatives needed for single replacements. It captures 2,245 traces under a separate 720 MiB address cap. No course gets a discount on physical work.

Each curriculum passed `solver.verify()`. For L1–L3 the temporary prototype changes both the search calculation and the separate certificate calculation. Search merges counts from uncovered call segments. The verifier sweeps raw call start and stop positions, reads individual keys, collects remaining and unfamiliar visits and counts them again, including each prerequisite withholding test. It retains the ordinary membership, linkage, strict help, price and order checks. Identical raw load questions can reuse their answers within one catalogue. This checks the sampled curriculum, without repeating G3's larger fitting and held-out replay.

All curriculum solves used `relative_gap=Fraction(1,100)`, `time_limit=30`, two workers. The gap is a stopping target. The solver polls its deadline between operations. The initial L1 run at 200 recorded 92.4 seconds of search despite that setting. Compilation, independent checks, building starting courses and the separate feasibility calculation are additional. The feasibility check uses satisfaction queries with no price objective. Peak RSS was under 2,034 MiB in the main run, under 491 MiB in the separate reduced checks and under 110 MiB for the control.

| Full Grade 4 search | Score | Lower bound | Gap |
|---|---:|---:|---:|
| L0 at 450, extra price 0 | 4,290,276.6 | 4,260,109 | 0.70% |
| L0 at 450, extra price 8 | 4,325,243.7 | 4,279,536 | 1.06% |
| L0 at 450, extra price 80 | 4,576,142.2 | 4,279,536 | 6.48% |
| L0 at 300.2 | 7,587,067.5 | 4,291,963 | 43.43% |
| L1 at 200, initial | 4,304,794.1 | 1,350,553 | 68.63% |
| L1 at 195, faster start | 1,374,255.6 | 1,364,473.2 | 0.71% |
| L2 at 250 | 1,399,247.8 | 1,351,898.5 | 3.38% |
| L3 at 210 | 1,380,690.6 | 1,365,856.2 | 1.07% |

Gap is the difference divided by the score. The fixed-choice comparisons and exchanges are separately verified feasible courses. They carry no claim of minimum cost. All feasible control searches met the stopping target. Replaying 33 saved Grade 4 results and 17 control results reproduced their exact scores, including repeated starting and final courses.

## Appendix · G3 family measurements

Each row includes all sampled prompts carrying that label. Family counts overlap. The last row counts each prompt once. Step and lookup counts and the ratio are for the longest cold example (first record in case of ties). The three totals are across the row. Peak left is the largest single assessment after other installed full skills are granted.


| Family | n | Cold range | Steps + probes | Ticks/key | Cold / covered / left | Peak left |
|---|---:|---:|---:|---:|---:|---:|
| Fraction to decimal | 12 | 45–47 | 47 + 0 | 1.00 | 560 / 0 / 560 | 47 |
| Decimal to fraction | 12 | 45–60 | 60 + 0 | 1.00 | 690 / 0 / 690 | 60 |
| Digit Value | 12 | 86–109 | 89 + 0 | 1.22 | 1177 / 0 / 1177 | 109 |
| M to cm | 12 | 61–109 | 69 + 0 | 1.58 | 1005 / 0 / 1005 | 109 |
| Km to m | 12 | 79–115 | 90 + 0 | 1.28 | 1239 / 0 / 1239 | 115 |
| Decimal Compare | 12 | 96–124 | 78 + 5 | 1.49 | 1320 / 0 / 1320 | 124 |
| Fraction As Quotient | 12 | 102–124 | 106 + 0 | 1.17 | 1356 / 0 / 1356 | 124 |
| Angle add | 19 | 54–132 | 66 + 4 | 1.89 | 1981 / 0 / 1981 | 132 |
| Decimal Hundredths | 12 | 138–163 | 118 + 0 | 1.38 | 1818 / 0 / 1818 | 163 |
| Multiply by 10 | 12 | 89–172 | 62 + 5 | 2.57 | 1281 / 0 / 1281 | 172 |
| Round to hundreds | 12 | 91–177 | 86 + 4 | 1.97 | 1574 / 0 / 1574 | 177 |
| Round to tens | 12 | 60–179 | 47 + 3 | 3.58 | 1161 / 0 / 1161 | 179 |
| Improper Test | 12 | 129–183 | 144 + 2 | 1.25 | 1869 / 609 / 1260 | 120 |
| Multiply by 100 | 12 | 101–184 | 62 + 5 | 2.75 | 1431 / 0 / 1431 | 184 |
| Compare | 12 | 47–191 | 48 + 1 | 3.90 | 1110 / 0 / 1110 | 191 |
| Fraction add | 12 | 139–218 | 150 + 2 | 1.43 | 1843 / 652 / 1191 | 135 |
| Power Ten Product | 12 | 168–227 | 130 + 3 | 1.71 | 2350 / 1108 / 1242 | 120 |
| Whole-number subtraction | 12 | 67–241 | 59 + 4 | 3.83 | 1493 / 0 / 1493 | 241 |
| Angle Classify | 12 | 172–243 | 152 + 2 | 1.58 | 2612 / 1206 / 1406 | 121 |
| Missing Angle | 12 | 193–245 | 158 + 4 | 1.51 | 2680 / 1182 / 1498 | 134 |
| Fraction Sub | 12 | 178–258 | 175 + 3 | 1.45 | 2372 / 823 / 1549 | 163 |
| Missing addend | 12 | 111–320 | 107 + 6 | 2.83 | 2454 / 1403 / 1051 | 138 |
| Whole-number addition | 23 | 54–352 | 66 + 8 | 4.76 | 2706 / 0 / 2706 | 352 |
| Mixed to improper | 12 | 189–390 | 199 + 20 | 1.78 | 3896 / 2619 / 1277 | 133 |
| Fraction times whole | 12 | 132–406 | 145 + 17 | 2.51 | 2738 / 1602 / 1136 | 113 |
| Add three numbers | 12 | 210–432 | 181 + 7 | 2.30 | 2983 / 1494 / 1489 | 180 |
| Estimate Add | 12 | 247–446 | 211 + 7 | 2.05 | 3871 / 2461 / 1410 | 145 |
| Rect Perimeter | 12 | 269–571 | 197 + 9 | 2.77 | 4731 / 2945 / 1786 | 191 |
| Hr to min | 12 | 299–590 | 121 + 18 | 4.24 | 4686 / 3790 / 896 | 93 |
| Benchmark Fraction | 12 | 246–618 | 215 + 18 | 2.65 | 5142 / 3690 / 1452 | 132 |
| Dividend | 12 | 219–695 | 210 + 37 | 2.81 | 5277 / 3943 / 1334 | 124 |
| Fraction Compare | 12 | 353–711 | 256 + 14 | 2.63 | 6116 / 4244 / 1872 | 211 |
| Rect Area | 12 | 167–715 | 160 + 28 | 3.80 | 4237 / 2863 / 1374 | 142 |
| Remainder From Quotient | 12 | 233–749 | 213 + 38 | 2.98 | 5621 / 4099 / 1522 | 147 |
| Whole-number multiplication | 34 | 49–769 | 67 + 33 | 7.69 | 5560 / 0 / 5560 | 769 |
| Mixed Add | 12 | 433–848 | 388 + 18 | 2.09 | 6263 / 3780 / 2483 | 261 |
| Trailing Zero Product | 12 | 180–906 | 137 + 36 | 5.24 | 5045 / 3650 / 1395 | 141 |
| Mixed expression | 12 | 214–920 | 214 + 30 | 3.77 | 3893 / 2280 / 1613 | 185 |
| Scale Fraction | 12 | 223–950 | 177 + 42 | 4.34 | 6047 / 4636 / 1411 | 135 |
| Division with remainder | 12 | 112–1239 | 144 + 39 | 6.77 | 5333 / 0 / 5333 | 1239 |
| Improper to mixed | 12 | 258–1559 | 209 + 43 | 6.19 | 8602 / 7408 / 1194 | 127 |
| Multiplicative comparison | 12 | 153–1675 | 183 + 47 | 7.28 | 10191 / 9254 / 937 | 112 |
| Rect Side From Area | 12 | 360–1774 | 228 + 44 | 6.52 | 11909 / 10487 / 1422 | 135 |
| Multiply By Quotient | 12 | 275–1877 | 247 + 60 | 6.11 | 10809 / 3619 / 7190 | 1426 |
| Remainder | 12 | 84–2063 | 121 + 50 | 12.06 | 5406 / 0 / 5406 | 2063 |
| Is Factor | 12 | 146–2139 | 183 + 51 | 9.14 | 6143 / 4809 / 1334 | 138 |
| Is Multiple | 12 | 139–2140 | 178 + 50 | 9.39 | 6272 / 4926 / 1346 | 139 |
| Power Ten Division | 12 | 503–3212 | 206 + 36 | 13.27 | 19003 / 17461 / 1542 | 156 |
| Exact divide | 12 | 99–3533 | 150 + 48 | 17.84 | 10807 / 0 / 10807 | 3533 |
| Least Denominator | 12 | 937–3640 | 415 + 72 | 7.47 | 20977 / 19723 / 1254 | 121 |
| Product Then Divide | 12 | 282–4187 | 246 + 78 | 12.92 | 18092 / 2376 / 15716 | 3721 |
| Reduce fraction | 12 | 302–4558 | 323 + 64 | 11.78 | 17460 / 6585 / 10875 | 3669 |
| Greatest common factor | 12 | 151–6021 | 159 + 75 | 25.73 | 13481 / 12279 / 1202 | 144 |
| Least common multiple | 12 | 457–9141 | 398 + 95 | 18.54 | 31734 / 30656 / 1078 | 110 |
| Primality through 100 | 20 | 47–18597 | 178 + 221 | 46.61 | 141850 / 133910 / 7940 | 763 |
| Primality through 120 | 22 | 47–47328 | 186 + 303 | 96.79 | 216308 / 206321 / 9987 | 1065 |
| Divisors | 12 | 171–49032 | 217 + 268 | 101.10 | 188718 / 182229 / 6489 | 1099 |
| Primes up to | 12 | 104–657131 | 319 + 416 | 894.06 | 3266565 / 3256370 / 10195 | 1446 |
| Unique sample | 691 | 45–657131 | 319 + 416 | 894.06 | 3977305 / 3829582 / 147723 | 3721 |
