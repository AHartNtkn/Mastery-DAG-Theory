# S1 Grade 4 scale and realism audit

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

Baseline `4b6b49b`. E3 catalogs 140 Math Academy topics in seven units. The Grade 4 specification compares against **101 symbolic topics**, defers 25 visual topics to F1, and excludes 14 verbal topics, including number names and story interpretation. The specification declares mathematical requests, representations, guarded routes and replay profiles. It derives the certification scopes and prerequisite covers. [E3 syllabus](../../E3-grade4-math-academy-syllabus.md), [Grade 4 specification](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_full.py), [F1](../briefs/F1-automatic-visual-representation-generation.md).

## Revisions established by S1

| Finding | Resolution and executable check |
| --- | --- |
| Hand-supplied $\mathcal D_h$ made width and case partitions part of the input. | M4a-auto derives sublevels of replay observables. M4a-domain fixes cut values at $0,1,2,4,\ldots$, preserving predicate thresholds as new rows arrive. The 236 inputs give 296 labels and the pool 399. [Discovery](M4a-auto-difficulty-discovery.md), [verify_m4a_auto.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a_auto.py). |
| Edge pricing rewarded a nearly linear depth-67 curriculum. Proper subscopes could substitute for full certifications. | (H) requires a strictly positive marginal on each actual cover, (F) requires supported culmination at the full level, and $\omega_Rr$ charges inherited compulsory pairs. The revised 236-input designs have depth 5–9 edges across reported regimes. [Structural theorem and diamond test](S1-revisions-dag-structure-and-scoping.md), [verify_s1_revisions.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1_revisions.py). |
| Exact grounded matching gave zero transfer for important loop-control repetitions. | E4 motivates case-sensitive reuse. M4a-transfer matches parameterized P/T/I transition keys under a local observation, keeps facts grounded, and retains residual $\eta=1/4$ on practiced uncovered occurrences in this experiment. On the 236 inputs the division stages lower the sharp capacity from 110 to 95. [E4](../../E4-procedural-transfer-loop-generalization-and-length-effects.md), [transfer theorem](M4a-transfer-parameterized-and-coordination.md), [verify_m4a_transfer.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a_transfer.py). |
| Summed raw attempt load gave weak incentives for splits above feasibility cliffs. | A fixed fully automatic $R_s$ separates acquisition excess from routine work, and $\Phi_s$ prices excess above a comfort level with one exact convex hinge. The raw capacity cap still applies. [Load theorem](M4a-load-novelty-and-convex-overload.md), [verify_m4a_load.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a_load.py). |
| The 236 inputs hid extreme workloads and an unsupported transported cover. | The 1,980-input pool raises the transported peak from 110 to 369. Under the frozen bounds, 59 inputs in 11 requests fail even with full automaticity and zero fan. For example, $9899/99$ costs at least 360 against $47/2$. Witness sufficiency, stratified mass transport and CEGAR give 1,708 witnesses with ambient IDs after one batch of 1,472. [Domain theorem and legacy audit](M4a-domain-coverage-and-stability.md), [verify_m4a_domain.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_m4a_domain.py). |

## Pool-calibrated verification

For each request $q$, take $b_q=5+\max_{x\in P[q]}d_{qx}(V_{89})$. Here $V_{89}$ contains every observed full label except *Accumulate place-valued partial quotients*, the same full projection as the baseline witnesses. Each $d_{qx}$ is the exact minimum over all accepted eligible routes, priced with the repertoire's automatic coverage and fan. For paper division the pool worst is $723/2$, so the bound is $733/2$. The fresh bounds are fixed before the readiness sweep. Each request gives equal mass to its attained shape strata and uniform mass within each stratum. The witness run inherits mass by certified pricing cells.

The ascending rank and scope-size sweep grants every earlier affordable helper. Antitonicity makes its reached set an upper bound on every feasible history. The terminal relaxation requires each input to have a route whose outer full labels were reached and whose work under complete automaticity and zero fan fits its bound. Thus a blocked input at the preceding quarter-unit lattice point proves infeasibility at every smaller cap. A supported, culminating Hasse witness at the first passing lattice point proves sharpness. The verifier runs both checks on the witnesses and the original pool. [verify_s1_pool.py](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1_pool.py).

The lower-bound obstruction in both dictionaries is the paper quotient $603/3$. On the witnesses the sweep reaches 87 full-only labels at $1475/4$ and 392 automatic labels at $1463/4$, with no eligible passing route for that input. The first relaxed passes are 369 and 366 respectively. The sweep can use full labels in place of their proper stages once attained for descendant pricing, since this experiment has no preparation offers and full coverage subsumes those stages.

At 366 the automatic DAG uses one proper bring-down stage. Its predicate allows at most one nonzero quotient-digit return in every successful isolated replay, covering 928 entries. The step costs 128 with automatic reference 118. Its cover into full bring-down saves 3, lowering that head from 369 to 366 in the order. The stage also helps expression evaluation, pattern recognition, Euclidean reduction and mixed-number subtraction. The 236-input certificate instead uses the quotient-digit fresh-work cut at 32 and the bring-down fresh-work cut at 128. Pool calibration preserves a strict readiness advantage with a different stepping stone.

The widest pool fork has 18 supported children. *Shift and sum partial products* helps whole-number product routines, fraction comparisons and products, unit conversion and rectangle area. The unsplit longest path runs from borrowing across zeros through subtraction, quotient-digit and bring-down routines, then Euclidean reduction and fraction cancellation. The sharp automatic graph also has a seven-edge path through the bring-down stage, its full label and divisor testing. These crossings share priced arithmetic work across units **(a)**.

At the comfortable cap $t=389$, twenty units above the full-only threshold, the paired progressive witness adds Add $W_4$, Subtract $W_2$ and $W_4$, and the sharp bring-down stage. Their respective marginals on the next same-schema level are $3/4$, $9/2$, $9$ and $3$. The Subtract $W_4$ stage also saves 27 on quotient-digit work. The four-stage redesign **loses** under balanced O on the expanded domain. It adds 4 vertices, 82 compulsory pairs and $45/4$ in overload charge for an exact increase of $389/4$ in $J_O$. Terminal prices agree. On the 236-input baseline the independently checked Add $W_4$, Subtract $W_2/W_4$ and quotient-digit work-32 witness instead lowers balanced $J_O$ by 333 at $t\ge110$. [236-input verification](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1.py).

A separate direct run on all 1,980 inputs at 389 rebuilds the witness with the three column stages alone. It passes all 66 bounds with exact Hasse covers and complete culmination, has $(n,e,r)=(92,116,433)$ and preserves the same exact terminal prices. Its $J_O=37170809840257/7317500400$ **beats** unsplit full-only by $179/4$. Adding the bring-down stage to that redesign raises $J_O$ by 142. This comparison uses the same three automatically discovered width scopes and the same witness construction, with only those scopes passed as the progressive stages. [Pool witness and audit functions](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_s1_pool.py).

### Verified graph metrics and exact scores

Depth is in cover edges. The scores use balanced weights $(1,1,1,1)$ and unit task weights. L, N and O use $(\rho,c,\gamma)=(1,20,0),(0,20,0),(0,20,16)$. The exact summed terminal mean $D$ is $89714/105$ on the 236 inputs and $7094053821157/7317500400$ on each pool-calibrated DAG.

| Design | Cap | $n$ | $e$ | $r$ | Depth | Components | Forks / joins | Max out / in |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 236 full-only | 110 | 89 | 111 | 376 | 7 | 13 | 11 / 35 | 18 / 4 |
| 236 automatic | 95 | 91 | 113 | 412 | 8 | 13 | 11 / 35 | 18 / 4 |
| Pool full-only | 369 | 89 | 112 | 373 | 7 | 13 | 11 / 35 | 18 / 4 |
| Pool automatic | 366 | 90 | 115 | 394 | 7 | 13 | 12 / 36 | 18 / 4 |
| Pool progressive O | 389 | 93 | 119 | 455 | 8 | 13 | 14 / 37 | 18 / 4 |

| Design | $J_L$ | $J_N$ | $J_O$ |
| --- | ---: | ---: | ---: |
| 236 full-only | `723223/210` | `167414/105` | `465614/105` |
| 236 automatic | `1482881/420` | `686771/420` | `1824131/420` |
| Pool full-only | `34055384044957/7317500400` | `12618766623157/7317500400` | `37498267983157/7317500400` |
| Pool automatic | `35131056603757/7317500400` | `12830974134757/7317500400` | `38530035539557/7317500400` |
| Pool progressive O | `36010986026857/7317500400` | `13301123535457/7317500400` | `38209894897057/7317500400` |

## Comparison with E3 by unit

Counts assign each certification to its schema's reporting unit, including callable helpers. Topic counts are syllabus slots. The comparison classes are **(a)** justified compression or granularity, **(b)** external pedagogical convention and **(c)** documented modeling boundary.

| Unit | E3 | 236 full / auto | Pool full / auto / O | Discrepancy assessment |
| --- | ---: | ---: | ---: | --- |
| 1. Operations & Algebraic Thinking | 5 | 6 / 6 | 6 / 6 / 6 | **(a)** The formal domain separates expression compositions in both operand positions and explicit production and recognition of constant-step and constant-ratio patterns. **(c)** Translation from a story or comparison statement is outside the symbolic request interface. |
| 2. The Number System | 13 | 7 / 7 | 7 / 7 / 7 | **(a)** Digit access, expansion, folding, comparison and regrouping span multiple widths. One rounding routine exercises down, up and carry-through-nine cases. **(b)** The prompt specifies the rounding place and the presentation supplies the base-ten and tie conventions. **(c)** Number names are outside scope. |
| 3. Addition & Subtraction | 13 | 9 / 9 | 9 / 9 / 12 | **(a)** Repeated columns and borrow-across-zero work share routines across widths. Three-term sums and symbolic estimates retain their own tasks, with a prescribed rounding rule **(b)**. **(c)** Padded-digit access provides alignment, so it cannot measure separate practice in aligning unequal operands. Reliability and spacing could warrant a finer teaching sequence. |
| 4. Multiplication | 17 | 16 / 16 | 16 / 16 / 16 | **(a)** Table products, a row and shifted partial products share work across widths, while factor/multiple tests, primes, common factors and multiples, base-ten shortcuts, repeated addition/subtraction and estimation have distinct work. **(c)** The area-model representation goes to F1. |
| 5. Division | 11 | 10 / 12 | 10 / 11 / 11 | **(a)** Inverse-table, trailing-zero, quotient-digit and bring-down routines support the general route and numeric remainder tasks. The checked grammar contains positional partial quotients, including remainders. The witnesses cover the same quotient/remainder contract with long division and guarded shortcuts, so a separately certified partial-quotients repertoire is optional. **(b)** Teaching both written methods is a curricular choice. **(c)** Visual models and contextual remainder interpretation lie outside this test. |
| 6. Fractions & Decimals | 27 | 28 / 28 | 28 / 28 / 28 | **(a)** Shared exact scaling and reduction serve comparison, mixed-number conversion, products and least-common-denominator work. The domain retains benchmark and common-denominator comparison routes, four directional decimal conversions and hundredths alignment. Helpers account for extra certifications even where lessons combine them. **(c)** Decimal precision and denominator coverage are bounded by the declared profiles. Visual fractions, number names and story applications have the stated scope exclusions. |
| 7. Measurement & Data | 15 | 13 / 13 | 13 / 13 / 13 | **(a)** A unit-ratio routine spans length, mass, volume and time. Adjacent and missing angles reuse arithmetic. Symbolic rectangle perimeter, area and inverse-side tasks add coverage, and triangles and quadrilaterals classify given numeric attributes. **(b)** Unit tables and geometric classification conventions are explicit declarations. **(c)** Locating attributes in a diagram, using a protractor and reading line plots belong to F1. |
| **Total** | **101** | **89 / 91** | **89 / 90 / 93** | Counts include automatically scoped stages and callable helpers. |

The remaining limits are **(c)**. The values of $\eta,\rho,c,\gamma$ and the terminal slack are experiment choices. The trace model covers execution effort and has no calibrated per-step reliability, recovery, spacing or target population beyond this pool. Exact small-benchmark CP-SAT key agreement was verified. Closing the solver gap and establishing primary and canonical optimality at 399 labels belong to S3. [CP-SAT regression](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_solver_mip.py), [S3](../briefs/S3-approximability-and-realistic-tractability.md).

## Gate verdict — Pass

All three pool-calibrated graphs have exact Hasse covers, zero unsupported covers, zero missing or non-preceding culminations, and pass all 66 terminal bounds. Direct validation on the 1,980 inputs agrees with the 1,708 witnesses on the two sharp thresholds and every request's exact worst and mean, as well as step prices, references, cover marginals and scores. Depth stays at 7–8 edges with 11–14 forks and 35–37 joins. Across the seven units the differences are explained by sharing, granularity and the declared curriculum and modeling boundaries. The tested four-stage O design's higher score is a tradeoff among admissible DAGs. The gate passes for this finite symbolic domain and its explicit effort settings.

The pool SHA-256 is `3fd94929918710aa280017f13188cbaa495475f06162c588d3b6273b8b7b0690` and the witness SHA-256 is `366470ad40f55f936ba8e579b8fa7a8bdd749fd39f9ab66a8604bdc3ad1961e0`. Python 3.10.12 runs with hash seeds 0 and 42 exited successfully with byte-identical stdout, SHA-256 `11903f41de442bfd8a88875bbdf9405f2af0d6ddc391fd3d15cf6b2be76b47a6`.

## Reproduce

```bash
for seed in 0 42; do
    PYTHONHASHSEED=$seed PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps \
        /usr/bin/python3 scripts/verify_s1_pool.py > "/tmp/s1-pool-$seed.stdout" || exit
done
cmp /tmp/s1-pool-{0,42}.stdout
```
