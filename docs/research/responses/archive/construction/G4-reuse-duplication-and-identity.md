# G4. When does a shared implementation earn a prerequisite?

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for decision.** Keep physical execution costs and verified whole-skill credit. Use structural agreement to find starting curricula, then allow specialization when it pays. A mandatory match can exclude valid clients. G3 already contained a verified, cheaper way to connect Exact divide. For the three inline winners, argument packing is only a small part of the deployment difference. Seven of the nine isolates have no compositional choice to price.

## Grade 4 results

M, D and R mean Multiplication, Division with remainder and Remainder. The three foundation columns test Addition → M and Subtraction → D and → R, including progressive stages. Exact tests Multiplicative comparison → Exact divide. A yes denotes a direct mastery cover. Pooled means both tasks share a skill in a separate three-stage component. Gap is (score − lower bound) divided by score.

| Design | Stages / progressive | Covers | Components / isolates | M | D | R | Exact | Bits | Real ticks | Score | Gap |
|---|---:|---:|---:|---|---|---|---|---:|---:|---:|---:|
| G3 reproduced | 63 / 15 | 58 | 11 / 9 | no | no | no | no | 149,120 | 3,977,305 | 4,375,200.4 | 2.062% |
| Exact implementation | 57 / 8 | 55 | 10 / 9 | no | no | no | yes | 145,792 | 3,984,527 | 4,356,542.1 | 0.820% |
| Structural agreement | 57 / 8 | 55 | 10 / 9 | no | no | no | yes | 147,616 | 3,976,954 | 4,353,194.9 | 0.826% |
| Discounted calls | 57 / 8 | 55 | 10 / 9 | no | no | no | yes | 147,616 | 3,976,954 | 881,915.6 | 7.518% |
| Table learning, first search | 67 / 20 | 52 | 18 / 12 | no | yes | no | pooled | 154,560 | 3,982,302 | 4,508,787.6 | 2.348% |
| Table learning, best checked | 57 / 8 | 55 | 10 / 9 | no | no | no | yes | 147,616 | 3,976,954 | 4,476,234.9 | 1.638% |

Both identity rules restore comparison → Exact divide at load 117, and comparison also prepares Reduce fraction, Product Then Divide and Multiply By Quotient. Structural agreement permits the two input orientations of Multiplication. Exact agreement changes its public implementation, raising that task from 5,560 to 13,133 ticks. The rules impose 385 and 390 pairwise exclusions respectively. The score intervals overlap, so the advantage of structural agreement is specific to the curricula found.

In the first table search, Subtraction and Compare both prepare progressive Division with remainder. Its public Division implementation changes to `1ced5503`. The shared quotient lesson still calls `d68fb954`, so Division no longer prepares it. Addition, Add three numbers and Fraction add become three additional isolates. This is a concrete failure of treating more calls as more coherent teaching.

**Search matters.** Repricing and verifying the structural curriculum under the surcharge beats that first result by 32,552.7. The extra Subtraction edge therefore supplies no evidence that this price favors it overall. The discounted search initially found no feasible solution in time. A second run started with the cheapest verified baseline or identity result at discounted prices, testing cheaper single-isolate substitutions with one full prerequisite. It retained the structural curriculum unchanged. Its connection to Exact divide cannot be attributed to the discount. All nine original isolates stay isolated in every run. Scores across different prices are not comparable.

## What the four experiments change

All start from the same verified alternatives. [A1](A1-apex-unified-mastery-dag.md) charges twice the bits in the linked union, one tick per execution step, 150 per stage, one per strict prerequisite pair and $N+8[N-50]_+$ per stage. $N$ is the largest remaining load on any assessment in the stage. Covered work costs zero, familiar uncovered steps cost 0.1 and other steps cost one. The ceiling is 450. A cover must strictly reduce load with all other predecessors held. A progressive stage assesses a proper subset before the full skill. These are compulsory curricula. A prerequisite can help even when the lesson would be feasible without it.

| Design | Rule applied uniformly | Stress test and decision |
|---|---|---|
| Exact implementation | For every installed dependency with a public task, require the same compiled implementation for that task. Enforce across all callers, including nested calls. | Two clients might each fit only with opposite implementations, for example one constrained by time and one by paper. Both can be valid together with separate copies. A global lock can make the course infeasible. Use only when a single physical implementation is required. |
| Structural agreement | Permit distinct copies when the public and called implementations have the same normalized executable graph, including tables and port wiring up to permutation. Charge both copies. An internal implementation absent from the public alternatives cannot substitute by name. | Swapping the displayed inputs can preserve the skill if the wiring travels with it. Merely agreeing on outputs cannot. A forward scan and a reverse scan can agree on every word while practicing different steps. Keep the independent call checks and the strict load test. |
| Discounted calls | Keep identities independent. Price each outermost checked internal call of length $n$ at $1+0.1(n-1)$ for deployment. Include return, count nested work once and pay argument packing in full. | Moving a 100-tick body into a helper with two transfer ticks and five packing ticks costs 16.1 instead of 100, even if nobody teaches the helper. This rewards wrapping work. Reject as a general model of automaticity. |
| Table learning per task | Keep identities independent. In addition to physical storage, charge twice the descriptor and index bits of each distinct table used directly by each public implementation, once per task. | Moving an unchanged table behind a private helper evades the surcharge. Conversely, two public tasks sharing the very same skill can pay twice. Treat as a sensitivity test only. |

No price change relaxes physical clocks, storage, paper or lesson feasibility. The two pricing experiments change a separable cost for each alternative in memory. Both also receive an independent certificate at ordinary prices. Only execution of a checked whole skill can supply cross-skill credit here. Sharing a table entry such as a letter substitution says nothing about whether the client also learns traversal, stopping and output construction. Granting the whole skill on that evidence would let a single matching probe certify an arbitrarily long unrelated computation.

## What actually cost more

M has 34 assessments including the two power-of-ten families. D and R have 12 each. Bold IDs are G3 winners. The table covers all eight multiplication folds calling Addition and all six subtraction loops each for D and R. Other R alternatives include extracting a field from Division with remainder.

The five tick categories sum to the measured total. Caller includes public selection, outer call and stop, private copies, frame management, loop and result work. Packing follows the [actual emitted instructions](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/synthesis/loops.py), five ticks per addition, six per comparison or subtraction plus two per prompt for the reusable argument container. Transfer counts internal calls and returns. Body excludes those transfers. Compare is a separate called body.

Bits show the alternative with the complete public selector, then its incremental bits against the other 53 fixed G3 selections. Load shows the peak for one full lesson cold, then with all matching G3 full skills held and no local progressive preparation. Penalty is $8[N-50]_+$ for the second peak. Values above 450 diagnose why a single lesson fails. They are never charged as feasible lessons.

| Skill and ID | Total | Caller | Packing | Transfer | Add or Sub | Compare | Bits all / extra | Load cold / prepared | Penalty |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| M a9579e13 | 34352 | 3029 | 1110 | 444 | 29769 | 0 | 10672 / 1376 | 4369 / 293 | 1944 |
| M bd786db5 | 31553 | 3029 | 1110 | 444 | 26970 | 0 | 10352 / 2912 | 3411 / 3411 | 26888 |
| M 0673a1da | 34352 | 3029 | 1110 | 444 | 29769 | 0 | 10672 / 1376 | 4369 / 293 | 1944 |
| M d2e33ac3 | 31553 | 3029 | 1110 | 444 | 26970 | 0 | 10352 / 2912 | 3411 / 3411 | 26888 |
| M **30dacc55** | 5560 | 5560 | 0 | 0 | 0 | 0 | 9328 / 1888 | 769 / 769 | 5752 |
| M 2d7c69a9 | 10566 | 2535 | 400 | 160 | 7471 | 0 | 10672 / 1376 | 2149 / 176 | 1008 |
| M 4f574784 | 10567 | 2535 | 400 | 160 | 7472 | 0 | 10352 / 2912 | 1881 / 1881 | 14648 |
| M 5bd89b39 | 10566 | 2535 | 400 | 160 | 7471 | 0 | 10672 / 1376 | 2149 / 176 | 1008 |
| M c9929c9b | 10567 | 2535 | 400 | 160 | 7472 | 0 | 10352 / 2912 | 1881 / 1881 | 14648 |
| D 10e4c8b6 | 9237 | 2246 | 612 | 196 | 3257 | 2926 | 22608 / 7040 | 3759 / 3759 | 29672 |
| D 54c22a80 | 9493 | 2246 | 612 | 196 | 3513 | 2926 | 22288 / 5184 | 3978 / 2237 | 17496 |
| D 1ced5503 | 9255 | 2246 | 612 | 196 | 3257 | 2944 | 22352 / 5248 | 3829 / 2618 | 20544 |
| D **d68fb954** | 5333 | 5333 | 0 | 0 | 0 | 0 | 19664 / 64 | 1239 / 1239 | 9512 |
| D 4fc3e46e | 8150 | 2896 | 456 | 144 | 2063 | 2591 | 23408 / 7840 | 2111 / 2111 | 16488 |
| D 31684a38 | 8253 | 2896 | 456 | 144 | 2166 | 2591 | 23088 / 5984 | 2039 / 1467 | 11336 |
| D 00133ea5 | 8126 | 2896 | 456 | 144 | 2063 | 2567 | 23152 / 6048 | 1989 / 1232 | 9456 |
| R **03f7f32a** | 5406 | 5406 | 0 | 0 | 0 | 0 | 14928 / 64 | 2063 / 2063 | 16104 |
| R 357d2bbe | 10240 | 1344 | 828 | 268 | 4262 | 3538 | 17680 / 5440 | 3666 / 3666 | 28928 |
| R 0f24a53f | 10709 | 1344 | 828 | 268 | 4731 | 3538 | 17360 / 3584 | 3865 / 1863 | 14504 |
| R 04f07bd1 | 10364 | 1344 | 828 | 268 | 4262 | 3662 | 17424 / 3648 | 3718 / 2310 | 18080 |
| R 2af4ab08 | 7629 | 1600 | 576 | 184 | 2497 | 2772 | 18352 / 6112 | 1177 / 1177 | 9016 |
| R e82f7097 | 7868 | 1600 | 576 | 184 | 2736 | 2772 | 18032 / 4256 | 1202 / 791 | 5928 |
| R 6e96fc54 | 7717 | 1600 | 576 | 184 | 2497 | 2860 | 18096 / 4320 | 1169 / 723 | 5384 |

**What the curriculum pays.** For a matched comparison, hold those same earlier skills and test each proper subset followed by full, or full alone. Use the least local lesson, assessment and internal order price in that restricted set for each caller below. Inline rows give the actual G3 lessons. The comparison excludes changes to other lessons and inherited order pairs. It does not assume a caller can replace the public skill while all its clients retain credit.

| Skill | G3 loads | G3 total penalty | Calling alternative | Its loads | Its total penalty | Extra ticks / change in bits |
|---|---|---:|---|---|---:|---:|
| M | 386, 87.7 | 2,989.6 | 2d7c69a9 | 55, 46 | 40 | +5,006 / −512 |
| D | 424, 168.9 | 3,943.2 | 31684a38 | 443, 239.4 | 4,659.2 | +2,920 / +5,920 |
| R | 447, 306.2 | 5,225.6 | 0f24a53f | 198, 267.3 | 2,922.4 | +5,303 / +3,520 |
| R, streaming alternative | same | same | e82f7097 | 340, 122.3 | 2,898.4 | +2,462 / +4,192 |

Each selected caller uses the G3 public Addition or Subtraction implementation. D and R also call a different Compare implementation from the public one. Only Subtraction helps those callers here. Even waiving packing and both transfers leaves 10,006, 7,653 and 9,613 ticks for the first three callers, all above inline. For M the local saving is 3,322.3 in lesson cost and 1,024 in storage price, still 659.7 short of the deployment increase. Changing M would also disrupt clients of the inline skill.

**The stored tables already share space.** M shares both Addition tables (3,328 descriptor and index bits). D shares both Addition tables, both Subtraction tables and all three Compare tables. R shares the two Subtraction and three Compare tables. None of the three adds any table against the rest of G3. D and R each add only a 64-bit public entry because clients already install the body. M’s clients use `a2bb5845`, which has the same normalized skill as `30dacc55` with different input wiring. That is why M gets credit downstream despite different IDs.

Replacing only M with `2d7c69a9` and rebuilding the order greedily gives a verified 73 stages and **+38,703.3** overall. This curriculum teaches M directly at 176 after Addition. Replacing only D with `31684a38` gives 69 stages and **+38,614.9**. Neither increase is a lower bound. Both show how much preparation can change outside the replaced task.

Replacing only R by `0f24a53f` is **infeasible**. With every remaining public skill granted, a Divisors assessment still has 49,032 uncovered ticks. At the first lesson assessing it, no previous local lesson can cover that entry. Even perfect familiarity costs at least 4,903.2, above 450. Recovering that link requires coordinated changes to clients.

As a further check, grant the full matching implementations of *both* Compare and Subtraction, even when G3 does not select them together. D’s ordinary and streaming callers still peak at 1,096 and 588 respectively. R’s peak at 507 and 276. M’s two caller orientations peak at 293 and 176 with matching Addition. This isolates the cost of work remaining in the caller.

## Why Exact divide split off

[The published run](G3-apex-grade4-vs-math-academy.md) records 344 calls across fitting and held-out prompts. On the compact sample, Exact divide `d39d6ed3` made 12 calls to Multiplicative comparison `5bf2ebe1`. Of 34 Exact divide implementations, 15 call comparison directly, all 15 using that same implementation. **None could call the public choice `34286f53`.** [G1’s search](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/synthesis/__init__.py#L180-L212) publishes a first evaluable implementation and selected alternatives to later callers. The reduction became callable. The public choice extracts a quotient from Division with remainder. [Expression compilation](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/apex/synthesis/__init__.py#L318-L345) admits that implementation for public use without the evaluator needed to offer it to later callers. G1 can vary bindings, but only over the implementations it exposes.

| Public task and choice | Sample ticks | Extra bits | Peak after matching G3 full skills |
|---|---:|---:|---:|
| Comparison, reduction `5bf2ebe1` | 9,840 | 64 | 2,764 |
| Comparison, selected projection `34286f53` | 10,191 | 1,568 | 112 |
| Exact divide, selected call `d39d6ed3` | 10,807 | 1,504 | 3,533 |
| Exact divide, projection `dbc230ee` | 11,992 | 1,568 | 119 |

The two public choices were optimized jointly but allowed to differ. Comparison shares a full lesson with Power Ten Division and Rect Side From Area, with pooled load 156. Exact divide saves 1,185 ticks and 64 bits against its own projection before lessons. Its three lessons cost 185, 401.3 and 414.5 in load alone.

**Two verified improvements under G3’s own prices** separate search quality from synthesis. Holding every other choice fixed and rebuilding lessons with the same greedy procedure reproduces G3 at 4,375,200.4 with no substitution.

* Select `dbc230ee` for Exact divide. Its normalized skill is exactly the comparison projection. The pooled lesson now covers 48 assessments, still at 156. There are 60 stages and 119 strict pairs. The price becomes 4,368,253.2, saving 6,947.2. This is one skill, so a prerequisite between the two labels would be a self-loop.
* Select `5bf2ebe1` for public comparison instead. This matches Exact divide and other existing clients. The verified curriculum uses 147,616 bits, 3,976,954 ticks, 57 stages and 104 pairs. It costs 4,353,194.9, saving 22,005.5.

A missing caller binding is real. The fragmentation itself was avoidable even in the existing catalogue. G3 stopped with a 2.06% gap. Its choices cannot establish that the objective prefers fragmentation.

## Nine isolated skills

No implementation of any other task in the G1 inventory called any of these nine. Counting public alternatives with calls in the opposite direction gives the split below.

| G3 isolate | All / calling | Diagnosis |
|---|---:|---|
| Fraction to decimal, Decimal to fraction, Decimal Compare, Decimal Hundredths, Digit Value, Fraction As Quotient | 1 / 0 each | Problem 3 |
| Round to hundreds | 2 / 0 | Problem 3, two standalone scans |
| M to cm | 11 / 10 | Problem 1, all ten call Multiplication |
| Km to m | 11 / 10 | Problem 1, all ten call Multiplication |

All 20 calling alternatives passed the initial readiness filter. In verified single substitutions, using the faster argument order with the existing multiplication skill saves 288 bits apiece. M to cm goes from 1,005 to 2,207 ticks, load 109 to 95. Km to m goes from 1,239 to 2,571 ticks, load 115 to 105. Each adds two ordered pairs including the earlier progressive lesson. Net costs rise by **502 and 668** respectively. The opposite argument orders cost an extra 6,622 and 6,386. These are real tradeoffs. The other seven have no such choice in this finite catalogue.

## Symbolic control

The learner receives word examples over A–D. Recolor maps ABCD to CADB, Stencil to BBAC and Print to ABCB, each letter independently. Proof sheet returns a two-slot graph containing Recolor and Print. Thus Print can scan directly or apply Stencil after Recolor. No composition is given to [G1](G1-universal-non-template-synthesis.md). Fit all 20 words of lengths one and two per task. Assess the four cyclic starts of ABCD at lengths three through five, 48 assessments in total. G1 yielded 3, 3, 6 and 6 implementations respectively, including forward, reverse-copy and rescan variants.

| Design | Stages / progressive | Covers / components / isolates | Immediate help across tasks | Bits / real ticks | Score / lower bound |
|---|---:|---:|---|---:|---:|
| Baseline | 8 / 4 | 8 / 2 / 0 | Recolor and Print → Proof sheet | 6,224 / 7,496 | 22,554.8 / 22,552.8 |
| Exact implementation | 8 / 4 | 8 / 2 / 0 | Recolor and Print → Proof sheet | 6,224 / 7,496 | 22,554.8 / 22,552.8 |
| Structural agreement | 8 / 4 | 8 / 2 / 0 | Recolor and Print → Proof sheet | 6,224 / 7,496 | 22,554.8 / 22,552.8 |
| Discounted calls | 8 / 4 | 10 / 1 / 0 | Recolor and Stencil → both Print and Proof sheet | 5,936 / 9,708 | 19,309.6 / 19,303.6 |
| Table learning per task | 8 / 4 | 8 / 2 / 0 | Recolor and Print → Proof sheet | 6,224 / 7,496 | 24,474.8 / 24,472.8 |

Every skill has a progressive → full cover. In the two-component runs each helping skill prepares the corresponding level of Proof sheet. Stencil is a separate two-stage component. Baseline and table pricing use reverse-copy Recolor and rescan Print. The two identity rules exchange those choices at equal cost. Both impose the same 18 exclusions here. With the discount, both clients use reverse-copy Recolor and rescan Stencil. Recolor prepares both corresponding levels, full Stencil prepares each progressive level. Print and Proof sheet independently execute the composition. Neither prepares the other. At ordinary prices this connected curriculum costs 23,960.8, up 1,406 despite saving 288 bits. Connectivity alone would prefer the slower solution.

A concrete substitution failure occurs on DABCD. Recolor gives BCADB in all three implementations. Reverse-copy takes 125 ticks and 11 paper cells, rescan 152 and 5, forward 119 and 6. A five-cell allowance admits only rescan. A 120-tick allowance with enough paper admits only forward. Even perfect output agreement on the test domain cannot justify substituting one without checking the caller's resources. For Print on that same word, forward takes 121 ticks. The selected discounted composition takes 350, of which two checked calls occupy 121 and 148. It prices at just 109.7. This is a measured reversal.

## Reproduction and limits

Repository `d2d9e2d4`. From its root, use the temporary files in this workspace. The fast path checks the SHA-256 of the existing G3 candidate checkpoint, restores the contracts from [the benchmark](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/run_apex_grade4_full.py) and recaptures every retained assessment. Add `fresh` to the Grade 4 commands to regenerate the candidates with G1 instead. The control always runs synthesis. The scripts and logs are ephemeral.

```sh
bash /tmp/g4run /tmp/g4word.py
bash /tmp/g4run /tmp/g4batch.py audit > /tmp/g4tickslog
bash /tmp/g4run /tmp/g4batch.py control > /tmp/g4c
bash /tmp/g4run /tmp/g4batch.py > /tmp/g4log
bash /tmp/g4run /tmp/g4table.py
bash /tmp/g4run /tmp/g4verify.py
```

The launcher uses Python 3.10 with OR-Tools 9.8.3296 and NumPy 1.26.2, bytecode off, one BLAS thread and a 3,200 MiB address-space cap in the benchmark. G3 sampling gives 58 family labels over 54 public tasks, 818 initial alternatives, 691 distinct unit-weight assessments, 9,888 retained traces and 5,400 candidate stages. Capture uses one probe trial, compact records and per-batch cache clearing. Each solve uses two workers, `relative_gap=Fraction(1,100)` and `time_limit=45`. Compilation and final checks take additional time. Parallel search can return different incumbents. The 1% target is a stopping condition, not a guarantee. These are finite sampled results. The study does not repeat the full fitting and held-out replay for each curriculum.

Peak observed RSS was 1,874 MiB rounded up for Grade 4 and 94 MiB for the control. Every reported curriculum passed `solver.verify()`. The independent log check reconstructs components, reachability and objective totals. Grade 4 lower bounds in row order were 4,284,996.1, 4,320,835.8, 4,317,245.5, 815,617.5 and 4,402,916.9 for both table rows.
