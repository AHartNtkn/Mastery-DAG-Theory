# Can we judge a proposed curriculum before we can invent one?

> **Archived.** This compares DAGs by what a learner can do on tasks. DAGs are compared by the effort of learning them, and tasks only say what a DAG has to cover. The definitions and scripts discussed here have been removed.

**Draft exploration against main at 5edb49f.** Start with a curriculum someone would actually teach. Ask which change we can defend. A person can supply the first draft, point out a missing skill or suggest a different mathematical method. The evidence for accepting an edit can be the same whoever proposed it.

This separates two claims in the [charter](../../charter.md). We can show that one supplied curriculum beats another under stated assumptions. That leaves open whether the theory alone would have suggested either one, and whether a better one exists. Handwritten procedures belong on the candidate side of the comparison. Keep the task specification independent of them.

## One edit, two verdicts

Run `PYTHONPATH=src python -m scripts.compare_i9_edits` from the repository root. The [example](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/compare_i9_edits.py) uses I9 witness G. GU computes adjacent XORs on a row of bits. GV copies the row down and applies GU there. Keep both procedures and all six training sheets fixed. Should students master GU before starting GV?

| Teaching order | GU peak | GV peak | Default cost | Witness G cost |
| --- | ---: | ---: | ---: | ---: |
| Independent | 10.5 | 18.875 | 262 | 1049.5 |
| GU before GV | 10.5 | 10.5625 | 263 | 263 |
| GV before GU | | | Rejected | Rejected |

Lower costs win within a column. The [verifier](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/src/mastery_dag/i9/verify.py) requires each direct prerequisite to reduce the target's hardest exercise load when compared with withdrawing its credit alone. GV does nothing for GU's peak. The forward edge passes, but delays access to GV for anyone who hasn't mastered GU. The same procedures pass all ten held-out sheets in either feasible order. That checks answers. It cannot tell us which order helps a learner.

Under [default prices](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/src/mastery_dag/i9/paper.py), the comfort threshold and hard limit are both 500. Every feasible lesson pays zero excess-load penalty. For fixed procedures, whenever all required lessons already fit without preparation, teaching just those lessons independently is cheapest. Extra edges cost something and lowering a feasible peak saves nothing.

Witness G sets the threshold to 11 and charges 100 per unit above it. The edge removes 7.875 units of excess load at a cost of one. Holding that threshold fixed, the two orders tie at a penalty rate of 8/63. This is a useful question for a curriculum designer. How much relief on the hardest exercise justifies delaying access to a lesson? Choose the assumptions before looking at the winning graph. Keep the raw changes visible.

## Where to spend effort

1. **Check the proposed order as submitted.** Then try [optimize_order](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/src/mastery_dag/i9/synthesize.py) on the same evidence. When it finishes, it tells us how much we could gain by rearranging prerequisites and selecting optional lessons within this library. If the best order still looks poor, further edge search has little to offer.
2. **Change what can be taught separately.** Extract a repeated operation into a procedure. Compare the original, the refactoring alone, and the refactoring with a separate lesson. This isolates savings from shorter code from savings due to preparation. Recompute evidence across the library because a change can affect credit elsewhere.
3. **Change the mathematical method.** A teacher might propose a different use of intermediate work. [I11](construction/I11-general-sparse-and-compositional-synthesis.md) can suggest parts. Its shared-table example shows how better predictions can arise without any new teaching edge. Let a whole replacement compete even when each intermediate edit would lose.

## What could fool us?

- **A diagram alone leaves the work unspecified.** I9 needs executable procedures and exercises. An optional lesson needs demonstrated work. Adding separate practice as a required target changes the problem for both candidates. A missing demonstration leaves us uncertain about an edge's value.
- **A peak can hide widespread savings.** A skill that helps on almost every exercise can fail withdrawal if it misses the hardest one. Inspect the particular exercises and the [skills now available](../../results/prerequisite-orders.md) after the same prior preparation. A single edge can delay many downstream lessons.
- **The benchmark can move.** Total execution time sums over examples. Changing the mix changes the implicit weight of each topic. The [Grade 4 evaluator](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/eval_grade4_i9.py) also limits its joint run to standalone successes. Keep the intended task list visible so dropping a difficult topic cannot count as an improvement.

## Next trial

Use the complete Grade 4 addition training set and existing layout. Compare a column-addition procedure with one exposing a repeated column step for separate practice. Keep addition as the sole required target. Inspect chains of carries and unequal operand lengths. Can the step actually be expressed, demonstrated and credited? If either implementation fails, show the failing sheet or unsupported operation before interpreting any score.

Freeze the proposals before replaying unseen examples. Use fresh cases for an independent generalization claim once existing tests have informed edits. The most informative failure would be two correct methods where a teacher can name an important difference the verifier misses. Capture the exercise, prior preparation and missing distinction. That gives us a concrete reason to revisit the standard before generating more candidates.
