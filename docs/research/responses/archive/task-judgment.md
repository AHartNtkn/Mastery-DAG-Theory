# Which curriculum improvements can a judge defend?

> **Archived.** This compares DAGs by what a learner can do on tasks. DAGs are compared by the effort of learning them, and tasks only say what a DAG has to cover. The definitions and scripts discussed here have been removed.

**Draft.** The [first comparison](dag-improvement.md) found a price setting that favors an empty prerequisite graph. A different price could reverse that result while leaving a deeper problem intact. Who controls what counts as work?

## Keep the task independent

In [Task.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Task.lean), a task is a relation between inputs and acceptable outputs. The task author fixes the domain, including preconditions. An output can include a construction, proof or explanation when that is part of the objective. A proposed method comes with a proof that it produces an acceptable output on every input in scope. The same definition handles addition on arbitrary natural numbers and a small vocabulary exercise with several accepted translations.

An intermediate skill can solve its own task. To reuse its contract, show that **every** intermediate answer it permits supports the promised composition. If a later step assumes just one of two valid translations, the general claim needs a stronger contract or a more capable later step. None of this requires deciding how to teach the skills.

The draft covers total functions with a fixed input display and output interpretation. Interaction, partial heuristics and choosing among methods remain open. A proof about an ideal function gives no assurance about separate Python code without a connection between them. Hand-authored methods are welcome. Subject-specific exceptions in the judge defeat the experiment.

## Try to win dishonestly

**Hide work in the presentation.** For any correct method, display the original question alongside its answer. The display is lossless and reading the second field is provably correct. The draft proves this attack for arbitrary tasks with a supplied solution. A decoder can also do the work if a solver just echoes the question. This draft's remedy was to freeze the external question and response interface across candidates. That is too strict, because DAGs for the same task may use different notations. Allow alternative internal representations, accounting for conversion in both directions. If an aid is given for free, report that as a different condition.

**Draw a line through a lesson.** Charge one unit per lesson plus squared load. Four units cost 17 together and 10 split evenly. The author can pocket seven units by adding a heading. Conversely, a linear sum plus a positive fee rewards hiding two lessons under one heading. [Decomposition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Decomposition.lean) proves both failures.

**Manufacture reuse.** Insert an encoding step into every solution, then teach its inverse as a prerequisite. Withdrawal may now break every exercise. Compare with the simpler method that omits both operations. Even an honest proof of dependence within one procedure gives no evidence that the detour is worth learning.

**Choose the population.** A prerequisite can help beginners and delay experienced learners. Compare the same starting preparations and targets. Include work the author relabels as assumed background. If either of two routes suffices, requiring both misstates readiness. The [existing modeling boundaries](../../results/modeling-boundaries.md) explain this issue.

## What would make a split worthwhile?

Suppose teaching a reusable operation takes six units of practice and two of setup, then saves three units at each of three later lessons. It wins by one. With two later lessons it loses by two. If a student takes only one of three routes, counting all three savings would be a mistake. These numbers are illustrative. No property of the task relation supplies them.

The Lean exercise compares complete feasible curricula under a common additive measure. With a fixed positive overhead per separately taught lesson, a split adding k lessons wins exactly when aggregate work saved, **after including the new practice**, exceeds k overheads. The original budget bounds the new lesson count. A tiny overhead still permits a huge graph. A linear sum also misses the value of making an unmanageable step manageable unless feasibility or the work estimate captures that change.

## What can an honest judge promise?

[Gaming.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Gaming.lean) asks for a one-way guarantee. Every strict win must improve an independently specified objective. Suppose a judge sees only lesson count and wants to minimize compulsory drills. With arbitrarily many repetitions hidden inside each count, **every safe natural-number score must tie all courses**. For any proposed winner we can keep its count and hide enough drills to lose. The general result applies to any observation compatible with arbitrarily high hidden burden. It says nothing about whether drills measure learning well.

A useful alternative is to certify particular comparisons. If independently justified bounds put the new burden between 7 and 9 and the old between 11 and 14, improvement follows. Overlap leaves this test inconclusive. Obtaining credible bounds is the research problem. A candidate's own estimate supplies no guarantee.

## An experiment that could change the design

Hold exercises, practice opportunities and available operations fixed. Change only lesson headings and grouping. A defensible judgment should tie those variants. For the fee model this requires counting actual teaching events independently of headings, so cosmetic regrouping leaves the count unchanged. How to identify those events remains open. Then give the learner a genuine opportunity to master the extracted operation, charge for practice, and test its effect on later exercises from the same starting preparation. Include a route where the operation never recurs. Run the comparison on both a column operation and a language exercise such as producing a reusable greeting in different dialogues. If the judge needs a special case for carries or Spanish to tell the difference, revisit what it observes.

The three drafts are independent. They establish no link yet between a correct executable method and a measured learning burden. Recheck from the repository root with Lean 4.14.0 and its standard library.

```sh
lean src/lean/Task.lean &&
lean src/lean/Decomposition.lean &&
lean src/lean/Gaming.lean
```
