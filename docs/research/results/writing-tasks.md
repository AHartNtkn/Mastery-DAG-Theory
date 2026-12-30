# Writing tasks on paper

A task is about values and accepts certain answers. It says nothing about how anything is written. Each DAG brings a notation, and DAGs with different notations can be compared because they cover the same tasks. [Tasks](../../../src/lean/TaskContract.lean) · [Comparing DAGs](dag-comparison.md)

## Notations

**A notation represents values by what can be seen on a page, and different values look different.** For each input of a task it gives a page with the question. An answer is written as words, always the same words for the same answer. The question decides only where each word stands and how many places it fills. So 5 is written 005 for 103 − 98 and 5 for 7 − 2, and a quotient can move with the dividend. No page may show two different answers to its question. [In Lean](../../../src/lean/Sheets.lean)

**When a DAG covers the tasks.** From the page of any input, the work always ends with a page that shows an accepted answer, whatever the learner chooses along the way (`Covers`). The rest of the page may hold anything, such as carries and other work.

**Notations are judged on their own (decided).** Whether a notation is acceptable is settled before any DAG uses it, and not by comparing DAGs. Making a notation is a separate project. Once it is accepted, it doesn't change with the DAG. What gets accepted is the page for each question, the words for each answer and where they go. A comparison of DAGs should say which notations it takes as accepted. The notations for all of a DAG's tasks are best accepted together. Otherwise numbers could be prime factors in one task and digits in another, and nobody would have to learn to turn one into the other.

This matters because the condition above is weak. A notation can write the answer beside the question, and then a DAG that teaches nothing covers the task. The comparison can't reject that notation, so whoever accepts notations has to.

**A good notation is a real improvement.** Strokes make "one more" easy to learn, because copying strokes and adding one takes the same two rules for any number. But the work grows with the number. A DAG with one sign for each number and a DAG that copies strokes both cover "one more" up to 3. [Strokes and digits](../../../src/lean/Controls/Tallies.lean)

**The Grade 4 tasks.** One notation asks all 22, with ordinary digits and signs in one line. It is proved that each question and each answer can be read in only one way. That includes expressions with brackets. Column addition, column subtraction, multiplying by one digit and divisibility have notations of their own. [Grade 4 questions](../../../examples/grade4-arithmetic/Grade4Sheets.lean)

## Who performs the computation?

The grader can use the original request privately to check an answer. Giving the learner or a later user something that was worked out from the question or the answer is a separate service. For example, an expression can be a satisfactory submission if the recipient wants the expression. If the learner must decide whether its value fits a budget, the decision must appear in the required response. Any conversion that the learner performs has to be learned. [Earlier reasoning on external access](../responses/T1-T3-task-contracts-and-interfaces.md#meaning-observations-and-access) · [Distinctions required by use](../responses/ink-observable-distinction.md)

How hard it is to work out what a page says doesn't decide whether the way of writing is legitimate. What matters is the capability being claimed and what the recipient must actually be able to do with the result. Deferred computation can be entirely legitimate.

## What the learner must observe

The learner sees only the page. Tasks are done with every skill mastered, and nothing on the side says which task is meant. Two questions of the same task always look different. If questions of two tasks look the same, a DAG can cover both only if some finished page is a right answer to both (`same_page` in [Learner.lean](../../../src/lean/Learner.lean)). A sheet that shows \(1/2\) and \(1/2\) for adding and shows the same for subtracting has no such page, so the sheets of a valid DAG have to show which is asked. The learner's cues can then tell the two apart. [Distinctions required by use](../responses/ink-observable-distinction.md)

Suppose that several questions look the same to the learner, and a hint is added to tell them apart. A given number of different hints is enough exactly when that many answers, or fewer, include a right answer to every one of the questions. Two questions with no right answer in common need different hints. [Advice](../../../src/lean/Advice.lean)

## What a later user can do with the result

The notation and the places for the answer determine which answer a page shows. A later user may need more. A correct answer can leave a page on which the next task cannot start, and one that commits to a single accepted answer has to serve every later prompt. For example, a chosen prime factor of 6 cannot be both even and equal to 3. If a service evaluates an expression left on the page, the evaluation stays outside the learner's work. A claim that the learner can evaluate it requires an observable response from the learner before that service supplies the answer. Covering a task asks only that it be performed correctly. [Adaptive use](../responses/ink-observable-distinction.md#adaptive-use-of-a-returned-board)
