# Comparing supplied mastery DAGs

One DAG is better than another when there is no more to learn, no problem takes more attention, and it is better at something. Two different things are measured. What a skill consists of is fixed by the skill. The attention that a problem takes depends on what the learner already does automatically. [DAG comparison](../../../src/lean/Programs.lean)

## What a DAG says

A DAG says what each skill contributes and which skills come before which. Each skill has a program, made of what it and everything before it in the DAG contribute, and nothing else. Learning a skill therefore changes the program that the learner runs. Skills never refer to, call or contain each other, so a skill can be added without changing any other.

For example, long division comes before testing whether one number divides another. A digit-sum test for 3 can be added as another skill, with an edge to testing divisibility. No other skill changes, but the program of testing divisibility now contains the digit-sum test as well, and questions about 3 take less attention. [Divisibility](../../../examples/grade4-arithmetic/Divisibility.lean)

Each task has an anchor, which is the skill that the task is about. A DAG is valid when the program of each task's anchor solves the task, and the task is still solved with every skill in the DAG mastered. Solving it means that every problem gets a right answer, whatever the learner chooses along the way. The skills before the anchor do not have to solve anything. They may be heuristics that sometimes fail or get only part of the way.

## What is measured

- **Content.** How much there is to learn in what a skill contributes. The two axes are the total over all skills and the skill with the most.
- **Attention.** How much attention one problem takes with one program. It depends on what is automatic.

What a skill contributes is made of entries, the smallest things that the model lets a learner learn. An entry becomes automatic by being used. While a skill is being learned, an entry of an earlier skill is automatic if it has come up on some problem of the tasks, with the program of some skill that has already been learned. An entry that has never come up has not been practised, so it is still new when it is first needed. The other entries of the same skill are not held back by it. A learner who never meets 12 × 12 still has the rest of the times tables. When a task is done, everything in the DAG is mastered and automatic.

Attention is compared problem by problem, for each task. While the skills are being learned, it is the attention at the most demanding skill on the way to the anchor, each with its own program. After that, it is the attention with everything mastered. Neither measure replaces the other. Memorizing the sum of every two numbers below 100 makes each addition easy and leaves 10,000 things to learn. Counting on by ones is the opposite.

One DAG is better than another when both are valid, it is no worse in total content, in its largest skill and in attention on every problem, and the reverse does not hold. If each is better at something, that is a tradeoff, and nothing weighs the two against each other. The number of skills and the length of the longest chain show how finely a DAG is cut up, and decide nothing. The two DAGs may write the same problems in different notations. They are compared within one model of what a learner does, because counts from two models would not be in the same units.

A DAG with more to learn can still pay off on large problems. `Outpaces` says that for any lead, all but finitely many problems take at least that much less attention once everything is mastered. However much a unit of learning is worth beside a unit of attention, the saving on any one of those problems then repays the extra learning.

These comparisons are proved and not computed. In general nothing decides whether a program solves a task or whether one DAG is better, because there are infinitely many problems. For one problem on which the work is sure to end, the attention can be calculated.

## When an edge helps

An edge from A to B says that A is mastered before B is learned. Its author justifies it by comparing the DAG with the same DAG without that edge, where A is no longer before B and everything else stays as it was. If another skill lies between A and B, there is no edge from A to B to justify.

The comparison is made for each task, while its anchor is being learned. The edge helps with a problem if the anchor solves the task with the edge and, without it, the problem has no reliable right answer or takes more attention. The edge is justified when it helps with some problem and leaves no task unsolved. [Edges](../../../src/lean/Programs.lean)

- Without digit sums, the rest of column addition never gets an answer. So the edge from digit sums helps.
- Without the digit-sum test, learning to test divisibility takes $3n+4$ on questions about 3, and with it $2n+4$. So that edge helps with every question about 3. It does nothing for questions about 7, and it does not have to.
- An edge from the digit-sum test to long division does not help. Learning to test divisibility is the same with and without it.
- An edge from a copy of a skill does not help if nothing comes before the copy except that skill and what comes before it. Neither does an edge into a skill that no task's anchor is or comes after. Both hold for any model.

This is a weak requirement, and it has limits:

- **It only beats having no edge.** The author should say with which problems the edge helps, because it may cost attention on others. A skill made of one remembered answer and a habit of scribbling can save effort on a single question and cost it on most of the rest, and the edge from it still passes.
- **It does not say that the DAG is good.** Learning digit sums last also passes, because without that edge nothing adds. Which order is better is a comparison of two DAGs, and digit sums first wins it.
- **It relies on honest anchors.** The author says which skill each task is about. If addition is assigned to a skill that draws a doodle, the edge from column addition to the doodle passes. That is a false statement about the DAG, and it looks the same to the model as a last lesson that only brings earlier skills together.
- **It credits practice.** An edge can pass because it gives the learner a place to practise something that a later skill uses.
- **A shortcut into a skill that is no task's anchor gets no credit**, unless it changes what has been practised for a later anchor. If the skill matters by itself, it should have its own task.

A prerequisite can also make a DAG worse, because it enters the program of every later skill. It can even give wrong answers, if its cues come up where it does not belong.

## Paper and mind

The model of computation is supplied to the DAG layer, which does not say how a program works. The one used here is a page and a mental workspace. [Paper and mind](../../../src/lean/Machine.lean) · [Connection to DAGs](../../../src/lean/Paper.lean)

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks at places on the page, and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up, as in a constraint solver or a propagator network. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

- **Content** of a step is one for what it does and one for each thing that it goes by.
- **Attention** for taking a step is one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each place that its cue looks at. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely.

Options that stay open cost nothing, because the learner loses nothing by taking one of them first. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

## What it says about two examples

Here $n$ is the number of digits of the longer number in an addition, or of the number to be divided, and $c$ is 1 if the addition has a last carry and 0 otherwise. Both examples are proved for numbers of any length.

**Digit sums before column addition.** The question sheet writes zeros in front of the shorter number, so the learner never meets a column with one digit. [Lean](../../../examples/grade4-arithmetic/ColumnAddition.lean)

| | Total content | Largest skill | Attention while learning | Attention once mastered |
| --- | --- | --- | --- | --- |
| Digit sums first | 533 | 300 | $7n+2+3c$ | $3n+1+c$ |
| Digit sums last | 533 | 300 | $9n+1+3c$ | $3n+1+c$ |
| One skill | 533 | 533 | $9n+2+3c$ | $3n+1+c$ |
| Both digits and the carry in one go | 1605 | 1605 | $8n+2+3c$ | $2n+1+c$ |

Learning the digit sums first is better than either of the next two. The edges of the first two DAGs in the table are both justified, since each beats having no edge. The other way round, what to do with a sum of 13 never comes up before the learner can write a 13. Only writing the first carry has been practised, which saves one. Adding both digits and the carry in one go is a tradeoff with learning the sums first. There is three times as much to learn, and the lead once it is mastered grows past any bound.

The rest can be split again, into writing the carries and then writing the answer digits. The program for carries solves no task, and the edges on both sides of it are justified. Without digit sums before them, only writing the first carry comes up when the carries are taught, so the rest are still new when the answer digits are learned.

**A digit-sum test for 3 before testing divisibility.** Long division comes before testing divisibility. The test keeps a running sum of the digits and leaves out threes, so the sum is always 0, 1 or 2. Marks on the page say what they are for, such as "2 left, dividing by 3", and such a mark counts as one thing to look at. [Lean](../../../examples/grade4-arithmetic/Divisibility.lean)

| | Total content | Largest skill | Attention while learning the last skill | Attention once mastered |
| --- | --- | --- | --- | --- |
| Without it | 3396 | 3264 | $3n+4$ | $3n+2$ |
| With it, divisor 3 | 3498 | 3264 | $2n+4$ | $2n+3$ |
| With it, other divisors | 3498 | 3264 | $3n+4$ | $3n+2$ |

Every edge is justified. As whole DAGs the two are a tradeoff, because the test is something more to learn. With one digit and everything mastered, both take 5. The learner is as likely to pick either way for 3, which is why the saving is about half of what the test alone would give. The most demanding skill to learn is long division itself, in both DAGs. A question about 471 takes 30 while it is being learned.

**Tiny skills win.** Take each of the 178 steps of column addition as a skill of its own, in a chain that follows the order in which they come up. There is still 533 to learn, the largest skill has 3 instead of 300, and 47 + 58 takes at most 10 while learning instead of 19. That is accepted. It shows in the number of skills and the depth, which anyone may limit as a preference. The order matters. Without edges between them, 76 of the steps never come up before the last skill brings everything together, and they are still new there.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **What a skill is learned on (tentative).** The problems of the tasks, and nothing else. The author of a DAG cannot supply separate practice for a skill, such as half-finished pages, because two DAGs with different practice could not be compared problem by problem. A drill that is worth doing for itself can be listed as a task, and then every DAG for those tasks has to solve it. This can change the order. If filling in half-finished additions is a task, learning that before the digit sums can pay.
- **Skills that only bring others together.** A skill that contributes nothing can still lower a DAG's attention while learning. It gives the learner a place to practise the skills before it together, as a review lesson does.
- **What practice reaches (tentative).** One problem on which an entry comes up is enough for it to become automatic. Counting how often it comes up would model how a learner learns.
- **An anchor for each task (tentative).** Skills that would solve a task only together do not count unless some skill comes after all of them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practising parts long before they are seen to belong together may be good teaching. Such skills are allowed here, but what has not come up on any problem is still new to the skill that brings them together.
- **What is mastered when a task is done.** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A valid DAG solves all of its tasks. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **How an edge is justified (tentative).** By comparing the DAG with and without it, at the skill that each task is about. The effort of learning a skill is measured through the tasks, and not by itself. This is the weakest point of the definition, because at a task's anchor it also counts what earlier skills do.
- **Total attention is not an axis (tentative).** Adding up the attention over skills would need a number of practice problems for each, which would model how a learner learns. The totals come from the content, which does not depend on practice.
- **The model of computation (tentative).** It works like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG, a prerequisite and a better DAG are means the same for a model of computation that has no notion of steps. The model supplies the entries, their content, the attention and what comes up.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Averaging over choices (tentative).** The quickest way would assume a learner who always picks well, and the slowest one who never does. The average charges for both the number of ways and how long they take. Equal chances assume nothing about preferences.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice, and other weights would move the numbers in the tables.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. This is a tradeoff with a Pareto frontier, not a question with one best answer. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes.** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. This is allowed, because mnemonics work that way.
- **Chunks.** A chunk is a mark that stands for several others, such as one mark for the shared start of five phone numbers. Learning the shared start once leaves less to learn than learning it five times, and each use costs one more mark. A chunk pays only when its structure is reused. There is no separate kind of thing for it in the model.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** It is fine if tiny skills win on the main axes. The preference against cutting a DAG into them can be purely aesthetic. It is enough that the number of skills and the depth measure it formally.
- **Recall.** There is no separate kind of thing called a fact. Lookup tables, and how a set of recalled things is organized, stay out of the core.

## Who chooses and stops?

Give a learner one mastered step east. An author who specifies how often to repeat it can supply the answer to every displacement problem, even if every step is charged. So choosing, continuing and stopping belong to the skill, and any choice left open must be safe under every permitted resolution for a guarantee to hold. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. Two transfer laws can agree on the work of an unlearned routine and on the automatic execution of a mastered one, yet predict opposite savings from sharing its beginning or its end. [Decomposition and transfer](../responses/ink-compound-mastery.md)
