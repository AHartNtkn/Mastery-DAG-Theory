# Comparing supplied mastery DAGs

DAGs are compared on two axes: the total effort of learning all their skills, and the effort of learning the hardest one. Everything else about a DAG, such as how many skills it has or how deep it is, is an aesthetic preference.

The comparison defined in Lean does not match this. It also counts the attention that each problem of the tasks takes, both while the skills are being learned and once everything is mastered. **Neither of these is an axis.** A DAG does not become better or worse than another by winning or losing on them, so no verdict of `Better`, `TradesOff` or `Outpaces` below settles which DAG is better. The verdicts only say how two DAGs differ in what is measured. [Comparison in Lean](../../../src/lean/Programs.lean)

## What a judgment may depend on

A DAG says which skills there are, what each consists of, and which come before which. It needs no tasks. A list of tasks only says what the DAG has to cover, so whether a DAG is complete is relative to that list. No judgment about a skill or an edge is.

A judgment about a skill may depend only on that skill and on everything before it. A judgment about an edge from A to B may depend only on B and on everything before B. Later skills, unrelated skills and tasks make no difference to either. [Requirement in Lean](../../../src/lean/Judging.lean)

So a DAG can be cut down. Keep some of the skills of a DAG, and with each of them everything that comes before it. The result is a DAG, and every judgment about the skills and edges in it is the same as in the whole DAG. This is proved for every judgment that meets the requirement. If something before a skill is cut away, what is left is still a DAG and its skills can still be judged, but the verdicts may differ, because the learner has less to work with.

The requirement comes before any definition of effort or of a helpful edge, and every such definition has to meet it. It holds whatever a skill is taken to consist of. Everything in a judgment that varies with the tasks counts as depending on them, including the problems on which something is practised. Showing that a judgment is local for one fixed list of tasks is not enough.

| Judgment | Meets the requirement? |
| --- | --- |
| How much there is to learn in a skill | Yes. |
| Attention while a skill is being learned | **No.** Later and unrelated skills make no difference, but the tasks do. What is automatic depends on which problems the tasks contain. A times table is still new in division if no task asks for a product by itself. [Proof](../../../src/lean/Controls/JudgingExamples.lean) |
| Whether an edge helps, judged at the skill that a task is about | **No.** Take times tables before division. The edge gets no credit if no task is about division or a later skill, and it can get credit once such a task is added. The two skills are the same in both cases. No such rule is used here. |

Attention while learning is therefore not to be relied on for judging a skill or an edge. The same goes for every comparison below that uses it.

Some judgments are about a whole DAG, and the requirement does not apply to them. The total content is one. Interference from later skills is another. A later skill can get in the way of an earlier one once both are mastered, because their cues fit the same situation. That counts against the DAG that teaches both. It does not make the earlier skill or its edges any worse. When the skill that interferes comes before the other one, it is part of what that skill is judged on.

## What a DAG says

A DAG says what each skill contributes and which skills come before which. Each skill has a program, made of what it and everything before it in the DAG contribute, and nothing else. Learning a skill therefore changes the program that the learner runs. Skills never refer to, call or contain each other, so a skill can be added without changing any other.

For example, long division comes before testing whether one number divides another. A digit-sum test for 3 can be added as another skill, with an edge to testing divisibility. No other skill changes, but the program of testing divisibility now contains the digit-sum test as well, and questions about 3 take less attention. [Divisibility](../../../examples/grade4-arithmetic/Divisibility.lean)

Each task has an anchor, which is the skill that the task is about. A DAG is valid when the program of each task's anchor solves the task, and the task is still solved with every skill in the DAG mastered. Solving it means that every problem gets a right answer, whatever the learner chooses along the way. The skills before the anchor do not have to solve anything. They may be heuristics that sometimes fail or get only part of the way.

## What is measured

- **Content.** How much there is to learn in what a skill contributes. It is added up over all skills, and the skill with the most is counted by itself. Content does not depend on what the learner has already mastered, so it is not the effort of learning a skill.
- **Attention.** How much attention one problem takes with one program. It depends on what is automatic. While a skill is being learned, this fails the requirement above.

What a skill contributes is made of entries, the smallest things that the model lets a learner learn. An entry becomes automatic by being used. While a skill is being learned, an entry of an earlier skill is automatic if it has come up on some problem of the tasks, with the program of some skill that has already been learned. An entry that has never come up has not been practised, so it is still new when it is first needed. The other entries of the same skill are not held back by it. A learner who never meets 12 × 12 still has the rest of the times tables. When a task is done, everything in the DAG is mastered and automatic.

Attention is compared problem by problem, for each task. While the skills are being learned, it is the attention at the most demanding skill on the way to the anchor, each with its own program. After that, it is the attention with everything mastered. Neither measure replaces the other. Memorizing the sum of every two numbers below 100 makes each addition easy and leaves 10,000 things to learn. Counting on by ones is the opposite.

In Lean, `Better` holds between two DAGs when both are valid, the first is no worse in total content, in its largest skill and in attention on every problem, and the reverse does not hold. If each is ahead in something, `TradesOff` holds, and nothing weighs the two against each other. The number of skills and the length of the longest chain show how finely a DAG is cut up, and decide nothing. The two DAGs may write the same problems in different notations. They are compared within one model of what a learner does, because counts from two models would not be in the same units.

A DAG with more to learn can still save attention on large problems. `Outpaces` says that for any lead, all but finitely many problems take at least that much less attention once everything is mastered. However much a unit of learning is worth beside a unit of attention, the saving on any one of those problems then repays the extra learning.

These comparisons are proved and not computed. In general nothing decides whether a program solves a task or whether one of these comparisons holds, because there are infinitely many problems. For one problem on which the work is sure to end, the attention can be calculated.

A prerequisite can make a DAG worse, because it enters the program of every later skill. It can even give wrong answers, if its cues come up where it does not belong.

## Paper and mind

The model of computation is supplied to the DAG layer, which does not say how a program works. The one used here is a page and a mental workspace. [Paper and mind](../../../src/lean/Machine.lean) · [Connection to DAGs](../../../src/lean/Paper.lean)

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks at places on the page, and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up, as in a constraint solver or a propagator network. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

- **Content** of a step is one for what it does and one for each thing that it goes by.
- **Attention** for taking a step is one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each place that its cue looks at. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely.

Options that stay open cost nothing, because the learner loses nothing by taking one of them first. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

## What it says about two examples

Here $n$ is the number of digits of the longer number in an addition, or of the number to be divided, and $c$ is 1 if the addition has a last carry and 0 otherwise. Both examples are proved for numbers of any length.

**Digit sums before column addition.** The question sheet writes zeros in front of the shorter number, so the learner never meets a column with one digit. [Lean](../../../examples/grade4-arithmetic/ColumnAddition.lean)

| | Total content | Largest skill | Attention while learning (not reliable) | Attention once mastered |
| --- | --- | --- | --- | --- |
| Digit sums first | 533 | 300 | $7n+2+3c$ | $3n+1+c$ |
| Digit sums last | 533 | 300 | $9n+1+3c$ | $3n+1+c$ |
| One skill | 533 | 533 | $9n+2+3c$ | $3n+1+c$ |
| Both digits and the carry in one go | 1605 | 1605 | $8n+2+3c$ | $2n+1+c$ |

`Better` holds between learning the digit sums first and either of the next two. Against learning them last, that rests only on the attention while learning. The other way round, what to do with a sum of 13 never comes up before the learner can write a 13. Only writing the first carry has been practised, which saves one. `TradesOff` holds between adding both digits and the carry in one go and learning the sums first. There is three times as much to learn, and the lead once it is mastered grows past any bound.

**A digit-sum test for 3 before testing divisibility.** Long division comes before testing divisibility. The test keeps a running sum of the digits and leaves out threes, so the sum is always 0, 1 or 2. Marks on the page say what they are for, such as "2 left, dividing by 3", and such a mark counts as one thing to look at. [Lean](../../../examples/grade4-arithmetic/Divisibility.lean)

| | Total content | Largest skill | Attention while learning the last skill (not reliable) | Attention once mastered |
| --- | --- | --- | --- | --- |
| Without it | 3396 | 3264 | $3n+4$ | $3n+2$ |
| With it, divisor 3 | 3498 | 3264 | $2n+4$ | $2n+3$ |
| With it, other divisors | 3498 | 3264 | $3n+4$ | $3n+2$ |

`TradesOff` holds between the two, because the test is something more to learn. With one digit and everything mastered, both take 5. The learner is as likely to pick either way for 3, which is why the saving is about half of what the test alone would give. The most demanding skill to learn is long division itself, in both DAGs. A question about 471 takes 30 while it is being learned.

**Tiny skills do well.** Take each of the 178 steps of column addition as a skill of its own, in a chain that follows the order in which they come up. There is still 533 to learn, the largest skill has 3 instead of 300, and 47 + 58 takes at most 10 while learning instead of 19. The attention figures are not reliable, but the largest skill is smaller whatever they are. That is accepted. It shows in the number of skills and the depth, which anyone may limit as a preference. The order matters. Without edges between them, 76 of the steps never come up before the last skill brings everything together, and they are still new there.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **What a skill is learned on (tentative).** The problems of the tasks, and nothing else. The author of a DAG cannot supply separate practice for a skill, such as half-finished pages, because two DAGs with different practice could not be compared problem by problem. This makes attention while learning depend on the tasks, so it fails the requirement above.
- **Skills that only bring others together.** A skill that contributes nothing can still lower a DAG's attention while learning. It gives the learner a place to practise the skills before it together, as a review lesson does.
- **What practice reaches (tentative).** One problem on which an entry comes up is enough for it to become automatic. Counting how often it comes up would model how a learner learns.
- **An anchor for each task (tentative).** An anchor connects a task to a DAG. It belongs to saying whether the DAG is complete, and not to judging a skill or an edge. Attention while learning also uses it, to say which skills are on the way. Skills that would solve a task only together do not count unless some skill comes after all of them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practising parts long before they are seen to belong together may be good teaching. Such skills are allowed here, but what has not come up on any problem is still new to the skill that brings them together.
- **What is mastered when a task is done.** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A valid DAG solves all of its tasks. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **The model of computation (tentative).** It works like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG, a prerequisite and a better DAG are means the same for a model of computation that has no notion of steps. The model supplies the entries, their content, the attention and what comes up.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Averaging over choices (tentative).** The quickest way would assume a learner who always picks well, and the slowest one who never does. The average charges for both the number of ways and how long they take. Equal chances assume nothing about preferences.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice, and other weights would move the numbers in the tables.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. This is a tradeoff with a Pareto frontier, not a question with one best answer. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes.** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. This is allowed, because mnemonics work that way.
- **Chunks.** A chunk is a mark that stands for several others, such as one mark for the shared start of five phone numbers. Learning the shared start once leaves less to learn than learning it five times, and each use costs one more mark. A chunk pays only when its structure is reused. There is no separate kind of thing for it in the model.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** It is fine if tiny skills win on the two axes. The preference against cutting a DAG into them can be purely aesthetic. It is enough that the number of skills and the depth measure it formally.
- **Recall.** There is no separate kind of thing called a fact. Lookup tables, and how a set of recalled things is organized, stay out of the core.

## Who chooses and stops?

Give a learner one mastered step east. An author who specifies how often to repeat it can supply the answer to every displacement problem, even if every step is charged. So choosing, continuing and stopping belong to the skill, and any choice left open must be safe under every permitted resolution for a guarantee to hold. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. Two transfer laws can agree on the work of an unlearned routine and on the automatic execution of a mastered one, yet predict opposite savings from sharing its beginning or its end. [Decomposition and transfer](../responses/ink-compound-mastery.md)
