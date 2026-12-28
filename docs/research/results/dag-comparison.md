# Comparing supplied mastery DAGs

One DAG is better than another when there is no more to learn, no problem takes more attention, and it is better at something. Two different things are measured. What a skill consists of is fixed by the skill. The attention that a problem takes depends on what the learner already does automatically. [DAG comparison](../../../src/lean/Programs.lean)

## What a DAG says

A DAG says what each skill contributes and which skills come before which. Each skill has a program, made of what it and everything before it in the DAG contribute, and nothing else. Learning a skill therefore changes the program that the learner runs. Skills never refer to, call or contain each other, so a skill can be added without changing any other.

For example, long division comes before testing whether one number divides another. A digit-sum test for 3 can be added as a third skill, with an edge to testing divisibility. Neither of the other two skills changes, but the program of testing divisibility now contains the digit-sum test as well, and questions about 3 take less attention. [Divisibility](../../../examples/grade4-arithmetic/Divisibility.lean)

Each task has an anchor, which is the skill that the task is about. A DAG is valid when the program of each task's anchor solves the task, and the task is still solved with every skill in the DAG mastered. Solving it means that every problem gets a right answer, whatever the learner chooses along the way. The skills before the anchor do not have to solve anything. They may be heuristics that sometimes fail or get only part of the way.

## What is measured

- **Content.** How much there is to learn in what a skill contributes. The two axes are the total over all skills and the skill with the most.
- **Attention.** How much attention one problem takes with one program. It depends on what is automatic. While a skill is being learned, everything before it is automatic and the skill itself is not. When a task is done, everything in the DAG is mastered.

Attention is compared problem by problem, for each task. While the skills are being learned, it is the attention at the most demanding skill on the way to the anchor, each with its own program. After that, it is the attention with everything mastered. Neither measure replaces the other. Memorizing the sum of every two numbers below 100 makes each addition easy and leaves 10,000 things to learn. Counting on by ones is the opposite.

One DAG is better than another when both are valid, it is no worse in total content, in its largest skill and in attention on every problem, and the reverse does not hold. If each is better at something, that is a tradeoff, and nothing weighs the two against each other. The number of skills and the length of the longest chain show how finely a DAG is cut up, and decide nothing. The two DAGs may use different notations and even different models of computation.

A DAG with more to learn can still pay off on large problems. `Outpaces` says that for any lead, all but finitely many problems take at least that much less attention once everything is mastered. However much a unit of learning is worth beside a unit of attention, the saving on any one of those problems then repays the extra learning.

These comparisons are proved and not computed. In general nothing decides whether a program solves a task or whether one DAG is better, because there are infinitely many problems. For one problem on which the work is sure to end, the attention can be calculated.

## When an edge helps

The author of a DAG justifies an edge from A to B by proving that both skills earn their place in the program of B. A skill earns its place for a task when every way of solving the task without it is beaten by some way of solving it. To beat a way is to take no more attention on any problem and less on at least one. If no way without the skill solves the task, the skill is needed. The ways compared are the program of B with some of its skills ignored, while B is being learned. The prerequisite does not have to help on every problem, and an edge that follows from others needs no reason of its own.

Three kinds of pointless edge fail this for any model of computation. They are edges from a skill that never makes a difference, edges from a copy of another skill in the program, and edges from a copy of B itself. [Edges](../../../src/lean/Programs.lean)

An extra prerequisite can also make a DAG worse, because it enters the program of every later skill. It can even give wrong answers, if its cues come up where it does not belong.

## Paper and mind

The model of computation is supplied to the DAG layer, which does not say how a program works. The one used here is a page and a mental workspace. [Paper and mind](../../../src/lean/Machine.lean) · [Connection to DAGs](../../../src/lean/Paper.lean)

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks at places on the page, and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up, as in a constraint solver or a propagator network. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

- **Content** of a step is one for what it does and one for each thing that it goes by.
- **Attention** for taking a step is one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each place that its cue looks at. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely.

Options that stay open cost nothing, because the learner loses nothing by taking one of them first. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

## What it says about two examples

Here $n$ is the number of digits of the longer number in an addition, or of the number to be divided, and $c$ is 1 if the addition has a last carry and 0 otherwise. Both examples are proved for numbers of any length.

**Digit sums before column addition.** [Lean](../../../examples/grade4-arithmetic/ColumnAddition.lean)

| | Total content | Largest skill | Attention while learning | Attention once mastered |
| --- | --- | --- | --- | --- |
| One skill | 533 | 533 | $9n+2+3c$ | $3n+1+c$ |
| Digit sums first | 533 | 300 | $7n+2+3c$ | $3n+1+c$ |
| Both digits and the carry in one go | 1605 | 1605 | | $2n+1+c$ |

Learning the digit sums first is better, and its edge is justified. Adding both digits and the carry in one go is a tradeoff with it. There is three times as much to learn, and the lead once it is mastered grows past any bound.

**A digit-sum test for 3 before testing divisibility.** [Lean](../../../examples/grade4-arithmetic/Divisibility.lean)

| | Total content | Attention while learning to test | Attention once mastered |
| --- | --- | --- | --- |
| Without it | 3396 | $3n+4$ | $3n+2$ |
| With it, divisor 3 | 3498 | $2n+4$ | $2n+3$ |
| With it, other divisors | 3498 | $3n+4$ | $3n+2$ |

The edge from the digit-sum test is justified. As whole DAGs the two are a tradeoff, because the test is something more to learn. With one digit and everything mastered, both take 5. The learner is as likely to pick either way for 3, which is why the saving is about half of what the test alone would give.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **An anchor for each task (tentative).** Skills that would solve a task only together do not count unless some skill comes after all of them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practising parts long before they are seen to belong together may be good teaching. The anchor gives the DAG something to be organized around, and does not claim that such skills are bad.
- **Skills that do not come up (tentative).** Nothing requires that a skill's cue ever comes up in the problems of a task. Such a skill shows only in the content.
- **What is mastered when a task is done.** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A valid DAG solves all of its tasks. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **How an edge's benefit is proved (tentative).** By a dominance within the program of the later skill, for one task. This keeps the benefit a relationship between two skills, and it is weak on purpose. It asks for one problem on which the earlier skill helps and none on which that way is worse.
- **Total attention is not an axis (tentative).** Adding up the attention over skills would need a number of practice problems for each, which would model how a learner learns. The totals come from the content, which does not depend on practice.
- **The model of computation (tentative).** It works like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG, a prerequisite and a better DAG are means the same for a model of computation that has no notion of steps. Content and attention are supplied by the model.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Averaging over choices (tentative).** The quickest way would assume a learner who always picks well, and the slowest one who never does. The average charges for both the number of ways and how long they take. Equal chances assume nothing about preferences.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice, and other weights would move the numbers in the tables.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. This is a tradeoff with a Pareto frontier, not a question with one best answer. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes.** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. This is allowed, because mnemonics work that way.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** Cutting a DAG into tiny skills is a deliberate tradeoff, and it is fine if tiny skills win on the main axes. The preference against them can be purely aesthetic. It is enough that the number of skills and the depth measure the tradeoff formally.
- **Recall.** There is no separate kind of thing called a fact. Lookup tables, and how a set of recalled things is organized, stay out of the core.

## Who chooses and stops?

Give a learner one mastered step east. An author who specifies how often to repeat it can supply the answer to every displacement problem, even if every step is charged. So choosing, continuing and stopping belong to the skill, and any choice left open must be safe under every permitted resolution for a guarantee to hold. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. Two transfer laws can agree on the work of an unlearned routine and on the automatic execution of a mastered one, yet predict opposite savings from sharing its beginning or its end. [Decomposition and transfer](../responses/ink-compound-mastery.md)
