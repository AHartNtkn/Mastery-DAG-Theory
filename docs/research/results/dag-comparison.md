# Skills, edges and better DAGs

An author works out skills and edges, and improves a DAG step by step. This page collects what is known about the definitions that guide this work: what a skill's effort and an edge's benefit may depend on, what a DAG says, when it covers its tasks, and how a learner's work is modeled.

DAGs are compared by the total effort of learning them and by the maximum cognitive load, which is the most that the learner has to think about at any one moment. Two DAGs can be compared when they cover the same tasks. They are often one DAG before and after a change.

## What a judgment may depend on

The [charter](../charter.md) says what judgments about skills and edges depend on. In Lean this is a requirement that a judgment has to meet. [Requirement in Lean](../../../src/lean/Judging.lean)

So a DAG can be cut down. Keep some of the skills of a DAG, and with each of them everything that comes before it. The result is a DAG, and every judgment about the skills and edges in it is the same as in the whole DAG. This is proved for every judgment that meets the requirement. If something before a skill is cut away, what is left is still a DAG and its skills can still be judged, but the answers may differ, because the learner has less to work with.

The requirement comes before any definition of effort or of a helpful edge, and every such definition has to meet it. It holds whatever a skill is taken to consist of. A definition that uses problems picked from the tasks fails it, even if the list of tasks is fixed.

Some judgments are about a whole DAG, and the requirement does not apply to them. One example is interference. A later skill can get in the way of an earlier one once both are mastered, because their cues fit the same situation. That does not make the earlier skill or its edges any worse. When the skill that interferes comes before the other one, it is part of what that skill is judged on.

## Learning effort and helpful edges

How to measure the effort of learning a skill, and how to prove that an edge helps, are [open questions](../questions.md#preparation-and-comparison). The points below guide the answer. They are meant in their ordinary sense, and none of them is a definition. A [tentative definition](#a-tentative-definition-of-effort) follows them.

- **Authors prove, they don't declare.** An author who says what a skill is good for, or that an edge helps, has to prove it. For an edge from A to B, the author proves that learning A first can reduce the effort of learning B. This is a weak requirement, because A does not have to help on every problem.
- **A skill's problems come from the skill itself.** A simple way to get them is to take the problems that the skill solves together with everything before it. A skill that handles only easy problems is then an easy skill that does less. Nothing is wrong with that, and there is nothing to guard against.
- **The comparison should be simple, like a dominance measure.** It should not rest on a few chosen test problems, and help that shows up only on harder problems counts. It has to allow for what a new heuristic costs, because the learner now sometimes has to ask whether to use it. That cost is constant, and there are standard ways to weigh it.
- **Slow methods take more effort**, because they take more steps. It can still be better to learn a slow, easy method first and a faster, more complex one later.
- **Getting stuck is not easy learning.** In principle, getting stuck before a right answer counts as infinite effort.
- **Unrelated prerequisites must not win by letting new, unrelated problems be solved.** Ideally a prerequisite solves no more than the skill that it leads to. When it does, that points to an undiscovered smaller skill that both share.
- **What is said about prerequisites has to be true of real learning.** If it is plainly false of real students, it is the wrong description.

A tentative argument is that counting how much a skill contains cannot measure the effort of learning it by itself. The count is the same whatever comes before the skill, so a DAG with no edges would tie with the same skills in a good order.

**What stays the same when an edge is judged?** An edge from A to B helps when learning A first can reduce the effort of learning B. This can be read in more than one way, and which one is right is open.

- **The same skill B, learned with and without A.** B contains the same steps either way. What can differ is how hard they are to learn, and what the learner can do with them.
- **The same ability, reached with and without A.** Without A, the learner needs another skill that also does A's part, so two different skills are compared. An example is column addition that uses digit sums learned before, against column addition that has its own digit sums built in.
- **B learned after A, against both learned together.** The same two skills are learned either way.

A gain found under one reading may not be a gain under another.

### A tentative definition of effort

This is a draft, and it can change. It is written in Lean in [Effort.lean](../../../src/lean/Effort.lean), for one skill and one edge, and in [Comparing.lean](../../../src/lean/Comparing.lean), for whole DAGs.

- **What is known before a skill.** This is worked out from the DAG: the rules of all the skills before it, and nothing else. Nobody can state it, so a skill can't lean on something that was never taught. Before the first skill the learner knows no rules. They can see marks, act on a rule and keep marks in mind. If learners are to know anything else at the start, it is a skill in the DAG, and learning it counts.
- **Questions of a skill.** The author gives each skill its own questions, with weights. The choice is free and visible. A skill is mastered on its questions when the learner always gets them right, whatever they choose, and every rule of the skill can come up in some question. A DAG has no questions of its own. [Tasks](#when-a-dag-covers-its-tasks) only say what it has to cover.
- **Learning cost.** For each new rule, this is the work that its newness adds to a question that uses it. The learner looks at each part of the cue in turn, with what they have looked at so far, the marks held in mind and the options ruled out in their head. Until its last use in the question, the rule itself is kept in mind through every moment of the other steps. If there are several ways to do a question that use the rule, the cost is an average over the ways that fit the learner's habit. It is averaged over the skill's questions that use the rule, and a skill adds up its new rules. How often something is practised is not modeled.
- **Habits.** A learner who knows several methods can like some better. A habit is an order of preference among rules, and it is the same in every question. When it doesn't decide between two moves, both are equally likely. A habit isn't part of a skill or a DAG, and nobody declares it. A DAG is judged by the best habits, because a skill that *can* reduce effort is a real benefit even if some learners don't use it. Whatever the habit, every new rule has to be practised, and every choice still has to end with a right answer.
- **Work of using a skill.** This is the work of a question once everything is mastered. It is separate, because the cost of learning isn't the cost of using.
- **Load.** At a moment, this is the act, the marks held in mind, the options ruled out, the parts of a new cue looked at so far, and the other new rules that are still to be used in the question.
- **Comparing DAGs.** The two numbers are the sum of the learning costs and the highest load in any skill. They count only if the DAG covers its tasks and each skill can be mastered with what is known before it. One DAG is better than another (`Better`) if, however the other one is learned, there is a way to learn this one that is no worse on either number and better on one.
- **Helpful edge from A to B.** This is judged on B's questions, with B's other prerequisites mastered. B can be mastered with A, and either B can't be mastered without it (`Needs`), or B costs less to learn with it (`Cheaper`), or B takes less work to use with it (`Quicker`). How large the benefit is matters too: an edge that is needed for one question in ten thousand still counts.
- **A rule and its exception.** When two rules would write different marks in the same place, one of them wins if the other fits wherever it fits, and not the other way round. So *aller* wins over "ends in -er". If neither is more particular, the learner may use either. This never leaves the learner without something to do. If every question is always answered without this, it still is with it. The first is `choices_nil`, and the second is `ends_of_over`.
- **Putting parts together.** Besides getting a right answer, a task needs a skill that was mastered on whole tasks which use every rule that the task needs (`Anchors`). Filling in single steps on nearly finished pages is not enough.
- **A skill that teaches nothing new costs nothing to learn.** Every rule in it is already mastered, so it only practises them together. A capstone or a skill that only organizes others is like this. A cost here would push authors to leave such skills out.

What is proved:

- With the same questions, one skill costs at least as much as its two parts, each with the other mastered (`split`). That compares costs, and no learner can learn both parts this way, because one has to come first. When no question uses both parts, the costs are equal (`split_same`).
- Learning one part before the other can cost more than learning both at once: [12 and then 6, against 14](../../../src/lean/Controls/Splitting.lean). The first part has to leave out a short question that needs the second.
- Learning a quick way after a slow one leaves [the cost of what comes next](../../../src/lean/Controls/Habits.lean) where it is after the quick way alone. In the example it is 4, against 14 with the slow way only. Learning the quick way three times more with other marks gains nothing. With twenty ways to choose from, the next rule still costs 4, but using it takes more work, and the load rises to 21 at the moment of choosing.
- [Two sums learned one at a time, and then practised together](../../../src/lean/Controls/ComparingExamples.lean), are better than both learned at once, in the sense of `Better`. This is a very small example.
- [The digit-sum test for 3 helps with testing a divisor](../../../examples/grade4-arithmetic/DivisibilityEffort.lean). It makes testing quicker to use, and not cheaper to learn: 5 instead of 8 for the divisor 3. The false rule "a number that ends in 1 can be divided" doesn't help.
- [Digit sums and then column addition cost less than adding in one go](../../../examples/grade4-arithmetic/AdditionEffort.lean): at most 2450 on the questions given there, against at least 3607 on any questions.
- [*Je vais* can be learned after the rule for regular verbs](../../../examples/beginner-french/Skills.lean) or before it, and *je tue* stays right.

What is calculated by a program that follows these definitions, and not proved. The habit is the best one that a search found, so a better one may exist:

| Comparison | Learning cost | Maximum load |
| --- | --- | --- |
| Column addition, two-digit numbers: digit sums and then columns | 1535 | 7 |
| The same rules as one skill | 1998 | 10 |
| Adding both digits and the carry in one go | 6930 | 8 |
| [Multiplying by one digit](../../../examples/grade4-arithmetic/Multiplying.lean), two-digit numbers: `gradual` | 4420 | 11 |
| `whole` | 9554 | 12 |
| `short` | 10585 | 10 |

Other habits lower the load by 1 in the second row and the last three, and cost more.

Long division can't be mastered on all divisions of numbers below 100 without borrowing, because the learner can get stuck on 16% of them. With borrowing it costs 106. Borrowing costs 1260 with or without long division. So the edge helps in one direction only.

Known limits:

- **The total favors finer cuts.** The lowest cost comes from learning each rule alone, on a page where everything else is filled in: 887 for column addition, against 1535 for digit sums and then columns. So the total says little about how finely to cut. The number of skills shows that.
- **The author can make an edge look necessary** by giving B an odd question that needs A. The question and its weight are visible, and so is how small the benefit is.
- **Being quicker to use doesn't count in the comparison of DAGs.** An edge can help only in this way, and then leaving A out gives a lower total. The author has to weigh the work of using the skills separately.
- **Changing the cue of a trick that is already known** can lower the cost of later skills a little, because it leaves less to rule out. An exact copy changes nothing.
- **An invented mark can stand for progress.** Recognizing eight letters at once has a load of 9. Doing it letter by letter, with a made-up mark after each, has a load of 3 and costs more to learn. The learner's work in giving the marks a meaning isn't counted.
- **An average can hide what is rare.** If long questions have little weight, a slow method that B relies on hardly shows in B's learning cost.
- **Learners are taken to have good habits.** Nothing is counted for finding out which method is best, except ruling the others out each time. A learner with worse habits needs more effort than the numbers say.
- **An exception has to be recognized at a glance.** It wins only if it can be used at the same moment as the rule. If the learner has to work something out before they notice the exception, the rule can be used first, and then the exception can't be learned after the rule. This is proved for [*aller*, noticed only once the subject is in mind](../../../examples/beginner-french/PresentTense.md#an-exception-that-is-noticed-too-late).
- **Mixing up similar rules costs nothing** unless they compete for the same place.
- **The author supplies how questions look and which answers are right.** Two DAGs can only be compared if these are the same for both.

## What a DAG says

The author chooses the skills, as the [charter](../charter.md) says. So a skill has no fixed job, such as "adding numbers", that it is supposed to do in full. It is only the particular things that it contributes, and several different skills can add. Whatever one skill leaves out, other skills have to cover if a [task](#when-a-dag-covers-its-tasks) needs it, and the effort of learning those skills counts too.

A DAG says what each skill contributes and which skills come before which. Each skill has a program, made of what it and everything before it in the DAG contribute, and nothing else. Learning a skill therefore changes the program that the learner runs. Skills never refer to, call or contain each other, so a skill can be added without changing any other. [DAGs in Lean](../../../src/lean/Programs.lean)

For example, long division comes before testing whether one number divides another. A digit-sum test for 3 can be added as another skill, with an edge to testing divisibility. No other skill changes, but the program of testing divisibility now contains the digit-sum test as well. [Divisibility](../../../examples/grade4-arithmetic/Divisibility.lean)

## When a DAG covers its tasks

For each task, a DAG names one of its skills as the anchor, the skill that the task is about. A DAG covers its tasks when the program of each task's anchor solves the task, and the task is still solved with every skill in the DAG mastered. Solving it means that the work ends and every problem gets a right answer, whatever the learner chooses along the way. The skills before the anchor do not have to solve anything. They may be heuristics that sometimes fail or get only part of the way. Lean calls such a DAG `Valid`.

Covering the tasks does not make a DAG good. These DAGs for adding numbers of any length are all proved to cover addition: digit sums before the rest of column addition, the same two skills in the opposite order, all of it as one skill, and a method that adds both digits and the carry in one go. [Column addition](../../../examples/grade4-arithmetic/ColumnAddition.lean)

In general nothing decides whether a program solves a task, because there are infinitely many problems. It has to be proved.

With the model below, a prerequisite can break a DAG, because it enters the program of every later skill. If its cues come up where it does not belong, it can give wrong answers.

## Paper and mind

The model of computation is supplied to the DAG layer, which does not say how a program works. The one used here is a page and a mental workspace. It covers only part of what the model is meant to be, as the end of this section says. [Paper and mind](../../../src/lean/Machine.lean) · [Connection to DAGs](../../../src/lean/Paper.lean)

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks at places on the page, and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

**Attention** is what it takes to do one problem with the skills that a program contains. Taking a step costs one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each place that its cue looks at. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely. For one problem on which the work is sure to end, it can be calculated. Whether and how the effort of learning a skill follows from attention is part of the open question above.

Options that stay open cost nothing here, because the learner loses nothing by taking one of them first. This may miss the cost of asking whether to use a heuristic. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

**What the Lean model leaves out.** The model is meant to work like a constraint solver. There, what has been written says something about the problem, each step narrows down what the answer can still be, and no step rules out every right answer. In Lean, marks say nothing. A step may write any mark in a blank place, so a wrong digit is as good a step as a right one. Only the answer at the end is checked. A page that fills up is therefore not a narrowing of the possible answers. What a mark says, and which steps are sound because of it, are open questions. A result about skills, effort or edges that depends on steps being allowed to write anything is a result about the Lean model, and says little about learning.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **An anchor for each task (tentative).** An anchor only serves to say whether the DAG covers the task. Skills that would solve a task only together do not count unless some skill comes after all of them. This is stricter than the charter, which only asks that the skills cover every task between them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practising parts long before they are seen to belong together may be good teaching.
- **What is mastered when a task is done (tentative).** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A DAG that covers its tasks solves all of them. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **Whatever the learner chooses (tentative).** A task counts as solved only if every way of doing the work ends with a right answer. A weaker rule, such as ending with a right answer sooner or later, may also be reasonable.
- **The model of computation (tentative).** It is meant to work like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. The Lean model has the state but [not the constraints](#paper-and-mind). A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG and a prerequisite are means the same for a model of computation that has no notion of steps. The model supplies what a skill can contribute and when a program solves a problem.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Choosing between methods (tentative).** The learner has a [habit](#a-tentative-definition-of-effort), the same in every question. The other candidates each go wrong. Taking the quickest way in each question rewards luck: someone who looks for a mark in a row of ten needs 5.5 looks on average from either end, but only 3 if they always happen to start at the nearer end. Halfway between the quickest and the slowest makes everything harder once a slow method is known, even if a quick one follows. Equal chances for every method have the same fault, and can be lowered by learning the same trick twice.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. So there are many reasonable choices, each better in one way and worse in the other, and no single best one. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes (tentative).** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. Mnemonics help in a similar way, so this is not ruled out, but it is unclear whether it is the same thing.
- **Chunks (tentative).** A chunk is a mark that stands for several others, such as one mark for the shared start of five phone numbers. Learning the shared start once leaves less to learn than learning it five times, and each use costs one more mark. A chunk pays only when its structure is reused. There is no separate kind of thing for it in the model.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** A skill has no minimum size, so a DAG cut into very small skills may do well on both axes. The number of skills and the depth show how finely it is cut, and someone who prefers fewer, larger skills can compare DAGs on those.
- **Recall.** Recalling that 7 times 8 is 56 works like the rest of what a skill contributes: a cue, and what to write when it appears. Knowing a multiplication table is knowing many of these. How they are arranged in a table is not part of the model.

## Who chooses and stops?

Suppose that a learner has mastered adding one. An author who says how often to repeat it can supply the answer to every addition, even if every step counts as effort. So choosing, continuing and stopping belong to the skill, and a guarantee that holds whatever the learner chooses needs every choice left open to be safe. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. So how hard a routine is before it is learned, and how easy it is once mastered, do not settle how much a learner saves on a second routine that begins or ends the same way. [Decomposition and transfer](../responses/ink-compound-mastery.md)
