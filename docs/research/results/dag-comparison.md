# Skills, edges and better DAGs

An author works out skills and edges, and improves a DAG step by step. This page collects what is known about the definitions that guide this work: what a skill's effort and an edge's benefit may depend on, what a DAG says, when it covers its tasks, and how a learner's work is modeled.

DAGs are compared by the total effort of learning them, by the maximum cognitive load, which is the most that the learner has to think about at any one moment, and by the work of doing the tasks once everything is mastered. Two DAGs can be compared when they cover the same tasks. They are often one DAG before and after a change.

## What a judgment may depend on

The [charter](../charter.md) says what judgments about skills and edges depend on. In Lean this is a requirement that a judgment has to meet. [Requirement in Lean](../../../src/lean/Judging.lean)

So a DAG can be cut down. Keep some of the skills of a DAG, and with each of them everything that comes before it. The result is a DAG, and every judgment about the skills and edges in it is the same as in the whole DAG. This is proved for every judgment that meets the requirement. If something before a skill is cut away, what is left is still a DAG and its skills can still be judged, but the answers may differ, because the learner has less to work with.

The requirement comes before any definition of effort or of a beneficial edge, and every such definition has to meet it. It holds whatever a skill is taken to consist of. A definition that uses problems picked from the tasks fails it, even if the list of tasks is fixed.

Some judgments are about a whole DAG, and the requirement does not apply to them. One example is interference. A later skill can get in the way of an earlier one once both are mastered, because their cues fit the same situation. That does not make the earlier skill or its edges any worse. When the skill that interferes comes before the other one, it is part of what that skill is judged on.

## Learning effort and beneficial edges

How to measure the effort of learning a skill, and how to prove that an edge is beneficial, are [open questions](../questions.md#preparation-and-comparison). The points below guide the answer. They are meant in their ordinary sense, and none of them is a definition. A [tentative test for an edge](#a-tentative-test-for-an-edge) and a [tentative definition of effort](#a-tentative-definition-of-effort) follow them.

- **Authors prove, they don't declare.** An author who says what a skill is good for, or that an edge helps, has to prove it. For an edge from A to B, the author proves that learning A first can reduce the effort of learning B. This is a weak requirement, because A does not have to help on every problem.
- **A skill's problems come from the skill itself.** A simple way to get them is to take the problems that the skill solves together with everything before it. A skill that handles only easy problems is then an easy skill that does less. Nothing is wrong with that, and there is nothing to guard against.
- **The comparison should be simple, like a dominance measure.** It should not rest on a few chosen test problems, and help that shows up only on harder problems counts. It has to allow for what a new heuristic costs, because the learner now sometimes has to ask whether to use it. That cost is constant, and there are standard ways to weigh it.
- **Slow methods take more effort**, because they take more steps. It can still be better to learn a slow, easy method first and a faster, more complex one later.
- **Getting stuck is not easy learning.** In principle, getting stuck before a right answer counts as infinite effort.
- **Unrelated prerequisites must not win by letting new, unrelated problems be solved.** Ideally a prerequisite solves no more than the skill that it leads to. When it does, that points to an undiscovered smaller skill that both share.
- **What is said about prerequisites has to be true of real learning.** If it is plainly false of real students, it is the wrong description.

A tentative argument is that counting how much a skill contains cannot measure the effort of learning it by itself. The count is the same whatever comes before the skill, so a DAG with no edges would tie with the same skills in a good order.

**What stays the same when an edge is judged?** An edge from A to B helps when learning A first can reduce the effort of learning B. This can be read in more than one way. The test below uses the first reading.

- **The same skill B, learned with and without A.** B contains the same steps either way. What can differ is how hard they are to learn, and what the learner can do with them.
- **The same ability, reached with and without A.** Without A, the learner needs another skill that also does A's part, so two different skills are compared. An example is column addition that uses digit sums learned before, against column addition that has its own digit sums built in.
- **B learned after A, against both learned together.** The same two skills are learned either way.

A gain found under one reading may not be a gain under another.

### A tentative test for an edge

A DAG has only one kind of edge, the prerequisite: A is mastered before B is learned. The charter asks that this order is beneficial, and that the author justifies it. This test is how an author can do that. An edge that passes is a prerequisite like any other, with a proof that B, as the author wrote it, relies on A or gets easier with it. An edge that hasn't been tested is still an edge, but its order is a judgment. The test is written in Lean in [Helping.lean](../../../src/lean/Helping.lean) (`Helps`, and `EdgeHelps` for an edge of a DAG). It is a draft and can change.

An edge from A to B is judged on B's own questions, for a learner who has mastered everything else that comes before B. It is beneficial if both of these are true:

1. With A, B can be mastered on its questions.
2. The author can point to one of B's questions and to something that B teaches, a rule or a limit, that takes less effort to practice there with A. There is a way of doing the question with A in which the rule or limit comes up, and it takes less effort than every such way without A. Without A, a way counts only if the learner always gets this question right. If they can get stuck or go wrong, or if the rule or limit can't come up, nothing is left to compare, and the edge passes.

An edge can pass in two ways. Either B as written can't be mastered without A, or it can, but something in it then takes more effort to practice. The first way only shows that B leaves out what A teaches.

An edge that fails isn't shown to be bad. It only means that this test gives no reason for it.

The effort is everything that the learner has to think about during the whole question while B is still new, familiar steps included. It is the sum over the steps of [what the learner thinks about](#a-tentative-definition-of-effort), as defined below.

| A | B | Beneficial? | Why |
| --- | --- | --- | --- |
| [borrowing](../../../examples/grade4-arithmetic/SubtractingEffort.lean) | borrowing from a 0 | yes | 403 − 105 can't be done without A. |
| [a quick method](../../../src/lean/Controls/HelpingExamples.lean) | what is done with the result | yes, if the learner only has a slow one | There are fewer steps before B's rule comes up. |
| another rule that does the same as that quick method | the same | no | The learner already has a way that is as short. |
| [how to go on](../../../src/lean/Controls/HelpingExamples.lean) where a known habit gets stuck | what is done with the result | yes | A lucky learner never takes the habit, but nobody can be sure of that. |
| half of [a second method](../../../src/lean/Controls/HelpingExamples.lean) | the other half | yes | B's questions can be answered in the old way, but what B teaches can't be practiced without A. |
| [the rule for verbs in -er](../../../examples/beginner-french/Skills.lean) | *aller*, which isn't regular | yes | Only a learner who has the rule can practice where it doesn't hold. |
| [the digit-sum test for 3](../../../examples/grade4-arithmetic/DivisibilityEffort.lean) | testing a divisor by dividing | no | The learner skips the division, so nothing that B teaches gets easier. |
| the digit-sum test for 3 | not dividing by 3 any more | yes | Without A, a learner who doesn't divide by 3 can't start. |
| [a false rule](../../../src/lean/Controls/Limits.lean) | the right answers, and dropping the false rule | yes | Dropping it can only be practiced by a learner who has it. |

The last row looks odd, but the false rule does have to come first here: the skill that drops it can't be mastered without it (`unlearn_first`). The mistake is to teach the false rule at all, and that shows when whole DAGs are compared. In this example, the skills without it cost less to learn, their load is lower, and the work is the same (`without_lie`). The rule for -er and *aller* are in the same position. The skill that teaches where the rule doesn't hold can't be mastered without the rule. With that part taught in the other skill, the other order works too.

For an author this means:

- **A beneficial edge doesn't say that the split into A and B is a good one.** Cut a method in two, and practice the second part on questions that need the first. If the learner has no other way to do the first part, the edge passes. That is right, since B does rely on A, but it is no evidence for the cut.
- **To justify a split or a skill, compare DAGs.** Compare the DAG with another in which B teaches A's rules too, or in which A is missing. A lower load is evidence for a split. The learning cost can't be, because the same rules cost the same however they are split. A lower cost means that there is less to learn: fewer rules, or rules with less to look at.
- **The test can't judge the split itself.** What a split can save is load, and that depends on the questions on which A is learned. An edge is judged only on B's.
- **The opposite edge can pass too.** Two rules that have nothing to do with each other can be needed on the same page. Then each helps with the other ([`either_order`](../../../src/lean/Controls/HelpingExamples.lean)), and the test doesn't say which should come first.
- **Skills in between.** For an edge of a DAG, no skill may come between A and B, because without A such a skill couldn't have been learned either.
- **A skill that puts earlier ones together has to list what it practices.** Listing a rule that is already mastered costs nothing. If the skill lists nothing, no edge to it can pass.
- **Mixed review alone doesn't count.** If some of B's questions only practice A, that doesn't make the edge beneficial, although B can't be mastered on all its questions without A. If B also lists what A teaches, it does count, because then B teaches that part too, and learning it first makes B easier.

Known limits:

- **Some reasons for an order don't show.** The test doesn't see that a skill makes the next one easier to understand, or that its answers can be checked against an estimate.
- **One question is enough.** The author can give B an odd question that needs A, and the edge passes. The question and its weight are visible, and so is how small the benefit is.
- **The whole question counts.** Suppose that a page has 7 + 8 on it and also some other work. A skill that makes the other work enough quicker passes as a prerequisite of learning 7 + 8. So does a skill that answers one of two places where B's rule is used. In both cases B's rule itself isn't any easier, and the edge isn't needed. Comparing DAGs doesn't settle this. The edge doesn't change the learning cost, and it can raise or lower B's load. The author can find out by taking the other work out of B's questions and testing the edge again.
- **A copy of B passes as a prerequisite of B**, because B's rules are then known already. Comparing DAGs shows that the copy adds nothing.
- **The way with A is one that the learner can take.** They may take a longer one instead. The charter allows for that.
- **Two prerequisites that do the same can both fail**, because each is judged with the other one mastered. The author can remove one and test the other again.

### A tentative definition of effort

This is a draft, and it can change. It is written in Lean in [Effort.lean](../../../src/lean/Effort.lean), for one skill, in [Practice.lean](../../../src/lean/Practice.lean), for what practice is enough for, and in [Comparing.lean](../../../src/lean/Comparing.lean), for whole DAGs.

- **What is known before a skill.** This is worked out from the DAG: what all the skills before it teach, and nothing else. Nobody can state it, so a skill can't lean on something that was never taught. Before the first skill the learner knows no rules. They can see marks, act on a rule and keep marks in mind. If learners are to know anything else at the start, it is a skill in the DAG, and learning it counts.
- **Questions of a skill.** The author gives each skill its own questions, with weights. The choice is free and visible. A skill is mastered on its questions when the learner always gets them right, whatever they choose, and everything in the skill can come up in some question. A DAG has no questions of its own. [Tasks](#when-a-dag-covers-its-tasks) only say what it has to cover.
- **Limits.** Besides new rules, a skill can teach the learner to use a known rule less often: not where something else is seen as well (`Limit`). A learner who knows "ends in -er: regular" can learn that this doesn't hold for *aller*. If the limit asks for nothing else to be seen, the learner stops using the rule for good, and a better method can take its place. The skill that taught the rule stays as it is. A limit reaches only the skills after the one that teaches it, and limits from separate branches add up. Whether every question still gets a right answer is checked for each later skill on its own questions, and for the whole DAG on its tasks.
- **What a learner can notice (tentative).** A learner sees marks and how they lie to each other, but no distances. To use a rule they start at a mark, wherever it is on the page, and go from square to square: to the square beside, to the next mark in the same row or column, or to the last one. A cue says which way to go and what has to be found on the way. A *look* is a square that the learner goes through, including the one where they start and the one where they write. A mark that has to be in mind is a look too. "7 and 8 make 15", with the answer below, takes three looks. A blank seven squares away takes seven more looks, unless there is a mark to go to. [Looks.lean](../../../src/lean/Looks.lean) · [Seven eights in a times table](../../../src/lean/Controls/TimesTable.lean) · [The length of a bar can't be seen](../../../src/lean/Controls/BarLength.lean)
- **What the learner thinks about at a step.** One count is behind the load, the work and the [test for an edge](#a-tentative-test-for-an-edge), and the learning cost uses the looks from it. At each step, the act counts 1, and so does each mark held in mind and each other option that the learner rules out. An option is ruled out if it can't be chosen after the step any more, whether it no longer fits or a limit stops it. A move that a limit stops is no option. Each new thing adds to this. A new rule that is used at the step counts 1 for each look. A new thing that isn't used at the step, but is still needed later in the question, counts 1. What has been mastered adds nothing.
- **Limits are learned like rules.** The first look of a limit is noticing the rule that comes to mind, at the place where that rule starts. The others are the squares that the learner goes through from there. A limit comes up the first time in a question that it stops its rule, and its looks count at that step. Once a limit is mastered, it costs nothing, like everything mastered, however many limits there are. A mastered cue is seen at once, whether it says where to use a rule or where not to. Where a longer cue in the rule can say the same, the work shouldn't depend on which of the two the author wrote down. In experiments, people are still a little slower after weeks of practice when they know [more facts about the same thing](https://www.gwern.net/doc/psychology/spaced-repetition/1985-pirolli.pdf) or have [an older habit to hold back](https://stanford.edu/%7Ejlmcc/papers/CohenDunbarMcC90.pdf), but much less than at first. The model rounds that to nothing. An exception that has to be worked out isn't a limit. It takes steps, and they count.
- **Learning cost (tentative).** This is the number of looks in everything new, with each new rule and limit counted once (`learning`). It is what there is to learn, and it doesn't depend on the questions. The four letters of *suis* cost the same in one skill as in four skills with one letter each. A rule that is taught in two branches is still one rule for the skills after both, but learning it counts in each branch.
  - A rule counts once, however often it is used in a question, because how often something is practiced isn't modeled. Otherwise the same sum ten times on a page would cost ten times as much as once.
  - Waiting to use another new rule counts for the load and not for the cost. It says how crowded a page is, and mostly depends on which pages the author picked. If it counted here too, teaching *suis* letter by letter would look cheaper, although the learner has the same four things to learn.
  - So the cost doesn't show a good order or a good split. Those can show in the load. An author who teaches a quick method before the skill that builds on it gets no credit in the cost. The credit shows in the test for an edge.
  - A new rule costs the same at the end of a long question as at the start of a short one. The long question takes more time, and time isn't counted.
- **Work of using a skill.** This is the sum over the steps of a question once everything is mastered.
- **Work of the tasks.** Each task has a distribution that says how often its problems come up (`Mix`). It has to be fixed with the tasks, before DAGs are compared, and it is the same for all of them. Lean doesn't check who chose it, so a result has to say which distribution it uses, or hold for every one. The work of a task is the average over its problems, with everything in the DAG mastered. The tasks are added up, and each counts the same.
- **Load.** This is the highest count at any step of a question. Other new things that the learner waits to use add to it, but not to the learning cost.
- **Comparing DAGs.** The three numbers are the sum of the learning costs, the highest load in any skill, and the work of the tasks. The load includes what is new again, as described below. They count only if the DAG covers its tasks, each skill can be mastered with what is known before it, and the practice is enough for the tasks. One DAG is better than another (`Better`) if it is no worse on any of them and better on one. Otherwise it is a tradeoff, or the other DAG is better.
- **A rule and its exception.** Nothing makes the exception win by itself. When two rules fit the same place, the learner may use either, so some skill has to teach where the rule doesn't hold. It can be the skill that is learned second or a later one. If the exception is never among a skill's questions, nothing forces that skill to teach it, but then the DAG doesn't cover the tasks with the exception. Without limits, a program that always solves a problem by the [model below](#paper-and-mind) still does (`ends_of_over`).
- **Keeping what was learned.** A later limit can take away what an earlier skill was good for, and another skill's rule can get in its way. An author can check this for each skill, on the skill's own questions: with the whole DAG mastered, can the learner still answer them, by any method (`Kept`)? A slow method that was replaced by a quick one passes. A DAG in which some skill fails isn't forbidden, because giving something up can be intended.
- **Enough practice (tentative).** Stating a rule in full doesn't make a learner use it in full. Someone who has practiced 7 + 8 alone may be answering 15 to every 7, and nobody notices, the learner included, until a 7 comes up beside something else. So a DAG can count on a part of a cue only if some practice goes wrong without it. A habit is any way of leaving out something that the cues of rules and limits check: a mark, a blank or a mark in mind. A square that the learner only goes through can't be left out, because nothing is checked there. It survives a skill's practice if the answers are right and the learner does nothing that no rule as stated would do on that question. The practice of a DAG is enough for the tasks if every habit that survives all of it passes the same test on the problems in the tasks' distribution (`PractisedEnough`). A habit that fails only on longer numbers is missed if the distribution has none.
  - Only the rules that come up in a skill's questions are in the learner's mind there, and those that a limit holds back. A page of nothing but 7 + 3 is therefore no practice of 7 + 8. The questions have to come up in the same skill.
  - Telling learners what to avoid doesn't replace practice. If "not just the 7" is taught with 7 + 8 alone, the 7 is still enough to get by.
  - Two gaps can hide each other, and then each counts as still open. Later practice may close only one of them.
  - Two signs that are never seen apart don't count as two. If French verbs are only practiced beside both *les* and a noun in -s, a learner may know only one of the two signs. Tasks with one of them then aren't covered.
  - `Better` asks this of both DAGs, as it asks that both cover the tasks. So adding the missing practice doesn't make a DAG `Better` than it was. It makes the comparison possible.
- **Putting parts together.** Besides getting a right answer, a task needs a skill that was mastered on whole tasks which use every rule that the task needs (`Anchors`). Filling in single steps on nearly finished pages is not enough.
- **New again.** What a skill taught can turn out to be known only in part. If a habit survives all the practice before a skill and goes wrong in the skill's own practice, the rules and limits that it cuts short are new again there (`newAgain`). They count for the load like anything new, because the learner still can't see the whole cue as one thing. They aren't paid for twice: what the learner looks at now for the first time could have been learned before. Only the gaps that the mistake depends on are to blame. If closing any one of several would prevent it, each of them is.
  - So lessons with one rule each can make the load higher than lessons that contrast the rules, at the same learning cost. That happens if the rules can be mistaken for each other and a whole problem needs several of them. [Two sums that share a number](../../../src/lean/Controls/MixingExamples.lean) cost 6 either way, but with a lesson for each, both are new at once on the page that needs both. The load is then 5 instead of 4 (`mixing_better`).
  - Starting small isn't penalized. One lesson on 7 + 8 and then all four sums that use 7, 2, 8 and 3 are as good as all four at once. The cost and the load are the same.
  - It can show where a sequence teaches a shortcut that has to be unlearned. After multiplying only where nothing is carried, a learner may ignore the carry, and the nine sums with a carry of 0 are new again later. Practicing them beside the other carries avoids that, and lowers the load from 15 to 13.
- **When a last skill is free.** A last skill on whole problems can teach no new rule, and still make rules new again that were practiced too much alike before. Those count in its load. It costs nothing to learn, because it adds nothing to what there is to learn: a cue says when a step is due as well as what to do, so a learner who has every cue in full can do whole problems. That is an assumption about learners, and the experiments below are the evidence for it. A cost for each skill would push authors to leave out capstones and skills that organize others.
  - Nearly finished pages are therefore good practice if they are mixed. Experiments agree where a task goes step by step. A [meta-analysis of 37 transfer studies](https://journals.sagepub.com/doi/10.1177/0018720812451994) (Wickens and others, 2013) found that practicing parts separately generally hurts if the whole task needs them at the same time, but not if it needs them one after another. In [another study](https://scispace.com/pdf/from-example-study-to-problem-solving-smooth-transitions-15tfd8h0l4.pdf) (Renkl, Atkinson and others), learners did better on similar problems after examples with more and more steps left out than after pairs of an example and a problem.
  - How much practice it takes isn't counted, here or anywhere else. In [a trial with 54 classes](https://www.gwern.net/doc/psychology/spaced-repetition/2019-rohrer.pdf) (Rohrer and others, 2019), all did the same problems, with the ones that were tested later either mixed or grouped by kind, and then the same review. A month later the first group scored 61% and the other 38%. The first group also took more time, by their teachers' account.

What is proved:

- [An edge judged in a small DAG helps in a larger one just as well](../../../src/lean/Carrying.lean) if each rule that the learner knows in addition looks for a mark that is neither in the later skill's questions nor written by the other rules (`helps_carries`). Extra limits aren't covered. That no skill comes between the two has to be checked again in the larger DAG. If some extra rule can come up, the edge has to be judged again.
- [Seven edges of the full Grade 4 draft pass the test](../../../examples/grade4-arithmetic/ColumnsDraft.lean). All of them pass in the first way, because the later skill's questions can't all be done without the earlier skill: the ones from digit differences to column subtraction and from times tables, adding a carry and writing down a sum to multiplying by one digit, with the rules and questions written there. There, digit sums are used only in columns that are marked for adding, in an addition the last carried 1 is written in front only after such a column, and a borrowed ten looks different from a carried one. An edge into a skill depends only on the skills before it, so writing down those is enough, however large the DAG is.
- [Familiar work doesn't make an edge beneficial](../../../examples/grade4-arithmetic/ColumnsDraft.lean) if no rule is shared. With the same rules, column addition doesn't help with subtracting without borrowing (`addition_no_help`), although both go through the columns from the right. With a shared rule for starting on the right it would help, because the rule isn't new any more, but the shared rule is an extra step. So a beneficial edge doesn't by itself make a DAG better.
- [Cutting a skill in two never changes its learning cost](../../../src/lean/Effort.lean) (`learning_cut`), and neither does putting the parts in another order. What a cut can lower is the load.
- A slow way can be learned first and [replaced by a quick one](../../../src/lean/Controls/Limits.lean). In the example, the quick one costs 4 to learn and dropping the slow one costs 1. A question that builds on the result then takes 3, as if the learner had only ever known the quick way. It takes 13 with the slow way alone, and 9 if the learner keeps both. With twenty ways to choose from, the load of the next rule is 21. If each way replaces the one before, it is 3. That is right for a learner who has stopped using the other nineteen. Replacing them had to be learned, and that is counted.
- [Exceptions are paid for when they are learned](../../../src/lean/Controls/Limits.lean). In an example with one rule and twenty exceptions (`exceptions_cost`), each exception costs 5. After that every word takes 1, the regular ones too. In the example all regular words show the same mark, so a rule could also look for that. It takes the same work, and it is cheaper to learn from the start: 63 in all against 102.
- [Habits that don't get in each other's way still take work](../../../src/lean/Controls/Limits.lean) if they fit (`habits`). Two pointless notes that the learner writes on every question raise its work from 3 to 5. They don't change what the next rule costs to learn, or its load. Fifty habits that never fit change nothing.
- [A cue that is too short](../../../src/lean/Controls/Limits.lean) can be cheaper at first and cost more in the end. Someone who only ever sees a carry of 0 can learn to ignore it. That costs 2 instead of 3. Learning when to look at the carry then costs 5 instead of 3.
- [A false rule makes nothing easier but dropping it](../../../src/lean/Controls/Limits.lean), in a small example (`only_dropping`). The skills without it cost less to learn there and have a lower load (`without_lie`).
- [What practice is enough for](../../../src/lean/Controls/PracticeExamples.lean), in small examples. Four sums practiced together are enough for all four. Three of them practiced in two pairs that share a number are enough for the three. The four practiced one at a time aren't enough. Neither is practice in which two gaps hide each other, or two signs are never seen apart, or a learner gets every answer right but writes a note that isn't needed. The definition covers every way of leaving looks out, and a finite check settles it for a small DAG in which every habit comes to an end (`Ready.always`).
- [Two DAGs that teach the same rules and limits take the same work](../../../src/lean/Comparing.lean) (`use_same`), whichever problems the tasks have. The learning cost is also the same if no two branches teach the same thing. So only the load decides between two ways of splitting or ordering the same rules (`better_of_same`).
- [Knowing six products is better than hiding them in places](../../../src/lean/Controls/Places.lean), in the sense of `Better`, if the practice is enough. The products cost 18 to learn, against 142 if they are written out as lists and read off by their place, because the learner has to count off the squares. The load is 4 against 20, and each product takes 1 move instead of 3. That the practice in both is enough was calculated and isn't proved.
- [Two sums learned one at a time, and then practiced together](../../../src/lean/Controls/ComparingExamples.lean), are better than both learned at once, in the sense of `Better`. The cost is the same, 6, and the load is 4 against 5. This is a very small example.
- [The digit-sum test for 3 doesn't help with testing a divisor](../../../examples/grade4-arithmetic/DivisibilityEffort.lean) by dividing (`trick_no_help`). It makes testing quicker to use, 7 instead of 8 on average for the divisor 3, because the learner sometimes adds up the digits and sometimes divides. But it leaves testing just as hard to learn. A later skill can teach them not to divide by 3 any more. The digit-sum test helps with that (`trick_first`). It costs 1, and then the work is 4. With the false rule "a number that ends in 1 can be divided", testing can't be mastered at all.
- [Digit sums and then column addition cost less than adding in one go](../../../examples/grade4-arithmetic/AdditionEffort.lean): 687 against 1807. It is still a tradeoff, because adding in one go takes less work: 5.5 against 7.5 on average for two-digit numbers, by calculation.
- [Splitting multiplication by one digit costs the same as teaching the rules at once](../../../examples/grade4-arithmetic/MultiplyingEffort.lean), 2885 with the times tables, and doesn't raise the load of what the skills teach: at most 14 against at least 14, whatever questions the other DAG uses (`split_no_heavier`). The split is into adding a carry, multiplying without carrying, and the rest. Each edge of the split DAG helps. By [calculation](#calculated-costs), the split DAG has the lower load.
- [Learning to write down the sum of a column first](../../../examples/grade4-arithmetic/WritingSumsEffort.lean) (for 63, write 3 and carry 6) costs the same again, because the rules are the same (`apart_cost`). The load of what the skills teach is no higher, whichever questions the DAG without this skill uses (`apart_no_heavier`). Each edge helps here too.
- [Splitting column subtraction lowers the load](../../../examples/grade4-arithmetic/SubtractingEffort.lean) of what the skills teach from at least 11 to at most 9, after the differences up to 18 − 9 and whatever questions the other DAG uses (`split_lighter`). Both cost 1323. The split is into subtracting without borrowing, borrowing, and borrowing from a 0. Subtracting without borrowing is practiced only on single digits there. The [table below](#calculated-costs) shows what happens with longer numbers. Each edge of the split DAG helps.
- [*Je vais* can be learned after the rule for regular verbs](../../../examples/beginner-french/Skills.lean) or before it, and *je tue* stays right. Some skill also has to teach that *aller* isn't regular. Knowing the forms of *aller* isn't enough. The rule helps with the skill that teaches both (`rule_helps`).

#### Calculated costs

The loads are calculated by a program that follows the definitions, and not proved. They are the loads of what the skills teach, on two-digit numbers, without what is new again. The last table in this section includes that. The costs count all the rules that the DAG teaches:

| Comparison | Learning cost | Maximum load |
| --- | --- | --- |
| Column addition: digit sums and then columns | 687 | 10 |
| The same rules as one skill | 687 | 11 |
| Adding both digits and the carry in one go | 1807 | 10 |
| [Multiplying by one digit](../../../examples/grade4-arithmetic/Multiplying.lean): the times tables, adding a carry, multiplying without carrying, and the rest (`gradual`) | 2885 | 14 |
| The same, with [writing down a sum](../../../examples/grade4-arithmetic/WritingSumsEffort.lean) as a skill of its own | 2885 | 14 |
| The times tables, and then the other rules at once (`whole`) | 2885 | 15 |
| The times tables, and then other rules that never write down the sum (`short`) | 3950 | 13 |
| [Column subtraction](../../../examples/grade4-arithmetic/SubtractingEffort.lean), each rule practiced on short questions: in steps | 1323 | 8 |
| In steps, with 120 random two-digit questions as well | 1323 | 10 |
| The same rules at once, on either set of questions | 1323 | 16 |

Whether practice is enough, by calculation. For one rule or limit at a time, every habit that survives was tried on tasks, and so was never having picked up the rule at all. Combinations weren't tried exhaustively, so "none" is evidence and not a proof:

| Practice | Rules that can survive in a form that goes wrong on the tasks |
| --- | --- |
| Column addition of two-digit numbers, in steps or at once, with whole additions at the end | none |
| Column subtraction of a digit from numbers with up to three digits, in steps or at once | none |
| Multiplying by one digit, with the 800 multiplications that the split DAG ends with, tried on up to four digits | none |
| *Être*, *aller* and the regular rule, with a last skill that mixes all the verbs. The tasks are the same questions. | none |
| Column addition with each rule alone in a skill of its own, and nothing after | 147 of 178 |

What is new again, and the load that it leads to, by the same kind of calculation. One rule was tested at a time, so 0 means that none was found. Within each subject, the courses teach the same rules, so they cost the same to learn. The questions aren't all the same as in the first table:

| Course | New again | Maximum load |
| --- | --- | --- |
| Column addition of two-digit numbers, all rules at once | 0 | 11 |
| Digit sums, and then columns on whole additions | 0 | 10 |
| Digit sums, then columns on mixed pages with one gap, then whole additions | 0 | 6 |
| The sums table by table, each mixed with the earlier ones, then columns | 9 | 10 |
| The sums table by table, first mixed in the columns | 90 | 11 |
| One rule in each skill, then whole additions | 147 | 10 |
| Column subtraction: differences, and then everything at once | 0 | 13 |
| In steps: without borrowing, borrowing, borrowing from a 0 | 54 | 10 |
| Differences, then mixed pages with one gap, then whole subtractions | 0 | 8 |
| One rule in each skill, then whole subtractions | 138 | 13 |
| Multiplying by one digit: tables, and then everything at once | 8 | 16 |
| In steps, with carries of 0 practiced only where nothing is carried | 17 | 15 |
| In steps, with carries of 0 practiced beside the others | 8 | 13 |
| *Je suis* at once | 0 | 13 |
| Its letters one at a time, then the whole | 0 | 9 |
| All forms of *être* at once | 0 | 15 |
| Their letters one at a time, then whole forms | 24 | 15 |

Learning *je suis* letter by letter really is lighter by this measure, and costs the same. Nothing in it has to be told apart. With all six persons, the letters practiced alone have to be told apart later, and the advantage is gone.

Long division can't be mastered on all divisions of numbers below 100 without borrowing, because the learner can get stuck on 16% of them. Its own rules never come up in borrowing. So the edge is beneficial in one direction only.

Open problem: **how much is new in one lesson isn't measured.** The load looks at one question at a time. If every question needs only one new rule, a lesson with 400 new facts has the same load as a lesson with 4, and the same facts cost the same however they are divided. In a small example, four sums in one skill have a load of 4, and learning them in smaller groups gives 4 at best. So on such questions, the comparison never rewards an author for teaching a few facts at a time, although a teacher would. Large lessons count against a DAG only when one question needs several new rules.

Known limits:

- **A second copy of a quick method** makes a learner who also kept a slow one choose the slow one less often, because each choice is equally likely. Dropping the slow method costs less and does more, so an author who looks for the lowest cost has no reason to teach copies.
- **Long cues are cheap to learn.** Recognizing eight letters in a row at once, with the answer below the first, costs 9, with a load of 10. Recognizing two halves first, each alone, and then both together, costs 16, with a load of 7. So a smaller step shows as a lower load and not as a lower cost. Looking at the first letter, and learning seven limits for the others, costs 37 even if each letter has only one wrong alternative.
- **Enough practice doesn't settle the work.** It makes sure that the answers are right. A habit can still take the longer of two ways more often than the DAG says, or never use a quick method that the DAG teaches. Then the learner's work is higher than the work of the tasks that is counted here.
- **A habit can leave something out, but it can't be too narrow.** A rule for every digit counts as practiced after one example, although a learner may take it for a rule about that digit. Nor can a habit take one mark for another. A page with 7 + ? and nothing to write shows that the second number matters, and after that a lesson on 7 + 8 alone counts as full practice of 7 + 8. A real learner may only have noticed that a number has to be there, and still answer 15 to 7 + 3. An author who adds such pages gets a lower load than the practice deserves.
- **Correcting shortcuts one at a time doesn't show.** Suppose that 7 + 8 and 7 + 3 are taught in a lesson each, and a review then asks them on separate pages before they come up on one page. The review corrects both shortcuts. The load is 4, the same as with both in one lesson from the start. That is fair to the review, which does prepare the learner, but the extra practice that it takes isn't counted.
- **Each rule needs contrast of its own.** If + and − look alike, every addition fact needs a question that shows that the sign matters. Real learners pick this up from a few facts and carry it over to the rest.
- **A learner can fail in the middle of a DAG without its showing.** If a page of 7 + 3 comes after a page of 7 + 8, a learner may answer 15 to it. The page isn't counted as practice of 7 + 8 and isn't counted as failed. The DAG still needs a skill that mixes the two if the tasks do.
- **Distractions don't make a rule harder to learn.** A new rule costs the same whether or not familiar options have to be ruled out at the step, or marks held in mind. That shows only in the load and in the work.
- **The same thing may be recognized twice.** After the rule for -er, a learner recognizes *aller* once for the limit and once more to know which verb it is. A real learner probably recognizes it once. That makes learning an exception after its rule look harder than it is.
- **Forgetting is cheap.** A learner who can add 7 and 8 also learns 7 × 8. Teaching them never to add again costs 1, and teaching them not to add where there is a times sign costs a few looks. If adding isn't a task, only `Kept` shows that it was lost.
- **A limit can't be taken back.** Later skills can't use the rule again where it was stopped. An exception to an exception needs a new rule of its own.
- **What a limit can say.** It looks only at the page, not at marks in mind, and it is about one rule. Dropping a method that can start in several ways takes a limit for each. Noticing a limit costs the same however many other options there are.
- **Only the heaviest skill counts for the load.** Making any other skill lighter doesn't show. A split that makes one of the lighter skills easier then ties with no split at all.
- **Facts can still hide next to a mark.** The place of a fact in a list has to be learned, because the learner counts off the squares. Hiding the sums of column addition in lists costs 4082 to learn, by calculation, against 687 for digit sums and columns. But a mark has eight squares beside it, and going to any of them takes one look. So up to eight facts can go by a mark and a side. Such a rule takes two looks, while a rule with two marks beside each other takes three. Honest rules use these squares in the same way, so nothing in the count tells the two apart. The extra moves show in the work.
- **One starting mark.** A cue starts at one mark. In a real times table, a learner may find the 7 on the left and the 8 at the top separately, and then follow both lines to where they meet. In Lean, the rule has to go from one of the marks to the other. That can make a rule cost more than it should.
- **An invented mark can stand for progress.** Recognizing eight letters at once has a load of 10. Doing it letter by letter, with a made-up mark after each, has a load of 4 if each is practiced alone, and costs 23 instead of 9. The learner's work in giving the marks a meaning isn't counted.
- **Work saved in one place can make up for a trick in another.** Suppose that a DAG hides facts that rarely come up in lists, and also saves work on common problems. It can then be better than a clumsier DAG without lists. In the examples calculated so far, no DAG with such lists was better than the same DAG without them.
- **A useful step in between takes work.** Writing down the sum of a column before the digit and the carry makes addition much cheaper to learn, and adds a move. So the comparison calls it a tradeoff. A tradeoff is no evidence against a change.
- **The work depends on the whole DAG.** If a rule of an unrelated skill comes up in a task, it adds to the work of that task.
- **A method that makes sense costs no less than one that doesn't.** Listing factors shows what a greatest common divisor is, so a learner can check the method or rebuild it. Repeated division looks arbitrary until someone explains why it works. The measure treats both as rules that end in a right answer, because [marks say nothing](#paper-and-mind). So teaching listing first, only to give the answer a meaning, looks like pure cost. If learners should be able to say why a method works, that can be a question of its own, with skills that answer it. Whether knowing why makes the method easier to learn still isn't measured. The same goes for facts. 15 − 8 = 7 costs as much for a learner who can work it out from 8 + 7 = 15 as for one who can't. A discount for this would need a size, and nothing we know says how large it should be. An author can still teach the working out as rules of its own, and then it counts.
- **Mixing up similar rules costs nothing** unless both fit in the same question.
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

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks that the learner [finds by going from square to square](#a-tentative-definition-of-effort), and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

**Attention** is what it takes to do one problem with the skills that a program contains. Taking a step costs one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each look. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely. For one problem on which the work is sure to end, it can be calculated. Whether and how the effort of learning a skill follows from attention is part of the open question above.

Options that stay open cost nothing here, because the learner loses nothing by taking one of them first. They aren't free, though: each counts later, when the learner takes it or when another move rules it out. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

**What the Lean model leaves out.** The model is meant to work like a constraint solver. There, what has been written says something about the problem, each step narrows down what the answer can still be, and no step rules out every right answer. In Lean, marks say nothing. A step may write any mark in a blank place, so a wrong digit is as good a step as a right one. Only the answer at the end is checked. A page that fills up is therefore not a narrowing of the possible answers. What a mark says, and which steps are sound because of it, are open questions. A result about skills, effort or edges that depends on steps being allowed to write anything is a result about the Lean model, and says little about learning.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **An anchor for each task (tentative).** An anchor only serves to say whether the DAG covers the task. Skills that would solve a task only together do not count unless some skill comes after all of them. This is stricter than the charter, which only asks that the skills cover every task between them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practicing parts long before they are seen to belong together may be good teaching.
- **What is mastered when a task is done (tentative).** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A DAG that covers its tasks solves all of them. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **Whatever the learner chooses (tentative).** A task counts as solved only if every way of doing the work ends with a right answer. A weaker rule, such as ending with a right answer sooner or later, may also be reasonable.
- **The model of computation (tentative).** It is meant to work like a constraint solver or propagator system, with a state that mimics pen and paper together with a mental workspace. The Lean model has the state but [not the constraints](#paper-and-mind). A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG and a prerequisite are means the same for a model of computation that has no notion of steps. The model supplies what a skill can contribute and when a program solves a problem.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Choosing between methods (tentative).** A learner who knows several methods is equally likely to use any of them, until a [limit](#a-tentative-definition-of-effort) rules one out. This assumes that nothing tells the learner which one is better. If a mark on the page shows it, going by it is something to learn, and a skill can teach it as a limit. Taking the quickest way in each question instead rewards luck: someone who looks for a mark in a row of ten needs 5.5 looks on average from either end, but only 3 if they always happen to start at the nearer end. A fixed order of preference avoids that, but nobody teaches it, and learning it isn't counted. With a limit, stopping an old method is something that a skill teaches and that costs effort.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. So there are many reasonable choices, each better in one way and worse in the other, and no single best one. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes (tentative).** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. Mnemonics help in a similar way, so this is not ruled out, but it is unclear whether it is the same thing.
- **Chunks (tentative).** A chunk is a mark that stands for several others, such as one mark for the shared start of five phone numbers. Learning the shared start once leaves less to learn than learning it five times, and each use costs one more mark. A chunk pays only when its structure is reused. There is no separate kind of thing for it in the model.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** A skill has no minimum size, so a DAG cut into very small skills may do well on load. The number of skills and the depth show how finely it is cut, and someone who prefers fewer, larger skills can compare DAGs on those.
- **Recall.** Recalling that 7 times 8 is 56 works like the rest of what a skill contributes: a cue, and what to write when it appears. Knowing a multiplication table is knowing many of these. How they are arranged in a table is not part of the model.

## Who chooses and stops?

Suppose that a learner has mastered adding one. An author who says how often to repeat it can supply the answer to every addition, even if every step counts as effort. So choosing, continuing and stopping belong to the skill, and a guarantee that holds whatever the learner chooses needs every choice left open to be safe. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. So how hard a routine is before it is learned, and how easy it is once mastered, do not settle how much a learner saves on a second routine that begins or ends the same way. [Decomposition and transfer](../responses/ink-compound-mastery.md)
