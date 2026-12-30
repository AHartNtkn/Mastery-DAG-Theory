# Skills, edges and better DAGs

An author works out skills and edges, and improves a DAG step by step. This page collects what is known about the definitions that guide this work: what a skill's effort and an edge's benefit may depend on, what a DAG says, when it covers its tasks, and how a learner's work is modeled.

DAGs are compared by the total effort of learning them, by the maximum cognitive load, which is the most that the learner has to think about at any one moment, and by the work of doing the tasks once everything is mastered. Two DAGs can be compared when they cover the same tasks. Each may use [its own notation](writing-tasks.md), which is judged separately and accepted before the comparison. They are often one DAG before and after a change.

## What a judgment may depend on

The [charter](../charter.md) says what judgments about skills and edges depend on. In Lean this is a requirement that a judgment has to meet. [Requirement in Lean](../../../src/lean/Judging.lean)

So a DAG can be cut down. Keep some of the skills of a DAG, and with each of them everything that comes before it. The result is a DAG, and every judgment about the skills and edges in it is the same as in the whole DAG. This is proved for every judgment that meets the requirement. If something before a skill is cut away, what is left is still a DAG and its skills can still be judged, but the answers may differ, because the learner has less to work with.

The requirement comes before any definition of effort or of a beneficial edge, and every such definition has to meet it. It holds whatever a skill is taken to consist of. A definition that uses problems picked from the tasks fails it, even if the list of tasks is fixed.

**No selected problems.** A skill's problems are the ones that it solves together with everything that comes before it in the DAG. No judgment about a skill, an edge or a DAG may rest on a selection of problems, such as a list by the author, a random sample, or the easiest or hardest problems. How hard 0 + 0 is says nothing about how hard column addition is to learn. A claim about a type of problem has to hold for every problem of that type.

An edge from A to B claims less: that learning A first can make B easier. One problem where it does is enough to prove that, and the author may point to any problem that B solves. To show that A doesn't help, the argument has to cover all of them.

Some judgments are about a whole DAG, and the requirement in Lean does not apply to them. One example is interference. A later skill can get in the way of an earlier one once both are mastered, because their cues fit the same situation. That does not make the earlier skill or its edges any worse. When the skill that interferes comes before the other one, it is part of what that skill is judged on.

## Learning effort and beneficial edges

How to prove that an edge is beneficial is an [open question](../questions.md#preparation-and-comparison). How to measure the effort of learning a skill has a [draft answer](#what-it-takes-to-learn-a-dag). The points below guide both. They are meant in their ordinary sense, and none of them is a definition.

- **Authors prove, they don't declare.** An author who says what a skill is good for, or that an edge helps, has to prove it. For an edge from A to B, the author proves that learning A first can reduce the effort of learning B. This is a weak requirement, because A does not have to help on every problem.
- **A skill's problems come from the skill itself.** A simple way to get them is to take the problems that the skill solves together with everything before it. A skill that handles only easy problems is then an easy skill that does less. Nothing is wrong with that, and there is nothing to guard against.
- **The comparison should be simple, like a dominance measure.** It should not rest on a few chosen test problems, and help that shows up only on harder problems counts. It has to allow for what a new heuristic costs, because the learner now sometimes has to ask whether to use it. That cost is constant, and there are standard ways to weigh it.
- **Slow methods take more effort**, because they take more steps. It can still be better to learn a slow, easy method first and a faster, more complex one later.
- **Getting stuck is not easy learning.** In principle, getting stuck before a right answer counts as infinite effort.
- **Unrelated prerequisites must not win by letting new, unrelated problems be solved.** Ideally a prerequisite solves no more than the skill that it leads to. When it does, that points to an undiscovered smaller skill that both share.
- **What is said about prerequisites has to be true of real learning.** If it is plainly false of real students, it is the wrong description.

A tentative argument is that counting how much a skill contains cannot measure the effort of learning it by itself. The count is the same whatever comes before the skill, so a DAG with no edges would tie with the same skills in a good order. The [draft below](#what-it-takes-to-learn-a-dag) depends on what is new at the same time, so it can tell learning two things together from learning them apart. But it has this tie, and says nothing yet about whether an edge is beneficial.

**What stays the same when an edge is judged?** An edge from A to B helps when learning A first can reduce the effort of learning B. This can be read in more than one way.

- **The same skill B, learned with and without A.** B contains the same steps either way. What can differ is how hard they are to learn, and what the learner can do with them.
- **The same ability, reached with and without A.** Without A, the learner needs another skill that also does A's part, so two different skills are compared. An example is column addition that uses digit sums learned before, against column addition that has its own digit sums built in.
- **B learned after A, against both learned together.** The same two skills are learned either way.

A gain found under one reading may not be a gain under another.

### Tricks that a measure has to withstand

None of these makes learning easier, so none of them may make a DAG look better. Some of them got past measures that were tried.

- **Practice on nearly finished pages.** If effort is measured on the problems that a skill is practiced on, short or easy ones make any skill look cheap.
- **Facts hidden in places.** Someone who knows that 7 and 8 make 15 looks at two numbers. "See 8, write 15 in the 7th place of a list" looks at one, although it is the same fact. The learner then writes out whole lists, which takes far more work.
- **Marks that stand for progress.** Recognizing eight letters at once takes a lot of attention. Doing it letter by letter, with a made-up mark after each, takes little at any one time, but somebody has to learn what the marks mean.
- **Teaching something twice, or teaching something false and then dropping it.** The false rule can also seem useful, because only someone who has it can learn to drop it.

## What the learner thinks about at a step

This is a draft, and it can change. It is about one way of doing one question, and it doesn't say how much effort a skill takes to learn. It is written in Lean in [Effort.lean](../../../src/lean/Effort.lean) and [Learner.lean](../../../src/lean/Learner.lean).

- **What is known before a skill.** This is worked out from the DAG: what all the skills before it teach, and nothing else (`known`). Nobody can state it, so a skill can't lean on something that was never taught. Before the first skill the learner knows no rules. They can see marks, act on a rule and keep marks in mind. If learners are to know anything else at the start, it is a skill in the DAG.
- **What a learner can notice.** A learner sees marks and how they lie to each other, but no distances. To use a rule they start at a mark, wherever it is on the page, and go from square to square: to the square beside, to the next mark in the same row or column, or to the last one. A cue says which way to go and what has to be found where. The way itself is no condition. If there is no next mark to go to, the learner goes on from where they are, so a rule that needs a mark there has to look for it. A *look* is a square that the learner goes through, including the one where they start and the one where they write. A mark that has to be in mind is a look too. "7 and 8 make 15", with the answer below, takes three looks. A blank seven squares away takes seven more looks, unless there is a mark to go to. [Looks.lean](../../../src/lean/Looks.lean) · [Seven eights in a times table](../../../src/lean/Controls/TimesTable.lean)
- **Limits.** Besides new rules, a skill can teach the learner to use a known rule less often: not where something else is seen as well (`Limit`). A learner who knows "ends in -er: regular" can learn that this doesn't hold for *aller*. If the limit asks for nothing else to be seen, the learner stops using the rule for good, and a better method can take its place. The skill that taught the rule stays as it is. A limit reaches only the skills after the one that teaches it, and limits from separate branches add up.
- **The count at a step.** With everything mastered, the act counts 1, and so does each mark held in mind and each other option that the learner rules out. An option is ruled out if it can't be chosen after the step any more, whether it no longer fits or a limit stops it. A move that a limit stops is no option. An option that stays open doesn't count yet. It counts later, as a step if the learner takes it, or as ruled out if another move takes it away.
- **The rest of a large sheet doesn't count.** An option counts only if it starts at the same mark as the move, or if the learner has to look at the square that is written on now to use it. The same option in many places counts once. A move can also change what fits far away, for example for a rule that looks at the last mark in a row. That costs nothing at this step. So two pages can differ in any other options without changing the count (`busy_near`).
- **Limits are learned like rules.** The learner has to see all that brings the rule to mind, and also what the limit adds, and then hold back. So "not *le* with *table*" is as much to learn as "*table*: *la*". Once a limit is mastered, it costs nothing, like everything mastered. In experiments, people are still a little slower after weeks of practice when they know [more facts about the same thing](https://www.gwern.net/doc/psychology/spaced-repetition/1985-pirolli.pdf) or have [an older habit to hold back](https://stanford.edu/%7Ejlmcc/papers/CohenDunbarMcC90.pdf), but much less than at first. The model rounds that to nothing. An exception that has to be worked out isn't a limit. It takes steps, and they count.
- **A rule and its exception.** Nothing makes the exception win by itself. When two rules fit the same place, the learner may use either, so some skill has to teach where the rule doesn't hold. It can be the skill that is learned second or a later one. This is proved for [*je vais* and *je tue*](../../../examples/beginner-french/Skills.lean): with the regular rule and the forms of *aller*, the learner can still go wrong, and with the limit both come out right. Without limits, a program that always solves a problem by the [model below](#paper-and-mind) still does (`ends_of_over`).
- **The same rules take the same work.** If two DAGs teach the same rules and limits, then with everything mastered each way of doing a question takes the same work in both (`busys_same`). So splitting a skill differently or changing the order adds no work.
- **Knowing more can leave a skill as it was.** Suppose that each rule that the learner knows in addition looks for a mark that never comes up in a problem. Then the learner gets the problem right exactly when they did without those rules, and thinks about the same at every step ([`right_more` and `busys_more`](../../../src/lean/Carrying.lean)). So what is proved in a small DAG can carry over to a larger one. Extra limits aren't covered. In [Grade 4 arithmetic](../../../examples/grade4-arithmetic/Together.lean), this proves that a learner who knows column addition, column subtraction and multiplying by one digit gets every subtraction and every such multiplication right.
- **A skill can be used inside a longer calculation as it is.** This holds if its rules go by marks of their own and don't look or write beyond the squares of their calculation. In [Grade 4 arithmetic](../../../examples/grade4-arithmetic/Dividing.lean), column subtraction is used this way in long division, and every division comes out right, for numbers of any length. The long division still needs its own proof, about 2,000 lines, because it has to say what the page looks like at every point ([`Settling.lean`](../../../src/lean/Settling.lean)). This covers problems where every way of working ends with the same page.
- **Tasks made of several calculations need a proof about their numbers only.** For the [greatest common divisor and the least common multiple](../../../examples/grade4-arithmetic/Multiples.lean), the learner writes the calculations one below the other, each with a note that says what to do next. One proof covers every task that is written this way ([`rules_right` and `rules_goes`](../../../examples/grade4-arithmetic/Following.lean)): the learner always gets to the same finished page, in whatever order the squares are filled. A new task then takes a list of what to do after each note, and a proof that the numbers lead to the answer ([`Does.step`](../../../examples/grade4-arithmetic/Doing.lean)). This layout is tentative, and it has limits:
  - The steps can only be additions, subtractions and comparisons.
  - A task can't yet use another such task as a step. So lowest terms can't use the greatest common divisor as it was learned.
  - A question has at most seven numbers, and the answer always has the same number of parts. That doesn't fit listing factors or evaluating expressions.
  - Going on to the next calculation takes a look over up to 18 squares, most of them blank, with no mark to aim for.
- **A new skill has to be checked against the earlier ones.** The first rules for long division copied what was left whenever a digit stood below a subtraction. A learner who knew them would have started copying in a plain subtraction. The rules now go by a mark that only a division has. With them, a learner who knows how to add, subtract, multiply by one digit, divide, and find greatest common divisors and least common multiples gets every one of these problems right ([Everything.lean](../../../examples/grade4-arithmetic/Everything.lean)). It takes one check for each earlier skill: every new rule looks for a mark that never comes up there. The earlier rules are checked on the new problems in the same way. A few of them go by marks that do come up there, but never in the place where the rule looks. Long division can't yet be used inside a longer calculation, because its rules look up along a column that has to be free above it.

Known limits:

- **What a limit can say.** It looks only at the page, not at marks in mind, and it is about one rule. Dropping a method that can start in several ways takes a limit for each.
- **Some choices are missed.** The same mark in one of several squares counts as one option, even if the learner has to choose the square. Two options also don't count as rivals if all they share is a mark in mind that one of them uses up, if only a limit looks at the square that is written on, or if one of them checks that there is no next mark in a row where the other writes.
- **A limit can't be taken back.** Later skills can't use the rule again where it was stopped. An exception to an exception needs a new rule of its own.
- **The same thing may be recognized twice.** After the rule for -er, a learner recognizes *aller* once for the limit and once more to know which verb it is. A real learner probably recognizes it once.

## What it takes to learn a DAG

This is a draft, and it can change. It is written in Lean in [Better.lean](../../../src/lean/Better.lean).

1. While learning a skill, the learner uses its rules and those of the skills before it, on any page at all, where someone else can also fill in marks along the way. The learner can let go of marks in mind for them.
2. Using a new rule takes 1 for each square that the learner looks at or mark that they recall, and 1 for the mark that the rule leaves.
3. If another new rule left a mark that they go by, the looks of that rule count too, because the learner has only just worked that mark out. They go by a mark if they look for it, start at it, or get to a square by it, as in "the next mark in this row". A mark that was printed or comes from a mastered rule takes only the look (`Entry.Takes`).
4. The load of a rule is the most that using it can take.
5. The effort of a DAG is the sum of this over all its new rules, and its load is the highest of them. A rule counts once in each skill that teaches it, unless a skill before that one teaches it too. The least effort is the same sum when no new rule goes by the mark of another.
6. One DAG is better than another for the same tasks if it is no worse in the least, the effort, the load, and the load and work in any problem of the tasks once everything is mastered, and is better in something (`Better`).

Limits, such as "not where this is seen as well", are learned like rules. A limit takes what a rule for that case would: 1 for each thing that the limited rule or the limit looks at, and 1 for holding back (`Entry.case`). So dropping a rule for good takes as much as learning it. While a rule is learned, a limit on it that was taught earlier is no help, because the learner didn't know the rule then. Until the rule has been learned, teaching the limit again counts as something new (`usable`).

The two DAGs can use different notations.

**No page is picked.** A limit such as "this rule never takes more than 11" has to hold on every page and for every way of working on it, whatever someone else fills in. The rules alone give such a number: for each mark that a rule goes by, add the longest cue of another new rule that can leave it (`takes_most`). It can be too high. Then a proof has to look closer, but the comparison doesn't change.

Properties proved for every DAG, chosen because an author would be misled without them:

- **Nothing that an author declares changes the result.** What a skill takes depends only on its rules and limits and on those of the skills before it (`learning_local`), and not on the order in which they are listed (`Within.same`).
- **Splitting a skill in two never makes anything in it harder to learn** (`Within.split`), as long as the first part has all the limits that the second would have added, and no limit comes before its rule. It takes less when the second part builds on the first (`Within.builds`).
- **The same rules take the same work** and have the same load in every problem (`work_same`, `doing_same`).
- **An exception taught before its rule doesn't make the rule easier to learn** (`Within.early`).
- **Improvements add up** (`Better.trans`), and no DAG is better than itself (`Better.irrefl`).

**Digit sums before column addition is better than both as one skill**, for numbers of any length ([`sumsFirst_better`](../../../examples/grade4-arithmetic/SumsFirst.lean)). The rules are those that can be used together with [subtracting, multiplying and dividing](../../../examples/grade4-arithmetic/Together.lean), where the learner first sees that this is an addition and which digits are to be added. In 47 + 38, whoever learns everything at once comes to the tens having only just worked out both the sum 7 and the carried 1. Writing the 8 then takes 16. With the sums mastered, it never takes more than 11 on any page. Nothing else takes more, and the least effort and the work are the same.

**False rules and then what not to do don't look cheaper than facts that each need only one look**, such as the noun. Suppose that a learner is taught to write *le* in front of any noun, then to write *la* in front of any noun, and then for each noun which of the two not to write. For twelve nouns this takes 54 at the least, and learning each noun with its article takes 36. "*Le* with everything" and a few exceptions still take much less than the facts: 15 with one exception ([LimitExamples.lean](../../../src/lean/Controls/LimitExamples.lean)).

[`split_better`](../../../src/lean/Splitting.lean) gives the general reason. Teaching something in two parts is better than teaching it as one skill if something in the second part takes more while the first part is still new than it ever does afterwards.

Known limits:

- **It rewards separating skills, not the edge between them.** Learning to work in columns before the sums ties with learning the sums first (`order_ties`), because the learner can practice columns while someone else writes in the sums. So it is also better than learning both as one skill. The two skills without any edge do as well too, if a last skill that teaches nothing comes after both. In general, without limits, what comes before a skill makes no difference to what the skill takes, unless the skill would otherwise have to teach some of it itself (`Within.alone`). So the author has to choose the order of such skills for other reasons.
- **Cutting skills finer never costs anything.** Unrelated things can also be taught in one skill at no cost. How many skills there are and how large they get is for the author to limit.
- **Unusual pages count.** A digit in an answer can be added to a third number below it, so while everything is new, the rule that wrote the digit counts towards the digit sum, even if no question in the tasks looks like that. Someone else can also fill in a mark at a bad moment, so that two rules meet that are meant for different cases. A rule can escape this by also checking that a square on its way is blank. That adds no look and can rule out the hardest pages, so the rule looks easier. The author has to justify such a condition. For the same reason, a general rule for copying any mark can take more than ten rules that each copy one digit.
- **False rules can still pay when a fact needs more looks than the limit that replaces it.** *Le*, *la*, *un* or *une* depends on the noun and on whether it is definite. The facts are "definite, *table*: *la*" and "indefinite, *table*: *une*". A learner who was taught to write any of the four can learn "not *le* with *table*" and "not *un* with *table*" instead. Each of these is one look less, because it holds whether the noun is definite or not. The false rules and what goes with them take about 100, so this pays with more than 50 nouns. For 100 nouns it takes 700, and the facts take 800, with the same load and work. An author who starts from the facts is then told that the false rules are better. The same happens with two answers if every fact also has to look at a sign that says what to do, and the more things an answer depends on, the more it pays. Noting the gender first and then writing the article takes only 320, but it is one step more for each noun, so neither it nor the false rules are better than the other.
- **Finding the right place on a page is free.** A rule can start at any mark, and nothing counts how the learner gets there. "Where the word in the list is the one at the top, copy its translation" takes the same for a list of 5 words and for one of 60. So a method for finding the place, such as using alphabetical order, looks like wasted effort.
- **One rule back.** Only the rule that left a mark counts, not the rules before it. If a rule copies each mark to another place in between, the rule before it isn't seen. If the copying is mastered, nothing is seen. The copying adds work.
- **What a mark packs together.** A mark counts 1, whatever it stands for. An author could write a whole word or result as one mark, or [put facts into the notation](writing-tasks.md). The author has to justify that the learner takes in and writes each mark as one piece.
- **Choices and marks in mind while learning.** What a new rule takes doesn't include the options that the learner decides against, or marks that they only keep in mind. Two new rules that are easy to confuse count no more than two that aren't. Both count only later, with everything mastered.
- **Small differences.** A difference of a few points between DAGs with different rules says little about real learners, but the comparison counts it.
- **How well something is learned** isn't measured, and neither is help with memorizing or understanding.

## What a DAG says

The author chooses the skills, as the [charter](../charter.md) says. So a skill has no fixed job, such as "adding numbers", that it is supposed to do in full. It is only the particular things that it contributes, and several different skills can add. Whatever one skill leaves out, other skills have to cover if a [task](#when-a-dag-covers-its-tasks) needs it, and the effort of learning those skills counts too.

A DAG says what each skill contributes and which skills come before which. Each skill has a program, made of what it and everything before it in the DAG contribute, and nothing else. Learning a skill therefore changes the program that the learner runs. Skills never refer to, call or contain each other, so a skill can be added without changing any other. [DAGs in Lean](../../../src/lean/Programs.lean)

For example, long division comes before testing whether one number divides another. A digit-sum test for 3 can be added as another skill, with an edge to testing divisibility. No other skill changes, but the program of testing divisibility now contains the digit-sum test as well. [Divisibility](../../../examples/grade4-arithmetic/Divisibility.lean)

## When a DAG covers its tasks

For each task, a DAG names one of its skills as the anchor, the skill that the task is about. A DAG covers its tasks when the program of each task's anchor solves the task, and the task is still solved with every skill in the DAG mastered. Solving it means that the work ends and every problem gets a right answer, whatever the learner chooses along the way. The skills before the anchor do not have to solve anything. They may be heuristics that sometimes fail or get only part of the way. Lean calls such a DAG `Valid` for the questions that it asks. That alone doesn't say that the questions are the tasks. A DAG `Covers` given tasks when it is valid and also asks them in [its notation](writing-tasks.md), where only an accepted answer counts as right.

Covering the tasks does not make a DAG good. These DAGs for adding numbers of any length are all proved to cover addition: digit sums before the rest of column addition, the same two skills in the opposite order, all of it as one skill, and a method that adds both digits and the carry in one go. [Column addition](../../../examples/grade4-arithmetic/ColumnAddition.lean)

In general nothing decides whether a program solves a task, because there are infinitely many problems. It has to be proved.

With the model below, a prerequisite can break a DAG, because it enters the program of every later skill. If its cues come up where it does not belong, it can give wrong answers.

## Paper and mind

The model of computation is supplied to the DAG layer, which does not say how a program works. The one used here is a page and a mental workspace. What a skill means follows from it, as the end of this section says. [Paper and mind](../../../src/lean/Machine.lean) · [Connection to DAGs](../../../src/lean/Learner.lean)

A skill contributes steps of the form "in this situation, do this". The situation is the step's cue: marks and blanks that the learner [finds by going from square to square](#what-the-learner-thinks-about-at-a-step), and marks held in mind. A step writes one mark or takes one mark into mind. Marks are never erased, so the page only fills up. No step says what comes next. The learner may take any step whose cue is there, and the work is over when no step fits.

**Attention** is what it takes to do one problem with the skills that a program contains. Taking a step costs one for what it does, one for each mark held in mind, and one for each other option that it rules out. A step that is not yet automatic also costs one for each look. The attention of a problem is the sum over the work, averaged over the learner's choices as if every option were equally likely. For one problem on which the work is sure to end, it can be calculated. Whether and how the effort of learning a skill follows from attention is part of the open question above.

Options that stay open cost nothing here, because the learner loses nothing by taking one of them first. They aren't free, though: each counts later, when the learner takes it or when another move rules it out. An option that is ruled out had to be weighed. When twenty skills can each start on the same question and rule each other out, the first step costs nineteen more than with one of them. Cues that tell them apart remove that cost and are themselves something to learn. [Small examples](../../../src/lean/Controls/AttentionExamples.lean)

**What a skill means is what its steps do.** That follows from the definition, so an author doesn't have to state it. An author who wants a more natural description, such as "the marks in the answer row are the digits of the sum", can state it and prove that the steps do exactly that. No comparison of DAGs needs this. A skill isn't right or wrong by itself. "Write 3 under everything" is a skill too, but a DAG that contains it may fail to cover its tasks.

## Modeling choices

These are decisions about how to model mastery DAGs. The project's goal does not require them. The tentative ones may turn out to be wrong, and nothing should be rejected only for departing from them.

- **An anchor for each task (tentative).** An anchor only serves to say whether the DAG covers the task. Skills that would solve a task only together do not count unless some skill comes after all of them. This is stricter than the charter, which only asks that the skills cover every task between them. Whether a set of unconnected skills that add up to a whole is really worse is an open question. Practicing parts long before they are seen to belong together may be good teaching.
- **What is mastered when a task is done (tentative).** Every skill in the DAG. Teaching several ways to do the same task can help, but many of them may interfere with each other.
- **What a DAG must solve.** A DAG that covers its tasks solves all of them. A single skill may fail to produce an answer, or make only partial progress, and still be a valid skill and a valid prerequisite.
- **Whatever the learner chooses (tentative).** A task counts as solved only if every way of doing the work ends with a right answer. A weaker rule, such as ending with a right answer sooner or later, may also be reasonable.
- **The model of computation (tentative).** Its [state](#paper-and-mind) mimics pen and paper together with a mental workspace. Steps apply wherever their cues are there, in any order, much as in a propagator system. A skill is not, in general, a deterministic algorithm or a list of instructions carried out in a fixed order.
- **Independence from that model.** What a DAG and a prerequisite are means the same for a model of computation that has no notion of steps. The model supplies what a skill can contribute and when a program solves a problem.
- **A step does one thing.** It writes one mark or takes one into mind. Without this, a step could be split or joined and the attention would change with no change in the work.
- **Choosing between methods (tentative).** A learner who knows several methods is equally likely to use any of them, until a [limit](#what-the-learner-thinks-about-at-a-step) rules one out. This assumes that nothing tells the learner which one is better. If a mark on the page shows it, going by it is something to learn, and a skill can teach it as a limit. Taking the quickest way in each question instead rewards luck: someone who looks for a mark in a row of ten needs 5.5 looks on average from either end, but only 3 if they always happen to start at the nearer end. A fixed order of preference avoids that, but nobody teaches it, and learning it isn't counted. With a limit, stopping an old method is something that a skill teaches and that costs effort.
- **What counts as attention (tentative).** One for each thing attended to, with equal weights. The weights are the simplest choice.
- **Cues.** Many alternatives at the same point cost attention. More specific cues leave fewer alternatives, but give more to learn. So there are many reasonable choices, each better in one way and worse in the other, and no single best one. A cue can include that work on a question has begun, or that a place is still blank.
- **Choices that nothing distinguishes (tentative).** Remembering one of eight marks with no cue takes less attention as three arbitrary either-or choices, with more to learn. Mnemonics help in a similar way, so this is not ruled out, but it is unclear whether it is the same thing.
- **Chunks (tentative).** A chunk is a mark that stands for several others, such as one mark for the shared start of five phone numbers. Learning the shared start once leaves less to learn than learning it five times, and each use costs one more mark. A chunk pays only when its structure is reused. There is no separate kind of thing for it in the model.
- **No limits.** The core has no limit on the size of a step, on what can be held in mind or on attention. Limits can be stated separately as preferences.
- **Tiny skills.** A skill has no minimum size, so a DAG cut into very small skills may look good on a measure of effort or load. The number of skills and the depth show how finely it is cut, and someone who prefers fewer, larger skills can compare DAGs on those.
- **Recall.** Recalling that 7 times 8 is 56 works like the rest of what a skill contributes: a cue, and what to write when it appears. Knowing a multiplication table is knowing many of these. How they are arranged in a table is not part of the model.

## Who chooses and stops?

Suppose that a learner has mastered adding one. An author who says how often to repeat it can supply the answer to every addition, even if every step counts as effort. So choosing, continuing and stopping belong to the skill, and a guarantee that holds whatever the learner chooses needs every choice left open to be safe. [Choice and composition](../responses/ink-choice-and-composition.md)

In a paper example, a routine takes $n ≥ 1$ steps in a fixed order. Even the ability to run the whole routine automatically leaves all $2^{n-1}$ patterns of restarting it from the middle possible. So how hard a routine is before it is learned, and how easy it is once mastered, do not settle how much a learner saves on a second routine that begins or ends the same way. [Decomposition and transfer](../responses/ink-compound-mastery.md)
