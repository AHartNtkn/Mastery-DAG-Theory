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

How to measure the effort of learning a skill, and how to prove that an edge is beneficial, are [open questions](../questions.md#preparation-and-comparison) with a [draft answer](#what-it-takes-to-learn-a-dag). The points below guide both. They are meant in their ordinary sense, and none of them is a definition.

- **Authors prove, they don't declare.** An author who says what a skill is good for, or that an edge helps, has to prove it. For an edge from A to B, the author proves that learning A first can reduce the effort of learning B. This is a weak requirement, because A does not have to help on every problem.
- **A skill's problems come from the skill itself.** A simple way to get them is to take the problems that the skill solves together with everything before it. A skill that handles only easy problems is then an easy skill that does less. Nothing is wrong with that, and there is nothing to guard against.
- **The comparison should be simple, like a dominance measure.** It should not rest on a few chosen test problems, and help that shows up only on harder problems counts. It has to allow for what a new heuristic costs, because the learner now sometimes has to ask whether to use it. That cost is constant, and there are standard ways to weigh it.
- **Slow methods take more effort**, because they take more steps. It can still be better to learn a slow, easy method first and a faster, more complex one later.
- **Getting stuck is not easy learning.** In principle, getting stuck before a right answer counts as infinite effort.
- **Unrelated prerequisites must not win by letting new, unrelated problems be solved.** Ideally a prerequisite solves no more than the skill that it leads to. When it does, that points to an undiscovered smaller skill that both share.
- **What is said about prerequisites has to be true of real learning.** If it is plainly false of real students, it is the wrong description.

Counting how much a skill contains cannot measure the effort of learning it by itself. The count is the same whatever comes before the skill, so a DAG with no edges would tie with the same skills in a good order. The [draft below](#what-it-takes-to-learn-a-dag) counts what is still new when the skill is learned. So an edge helps there if it puts something before a skill that teaches a part of it. That is the first of these readings:

**What stays the same when an edge is judged?** An edge from A to B helps when learning A first can reduce the effort of learning B. This can be read in more than one way.

- **The same skill B, learned with and without A.** B contains the same steps either way. What can differ is how hard they are to learn, and what the learner can do with them.
- **The same ability, reached with and without A.** Without A, the learner needs another skill that also does A's part, so two different skills are compared. An example is column addition that uses digit sums learned before, against column addition that has its own digit sums built in.
- **B learned after A, against both learned together.** The same two skills are learned either way.

A gain found under one reading may not be a gain under another.

### Tricks that a measure has to withstand

None of these makes learning easier, so none of them may make a DAG look better. Some of them got past measures that were tried.

- **Practice on nearly finished pages.** If effort is measured on the problems that a skill is practiced on, short or easy ones make any skill look cheap.
- **Facts hidden in places.** Someone who knows that 7 and 8 make 15 looks at two numbers. "See 8, write 15 in the 7th place of a list" looks at one, although it is the same fact. The learner then writes out whole lists, which takes far more work.
- **A check that is always true.** "Only if this square is blank" can rule out the hardest pages. A measure that goes by the hardest page then falls, although the learner has one more thing to learn.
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
- **Tasks made of several calculations need a proof about their numbers only.** For [20 of the 22 Grade 4 tasks](../../../examples/grade4-arithmetic/Phases.lean), from long multiplication to evaluating expressions, the learner writes the calculations one below the other, each with a note that says what to do next. One proof covers every task that is written this way ([`rules_right` and `rules_goes`](../../../examples/grade4-arithmetic/Following.lean)): the learner always gets to the same finished page, in whatever order the squares are filled. A new task then takes a list of what to do after each note, and a proof that the numbers lead to the answer ([`Does.step`](../../../examples/grade4-arithmetic/Doing.lean)). This layout is tentative, and it has limits:
  - The question, the results that are needed again later and the answer have at most 15 rows together, and each calculation has at most seven numbers. What can be longer goes in a line of text beside them, such as a list of factors, or an expression that is written again after each operation. The learner reads that line only from left to right, and writes only at its end.
  - A step that several tasks use has to know where to go back to. The learner writes down a number for that, and the rules at the end of the step go by it. So a new task that uses the step adds a rule to it, but the proof about the step stays the same. That number has one digit, so a step can go on in at most ten ways. Division already uses all ten.
  - Going on to the next calculation takes a look over up to 34 squares, many of them blank, with no mark to aim for.
  - It takes far more paper than ordinary work. Every calculation gets 18 rows and a copy of the numbers that are needed later, and in the line of text each digit that is read or copied takes one or two calculations of its own. Working out 2 + 3 × (6 − 4) fills about 1,850 rows, and listing the factors of 12 about 3,600.
- **A whole curriculum can be proved to cover its tasks.** The [Grade 4 DAG](../../../examples/grade4-arithmetic/DAG.md) has 32 skills with about 7,500 different rules. Each skill is written in full, with the parts that it shares with skills before it. All 22 tasks come out right, each with its skill alone, and also with everything mastered ([`skill_enough`](../../../examples/grade4-arithmetic/Covering.lean), [`grade4_covers`](../../../examples/grade4-arithmetic/Covering.lean)). The proof about a task names the skills whose rules it uses, and holds whatever else is known, as long as the other skills are written in the same way and use the calculations that are already there. So adding such a skill leaves the earlier proofs as they are, and checking everything again takes about a minute. A skill with a new kind of rule still has to be proved to fit with the rest.
- **A shared skill doesn't include what comes after it.** Lowest terms includes division, and has to go on with something else when the division is done. The rule for going on is a part of lowest terms and not of division ([`goes_on_known`](../../../examples/grade4-arithmetic/Covering.lean)). Otherwise the learner of division would be taught to go on with something they don't know.
- **A new skill has to be checked against the earlier ones.** The first rules for long division copied what was left whenever a digit stood below a subtraction. A learner who knew them would have started copying in a plain subtraction. Those rules now go by a mark that only a division has. In the [Grade 4 DAG](../../../examples/grade4-arithmetic/Covering.lean), another way to divide is used, which can be a step of other tasks. For the tasks made of several calculations, the proof above covers all their rules at once, so a new task of that kind doesn't have to be checked against the others. It only needs notes of its own. Column addition and column subtraction are also asked on pages of their own, and there one check is enough: every other rule looks for a mark that never comes up.

Known limits:

- **What a limit can say.** It looks only at the page, not at marks in mind, and it is about one rule. Dropping a method that can start in several ways takes a limit for each.
- **Some choices are missed.** The same mark in one of several squares counts as one option, even if the learner has to choose the square. Two options also don't count as rivals if all they share is a mark in mind that one of them uses up, if only a limit looks at the square that is written on, or if one of them checks that there is no next mark in a row where the other writes.
- **A limit can't be taken back.** Later skills can't use the rule again where it was stopped. An exception to an exception needs a new rule of its own.
- **The same thing may be recognized twice.** After the rule for -er, a learner recognizes *aller* once for the limit and once more to know which verb it is. A real learner probably recognizes it once.

## What it takes to learn a DAG

This is a draft, and it can change. Everything new in a skill counts once, and it counts for more the more else is new in the same skill. It is written in Lean in [Better.lean](../../../src/lean/Better.lean).

A rule or limit is *new* in a skill if nothing before the skill teaches it.

1. **Using something new takes its time × its load.** Its time is 1 for each square that the learner looks at or mark that they recall, and 1 more for the mark that it leaves. Its load is 1, and 1 more for each mark that the learner goes by, on the page or recalled. They go by a mark if they look for it, start at it, or get to a square by it, as in "the next mark in this row".
2. **Finding something new takes 1 for each other new thing in the same skill.** What is mastered comes to mind by itself when its cue is there. What is new doesn't, so the learner has to tell which of the new things applies.
3. **The effort of a DAG** is the sum of both over everything new in its skills.
4. **The load of a DAG while learning** is the highest load of anything new in it.
5. **One DAG is better than another** for the same tasks if it is no worse in any of these, and better in something: the effort, the load while learning, and the load and the work in any problem of the tasks once everything is mastered (`Better`). The two DAGs can use different notations.

For example, "7 over 8, with a note that they are to be added: write 15" looks at five squares and goes by three marks. Using it takes 6 × 4 = 24. In a skill with 100 new sums, finding it takes 99. If the 89 other rules of column addition are new too, it takes 188.

**A skill is meant in full.** Column addition contains all the digit sums, also when another skill teaches them first. What was taught first is only no longer new. So an author should write out everything that a skill needs. If column addition is written without its sums, no edge shows any benefit, and a forgotten edge costs nothing.

**Limits** such as "not where this is seen as well" are learned like rules. A limit takes what a rule for that case would (`Entry.case`), so dropping a rule for good takes as much as learning it.

**Finding could take another amount.** That it takes exactly 1 for each other new thing is a choice. It could also grow more slowly in a large skill. So a DAG is no worse in effort than another only if it takes no more for every amount that is 0 when nothing else is new and never falls when more is new (`Finding`). It is better in effort if it also takes less for at least one of them. The numbers on this page use 1.

**Marks held in mind are left out on purpose.** How much a method holds in mind is the space that it needs when it is carried out, like a second sheet of paper. It counts there: each held mark adds 1 to [every step](#what-the-learner-thinks-about-at-a-step) while it is held, and so to the work and to the load while doing a task. Recalling a mark is part of using a rule, so it counts here too. Someone who moves notes from the page into the head can make a method easier to learn, because recalling a mark takes one look and finding it on the page can take many. [The tasks then take more work](#what-is-proved).

### What is proved

These hold for every DAG and for every amount that finding may take, unless the point says otherwise.

- **Only the rules and limits that are written in the skills count.** What a skill takes depends on its own and on those of the skills before it (`learning_local`), and not on the order in which they are listed or how often (`skill_same`). No problems come into it, and no claim by the author about what a skill is good for.
- **Mastering something first never makes a skill take more** (`edge_no_worse`). It makes the skill take less exactly if it teaches a part of the skill that nothing else before it teaches (`edge_helps`).
- **So an edge helps exactly in that case.** Take the same skills with more edges. That is better exactly if some skill contains something that is now taught before it and wasn't before ([`edges_better`](../../../src/lean/Splitting.lean)).
- **Teaching a skill in two parts never takes more effort and never has a higher load** (`effort_split`, `load_split`). With 1 for each other new thing, it takes less if there is something new in both parts (`effort_builds`).
- **A part goes before the whole.** If everything in A is also in B, then a DAG that teaches A and then B is better than one that teaches B and then A, and better than B alone, as long as there is something new in both A and the rest of B (`part_first`, `split_better`). If A and B share nothing, their order makes no difference (`turn_around`). This is about DAGs with only these skills.
- **Fewer and easier things take less.** A skill takes no more than another if each new thing in it can be matched with a different one in the other that takes at least as much to use and has at least the same load (`skill_fewer`). So replacing ten copying rules by one general rule never costs more, if it looks at no more and goes by no more marks.
- **Making a rule check another square never pays** (`skill_checking`). Checking that a square is blank changes nothing if the learner goes through that square anyway (`skill_blank`).
- **An exception taught before its rule doesn't make the rule easier** (`skill_alone`).
- **The same rules take the same work** and have the same load in every problem (`work_same`, `doing_same`).
- **Improvements add up** (`Better.trans`), and no DAG is better than itself (`Better.irrefl`).

These are only argued:

- **Moving notes into the head is at best a tradeoff.** Holding a note where it could be written adds at least 1 to the work of any task that uses it, if the steps and the options stay the same. This protects nothing in a skill that no task uses.
- **Finding should count towards effort and not towards load.** The learner thinks about the new things one after another. If every other new thing counted towards the load, the load would be the size of the largest skill, about 1,700 in [Grade 4 arithmetic](../../../examples/grade4-arithmetic/DAG.md) (counted by a program), and nobody has that much in mind at once.

**Digit sums before column addition** is better than column addition alone, than teaching the sums afterwards, and than teaching both with no edge between them. This is proved for numbers of any length ([`better_alone`, `better_last` and `better_edge`](../../../examples/grade4-arithmetic/SumsFirst.lean)). The rules are those that can be used together with [subtracting, multiplying and dividing](../../../examples/grade4-arithmetic/Together.lean), where the learner first sees that this is an addition and which digits are to be added. The work is the same in all four, and the load while learning is 4.

| DAG | Learning effort |
| --- | --- |
| Digit sums, then column addition | 21,685 |
| Column addition alone | 39,485 |
| Column addition, then digit sums | 39,485 |
| Both, with no edge | 51,785 |

Teaching the other 89 rules first, without any sums, and then column addition also takes 21,685. Those rules are a part of column addition too, so the author has to choose between the two for other reasons.

### Why this replaced the earlier count

Before, a new rule counted for more only if another new rule of the same skill could leave a mark that it goes by. That went wrong in two ways:

- **One giant skill of unrelated things cost nothing extra.** Reading notes, finding the keys and clapping rhythms don't lead to each other, so teaching all of it as one skill tied with teaching three. An author who relied on that got no warning. Now three skills of twenty signs each take 1,500, and one skill of all sixty takes 3,900 ([LearningExamples.lean](../../../src/lean/Controls/LearningExamples.lean)).
- **Rules that never meet counted towards each other.** So the worse of two groupings could be called better, and replacing many narrow rules by a few general ones could be refused. To count only rules that do meet, somebody would have to say which pages can come up.

What was lost with it:

- **It doesn't see one new thing resting on another.** In 47 + 38, someone who learns everything at once has only just worked out the 7 when they write the 8. The earlier count saw this. Now the sum and the rule for the 8 count towards each other only as any two new things do.
- **It can't tell a sensible cut from a random one.** The digit sums and the rest are 100 and 89 rules. If column addition comes after any other 100 of its rules, that takes the same effort. The earlier count preferred the sums.
- **It isn't tied to real pages.** For the earlier count, it was proved that nothing new ever takes more on a page than its number.

### Known flaws

- **False rules can pay whenever a fact goes by more than the limit that replaces it.** *Le*, *la*, *un* or *une* depends on the noun and on whether it is definite. The facts are "definite, *table*: *la*" and "indefinite, *table*: *une*". An author can instead teach the learner to write any of the four with everything, and then "not *le* with *table*" and "not *un* with *table*". Each of these goes by the noun alone, so it takes less than a fact. In truth all four articles come to mind at every noun, and the learner has to hold back three of them. Nothing counts that.
  - *How much it pays.* If each fact and each limit is a skill of its own, the facts for 100 nouns take 2,400 and the false rules with their limits 1,416, and this pays with more than 18 nouns. It pays more if a fact has more to look at. With a second sign and eight words, it is 8,000 against 3,216. A sign that is further from the noun also makes only the facts take more ([LimitExamples.lean](../../../src/lean/Controls/LimitExamples.lean)). So an author who cuts skills this small is told that the false rules are better.
  - *When it doesn't pay.* In larger skills it pays less, because there are more limits than facts: all in one skill, the facts take 42,200 and the false rules 55,008. If each fact goes by the noun alone, it never pays: for twelve nouns with *le* or *la*, the facts take 72 and the false rules 108.
  - *A repair that was turned down.* A limit could count the rule that it holds back as one more thing, in its time and in its load. Then "not *le* with *table*" takes 12 and not 6, and the facts above take less than the false rules. But if the sign is two squares away from the noun, or there are two signs, the false rules take less effort again. And honest teaching looks worse: "*le* with everything" and its exceptions would have a load of 3, and the plain facts 2, so such a rule would no longer be better by itself. A real repair would have to say what several options at the same place cost while they are being learned, for rules and limits alike.
- **An edge can be made to look beneficial.** An author can write rules of A into B that B has no use for. If A comes first, that costs nothing, and the edge then helps, because without it B would teach those rules too. The DAG as a whole doesn't look any better than without those rules, but the edge does. So an edge only counts as beneficial if the author can justify that B really contains what it shares with A.
- **An earlier skill never gets in the way.** A real habit can make a new method harder to learn. Here, what is mastered can only help, so an edge that is not needed never counts against a DAG.
- **The smallest skills always do best.** Cutting a skill finer never costs anything, wherever it is cut. How many skills there are and how large they get is for the author to limit.
- **Related and unrelated things count the same.** Two new rules that are easy to confuse count no more than two that aren't. Teaching a part together with something that has nothing to do with it costs no more than teaching it with something that belongs to it.
- **An edge between skills that share nothing shows no benefit.** If knowing 7 + 8 = 15 helps to find 15 − 8, the DAG only shows it if something that both use is written out.
- **The load is often the same for good and bad groupings.** It is 4 in every DAG for addition above. It says how much the hardest new thing asks for, and not how much is new at once. That shows only in the effort.
- **Facts can be hidden in places, or in made-up marks for progress.** These [tricks](#tricks-that-a-measure-has-to-withstand) can still look easier to learn. Only the extra work counts against them, so in a skill that no task uses, nothing does.
- **Finding the right place on a page is free.** A rule can start at any mark, and nothing counts how the learner gets there. "Where the word in the list is the one at the top, copy its translation" takes the same for a list of 5 words and for one of 60. So a method for finding the place, such as using alphabetical order, looks like wasted effort.
- **What a mark packs together.** A mark counts 1, whatever it stands for. An author could write a whole word or result as one mark, or [put facts into the notation](writing-tasks.md). The author has to justify that the learner takes in and writes each mark as one piece.
- **Small differences.** A difference of a few points between DAGs with different rules says little about real learners, but the comparison counts it.
- **How well something is learned** isn't measured, and neither are forgetting, help with memorizing, or understanding.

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
