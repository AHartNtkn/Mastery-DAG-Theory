# Writing French verbs in the present tense

A small example outside arithmetic, for testing the [tentative definition of effort](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort). The task is to write the right form of a verb, given the subject and the infinitive: *nous, parler* gives *parlons*. It covers *être*, *aller*, and the regular verbs in -er whose spelling never changes. [Tasks](Verbs.lean) · [Skills](Skills.lean)

**A rule and its exception can be learned one after the other, in either order, as long as the learner can recognize the exception at a glance.** If recognizing it takes two steps, the rule can get there first, and then the exception can't be learned after the rule.

## The skills

| Skill | What the learner does |
| --- | --- |
| the subject | Keep in mind who the subject is. |
| regular verbs | See that a verb ends in -er, mark what comes before that as the stem, copy the stem, and add the ending for the subject. |
| aller | Recognize *aller* and know its forms by heart. |

Copying is one step for all letters, so the rule works for verbs that the learner has never seen.

## The exception

*Aller* ends in -er but isn't regular: *je vais*, not *je alle*. The [course of Oak National Academy](https://www.thenational.academy/teachers/programmes/french-secondary-aqa/units?years=7) teaches it after the regular verbs. Learners often say *je alle* at first, and later the exception wins.

The learner notes what kind of verb it is over the ending. "Ends in -er: regular" and "aller" both want to fill that place. The rule fits wherever *aller* does, and not the other way round, so the note says *aller*. For the subject *je*, it is [proved](Skills.lean) that

- the regular rule can be mastered on *tuer*;
- *aller* can be mastered after it, or before it;
- *je tue* still comes out right with both mastered;
- with the regular rule alone, *aller* can't be mastered. The learner writes *je alle*.

| Order | Learning cost | Maximum load |
| --- | --- | --- |
| the rule, then *aller* | 72 + 116 = 188 | 13 |
| *aller*, then the rule | 109 + 72 = 181 | 12 |

These numbers are calculated and not proved. They are for a learner with the best habit for what to do first when several steps fit. For *je*, every order of the kinds of step was tried for the rule and for *aller* after it. *Aller* costs a little more after the rule, because the learner has to rule the rule out. An exception costs about as much as learning a verb by heart, however many regular verbs there are.

**This isn't about French.** Any subject has rules with exceptions, and "use a quick test if there is one, otherwise divide" has the same form.

### An exception that is noticed too late

The exception wins only if the learner can use it at the same moment as the rule. Suppose that the learner notices *aller* only once they have the subject in mind. That is a natural way to learn that only *je, tu, il* and *ils* are irregular. Before the subject is in mind, only the rule fits, so the learner may already have noted "regular". For *je*, it is [proved](Skills.lean) that this version of *aller* can be mastered without the rule (`late_alone`) and can't be mastered after it (`late_fails`). Reading *aller* in two halves fails in the same way: *je alle* can still come out.

An author can avoid this by putting everything that marks the exception into one cue, here the letters and the subject together. Then *nous allons* and *vous allez* come from the rule, and learning *aller* costs 451 instead of 501.

That way out isn't always there. An exception can depend on something that has to be worked out first. Real learners check whether a verb is irregular before they start, and the definitions have no way to say that.

## Order and division, for all six subjects

These numbers come from [a program](effort.py) that follows the Lean definitions, and they are not proved. For *je* and a learner without a habit, it gives the same numbers as Lean. The regular verb is *tuer*, and each skill is mastered on one question for each of its subjects. In every row, all six forms of *être*, *aller* and three regular verbs come out right in the end.

For each skill, the program looks for the habit with the lowest learning cost, by moving one kind of step at a time. It doesn't always find the best habit, so the true costs could be a little lower. The load is the one for the habit that it found.

| Order of the skills | Learning cost | Maximum load |
| --- | --- | --- |
| *être*, regular verbs, *aller* | 480 + 223 + 501 = 1204 | 15 |
| regular verbs, *être*, *aller* | 255 + 437 + 501 = 1193 | 15 |
| *être*, *aller*, regular verbs | 480 + 494 + 223 = 1197 | 14 |
| *être*, regular singular, regular plural, *aller* | 480 + 116 + 77 + 501 = 1174 | 15 |
| *être*, regular plural, regular singular, *aller* | 480 + 186 + 31 + 501 = 1198 | 15 |
| *être* singular, regular singular, regular plural, *être* plural, *aller* singular, *aller* plural | 1142.5 | 15 |
| the same, with *aller* singular second | 1135.5 | 15 |

The sixth row is the order of the Oak course.

- **Dividing the verbs by singular and plural helps, and singular first is better.** The course does both.
- **The measure slightly prefers *aller* before the regular verbs.** The course does the opposite. The whole difference comes from ruling the rule out when *aller* comes second, and it is about half a percent.
- **The measure doesn't put *être* first.** Starting with the regular verbs costs 1193 instead of 1204. Courses probably start with *être* because it is so common, which the measure doesn't count. Here each of the two only helps the other by teaching the learner to keep the subject in mind.
- **The rule is worth learning.** After *être* it costs 223, against 453 to know just *tuer* by heart.
- **A small exception is cheap.** *Nous mangeons* costs 77 after the rule, and the other five forms of *manger* already come out right.

## Choices in this example

- The subject is one mark, and the verb is written letter by letter. A learner who sees *aller* as one unit is modeled by a step that recognizes the word and makes a note over it.
- *Je* is not shortened to *j'*.
- Verbs with spelling changes, such as *manger* and *acheter*, are left out of the tasks.
- Any string of letters with a vowel can be the stem of a regular verb, because new verbs in -er keep being made.

`build.sh` checks the Lean files and prints the numbers for *je* without a habit. `effort.py` prints all the others in about half a minute.
