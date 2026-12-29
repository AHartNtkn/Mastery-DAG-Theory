# Writing French verbs in the present tense

A small example outside arithmetic, for testing the [tentative definition of effort](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort). The task is to write the right form of a verb, given the subject and the infinitive: *nous, parler* gives *parlons*. It covers *être*, *aller*, and the regular verbs in -er whose spelling never changes. [Tasks](Verbs.lean) · [Skills](Skills.lean)

**A rule and its exception can be learned one after the other, in either order. The one that is learned second also has to teach that the rule doesn't hold for the exception.** Knowing the forms of the exception by heart isn't enough.

## The skills

| Skill | What the learner does |
| --- | --- |
| the subject | Keep in mind who the subject is. |
| regular verbs | See that a verb ends in -er, mark what comes before that as the stem, copy the stem, and add the ending for the subject. |
| aller | Recognize *aller* and know its forms by heart. |

Copying is one step for all letters, so the rule works for verbs that the learner has never seen.

## The exception

*Aller* ends in -er but isn't regular: *je vais*, not *je alle*. The [course of Oak National Academy](https://www.thenational.academy/teachers/programmes/french-secondary-aqa/units?years=7) teaches it after the regular verbs. Learners often say *je alle* at first, and later the exception wins.

The learner notes what kind of verb it is over the ending. "Ends in -er: regular" and "aller" both want to fill that place, and nothing makes *aller* win by itself. So the skill that is learned second should teach one more thing, a [limit](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort) on the rule: a verb that ends in -er isn't regular if it is *aller*. For the subject *je*, it is [proved](Skills.lean) that

- the regular rule can be mastered on *tuer*;
- *aller* can be mastered after it with the limit, and before it without the limit;
- the rule [helps](../../docs/research/results/dag-comparison.md#a-tentative-test-for-an-edge) with *aller* and its limit, because only a learner who has the rule can practise where it doesn't hold;
- the rule can be mastered after *aller*, with the limit, on *tuer* and *aller*. Without the limit it can't be mastered on *aller*, although it can on *tuer* alone;
- if the two are learned apart, a skill after both can teach the limit;
- *je tue* still comes out right when *aller* is learned after the rule;
- *aller* can't be mastered with the regular rule alone, or after it without the limit. The learner may write *je alle*.

| Order | Learning cost | Maximum load |
| --- | --- | --- |
| the rule, then *aller* with the limit | 35 + 44.5 = 79.5 | 18 |
| *aller*, then the rule with the limit | 39.5 + 40 = 79.5 | 14 |

These numbers are [proved](Skills.lean), with 28 and 33 rounded (`costs`). An exception costs a little more than learning a verb by heart, because the limit has to be learned too, and this doesn't grow with the number of regular verbs. The cost is the same in both orders.

**The load is higher when *aller* comes second, because the learner then recognizes it twice.** They look at the letters once to see that the verb isn't regular, and once more to note which verb it is. The letters of *vais* are new as well. A real learner probably recognizes the word once and draws both conclusions. So this is no reason to change a course.

**This isn't about French.** Any subject has rules with exceptions, and "use a quick test if there is one, otherwise divide" has the same form.

### An exception that is noticed too late

The learner may notice which verb it is only once they have the subject in mind. That is a natural way to learn that only *je, tu, il* and *ils* are irregular. It is no problem as long as the limit doesn't wait for the subject. The learner first sees that the verb isn't regular, and later which forms it has. For *je*, it is [proved](Skills.lean) that this version can be mastered after the rule (`late_masters`). It costs 46 instead of 44.5, with a load of 15 instead of 18.

A limit can only look at the page. If the exception depends on something that has to be worked out in the head first, the rule can still be used too early. In this example the subject is on the page, so a limit can look at it. If only *je, tu, il* and *ils* are learned as irregular, *nous allons* and *vous allez* come from the rule. That costs 160, against 204.5 for all six forms. It saves less than two forms by heart, because it needs four limits instead of one, each with the subject in it.

## Order and division, for all six subjects

These numbers come from [a program](effort.py) that follows the Lean definitions, and they are not proved. For *je*, it gives the same numbers as Lean. The regular verb is *tuer*, and each skill is mastered on one question for each of its subjects. If the rule comes after *aller*, it is mastered on the forms of *aller* that are already known too. In every row, all six forms of *être*, *aller* and three regular verbs come out right in the end.

| Order of the skills | Learning cost | Maximum load |
| --- | --- | --- |
| *être*, regular verbs, *aller* | 192.5 + 128.3 + 204.5 = 525.3 | 20 |
| regular verbs, *être*, *aller* | 140.7 + 183.5 + 204.5 = 528.7 | 20 |
| *être*, *aller*, regular verbs | 192.5 + 199.5 + 133.3 = 525.3 | 16 |
| *être*, regular singular, regular plural, *aller* | 192.5 + 59.4 + 67.8 + 204.5 = 524.1 | 20 |
| *être*, regular plural, regular singular, *aller* | 192.5 + 98.2 + 31.4 + 204.5 = 526.6 | 20 |
| *être* singular, regular singular, regular plural, *être* plural, *aller* singular, *aller* plural | 525.8 | 18 |
| the same, with *aller* singular second | 525.8 | 14 |

The sixth row is the order of the Oak course.

- **The order hardly changes the learning cost.** All seven orders cost between 524 and 529. Each form has to be learned whatever comes before it, and no order makes its cue shorter or saves it from waiting for other steps. For a set of verbs that seems plausible: a learner of French can start almost anywhere. The measure gives no reason to prefer one of these orders for its cost.
- **Dividing the verbs by singular and plural lowers the load.** With *aller* before the regular verbs, it falls from 16 to 14. The course divides them too.
- **The load is lower with *aller* before the regular verbs.** The course does the opposite. The difference comes from [recognizing *aller* twice](#the-exception), so this says little about real learners.
- **The measure doesn't put *être* first for a good reason.** Courses probably start with *être* because it is so common, which the measure doesn't count.
- **The rule is worth learning.** After *être* it costs 128, against 190 to know just *tuer* by heart.
- **A small exception is cheap.** *Nous mangeons* costs 57 after the rule, with three limits, one for each letter of the usual ending *-ons*. The other five forms of *manger* already come out right.

## Choices in this example

- The subject is one mark, and the verb is written letter by letter. A learner who sees *aller* as one unit is modeled by a step that recognizes the word and makes a note over it.
- *Je* is not shortened to *j'*.
- Verbs with spelling changes, such as *manger* and *acheter*, are left out of the tasks.
- Any string of letters with a vowel can be the stem of a regular verb, because new verbs in -er keep being made.

`make` in the root of the repository checks the Lean files, with the numbers for *je* (`costs`). `effort.py` prints all the others in under a minute.
