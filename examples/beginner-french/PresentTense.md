# Writing French verbs in the present tense

A small example outside arithmetic, for testing the [tentative definition of effort](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort). The task is to write the right form of a verb, given the subject and the infinitive: *nous, parler* gives *parlons*. It covers *être*, *aller*, and the regular verbs in -er whose spelling never changes. [Tasks](Verbs.lean) · [Skills](Skills.lean)

**The main result is that a rule and its exception can be learned one after the other**, in either order.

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
| the rule, then *aller* | 79.5 + 120 = 199.5 | 14 |
| *aller*, then the rule | 113 + 79.5 = 192.5 | 13 |

These numbers are calculated and not proved. *Aller* costs a little more after the rule, because the learner has to rule the rule out. An exception costs about as much as learning a verb by heart, however many regular verbs there are.

**This isn't about French.** Any subject has rules with exceptions, and "use a quick test if there is one, otherwise divide" has the same form.

## Choices in this example

- The subject is one mark, and the verb is written letter by letter. A learner who sees *aller* as one unit is modeled by a step that recognizes the word and makes a note over it.
- *Je* is not shortened to *j'*.
- Verbs with spelling changes, such as *manger* and *acheter*, are left out. *Nous mangeons* is another exception to the same rule.
- Any string of letters with a vowel can be the stem of a regular verb, because new verbs in -er keep being made.

`build.sh` checks the Lean files and prints the numbers.
