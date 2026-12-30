# Writing French verbs in the present tense

A small example outside arithmetic. The task is to write the right form of a verb, given the subject and the infinitive: *nous, parler* gives *parlons*. It covers *être*, *aller*, and the regular verbs in -er whose spelling never changes. [Tasks](Verbs.lean) · [Skills](Skills.lean)

**A rule and its exception can be learned one after the other, in either order. Some skill also has to teach that the rule doesn't hold for the exception.** Knowing the forms of the exception by heart isn't enough.

## The skills

| Skill | What the learner does |
| --- | --- |
| the subject | Keep in mind who the subject is. |
| regular verbs | See that a verb ends in -er, mark what comes before that as the stem, copy the stem, and add the ending for the subject. |
| aller | Recognize *aller* and know its forms by heart. |

Copying is one step for all letters, so the rule works for verbs that the learner has never seen.

## The exception

*Aller* ends in -er but isn't regular: *je vais*, not *je alle*. The [course of Oak National Academy](https://www.thenational.academy/teachers/programmes/french-secondary-aqa/units?years=7) teaches it after the regular verbs. Learners often say *je alle* at first, and later the exception wins.

The learner notes what kind of verb it is over the ending. "Ends in -er: regular" and "aller" both want to fill that place, and nothing makes *aller* win by itself. So the skill that is learned second should teach one more thing, a [limit](../../docs/research/results/dag-comparison.md#what-the-learner-thinks-about-at-a-step) on the rule: a verb that ends in -er isn't regular if it is *aller*. For the subject *je*, it is [proved](Skills.lean) that

- the regular rule gives *je tue*, but not *je vais*;
- knowing *aller* by heart gives *je vais*, as long as the learner doesn't know the rule;
- with both, the learner may still write *je alle*;
- with both and the limit, *je vais* and *je tue* come out right.

**This isn't about French.** Any subject has rules with exceptions, and "use a quick test if there is one, otherwise divide" has the same form.

### An exception that is noticed too late

The learner may notice which verb it is only once they have the subject in mind. That is a natural way to learn that only *je, tu, il* and *ils* are irregular. It is no problem as long as the limit doesn't wait for the subject. The learner first sees that the verb isn't regular, and later which forms it has. For *je*, it is [proved](Skills.lean) that this version comes out right after the rule (`late_right`).

A limit can only look at the page. If the exception depends on something that has to be worked out in the head first, the rule can still be used too early. In this example the subject is on the page, so a limit can look at it. If only *je, tu, il* and *ils* are learned as irregular, *nous allons* and *vous allez* come from the rule. It takes four limits instead of one, each with the subject in it.

## Choices in this example

- The subject is one mark, and the verb is written letter by letter. A learner who sees *aller* as one unit is modeled by a step that recognizes the word and makes a note over it.
- *Je* is not shortened to *j'*.
- Verbs with spelling changes, such as *manger* and *acheter*, are left out of the tasks.
- Any string of letters with a vowel can be the stem of a regular verb, because new verbs in -er keep being made.

`make` in the root of the repository checks the Lean files.
