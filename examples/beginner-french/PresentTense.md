# Writing French verbs in the present tense

A small example outside arithmetic, for testing the [tentative definition of effort](../../docs/research/results/dag-comparison.md#a-tentative-definition-of-effort). The task is to write the right form of a verb, given the subject and the infinitive: *nous, parler* gives *parlons*. It covers *être*, *aller*, and the regular verbs in -er whose spelling never changes. [Tasks](Verbs.lean) · [Skills](Skills.lean)

**The main result is that a rule can't be mastered together with an exception to it.** Everything else in the slice works, and mostly agrees with how French is taught.

## The skills

| Skill | What the learner does |
| --- | --- |
| the subject | Keep in mind who the subject is. |
| être | Recognize *être* and know its six forms by heart. |
| regular verbs | See that a verb ends in -er, copy everything before that, and add the ending for the subject. |
| aller | Recognize *aller* and know its six forms by heart. |

Copying is one step for all letters, so the rule works for verbs that the learner has never seen. The subject can't be a skill of its own, as explained [below](#other-findings), so its steps belong to whichever verb is learned first.

## Order and division, without aller

These numbers come from a [simulation](effort.py) that follows the Lean definitions. They are not proved. The practice uses *être* and the short verb *tuer*, and other practice might take less.

| DAG | Effort of each skill, in order | Total |
| --- | --- | --- |
| être, regular verbs | 252, 718 | 970 |
| regular verbs, être | 775, 210 | 985 |
| être, regular verbs with *je, tu, il*, then with *nous, vous, ils* | 252, 311, 183 | 746 |
| être, regular verbs with *nous, vous, ils*, then with *je, tu, il* | 252, 407, 102 | 760 |

The lowest total of the four belongs to the order in [Oak National Academy's Year 7 course](https://www.thenational.academy/teachers/programmes/french-secondary-aqa/units?years=7): *être* first, then verbs with a singular subject, then with a plural one. The table leaves out the maximum cognitive load, which is the other axis for comparing DAGs, so it doesn't settle which DAG is better. Two more cautions apply. Cutting a skill up nearly always lowers these numbers, so the comparison between two orders says more than the gain from cutting. And *être* probably comes first in courses because it is used so often, which the measure doesn't see.

Learning a verb by heart after *être* takes 216 for *tuer* and 312 for *parler*. So the regular rule pays off from about the third or fourth verb, which is sensible.

## The exception

*Aller* ends in -er but isn't regular: *je vais*, not *je alle*. The Oak course teaches it after the regular verbs. Learners often say *je alle* at first, and later the exception wins.

In the Lean model the exception never wins. A step can be taken wherever its cue is there, a skill counts only if every choice ends with a right answer, and marks are never erased. The cue of the regular rule is there in *aller*, so the learner may always start copying the *a*.

- It is proved that no DAG with this rule in it covers *aller*, whatever else it teaches and in whatever order. [`no_exception`](Skills.lean)
- By the same definition, *je vais* can't be practised once the rule is mastered. So learning *aller* after the regular verbs takes infinite effort. This follows from the theorem, but it isn't a separate proof.
- *Nous allons* and *vous allez* do come out right, because there the rule and the exception agree.

The rule can be repaired by building the exception into its cue. A cue can't say "not *aller*". It can only name marks that are there, or a blank. So the learner needs one cue for verbs with *u* before -er, one for *t*, and so on.

| | Cues that say when the rule applies | Effort |
| --- | --- | --- |
| The usual rule | 1 | 718 |
| The rule that rules out *aller* | 100 | 751 for the first cue and the rest of the rule, and 2270 for the other 99 cues |
| Learning *aller* itself | | 228 |

So one exception adds about ten times as much as it takes to learn the exception. 100 is the shortest list found. A much shorter one isn't possible, because a cue that names no letter of the stem fits *aller* as well, so nearly every letter needs a cue. This is an argument, not a proof. A sensible teacher would say that an exception costs about as much as learning the exception.

**This isn't about French.** Any subject has rules with exceptions, and "use a quick test if there is one, otherwise divide" has the same form. Arithmetic hides the problem, because two methods that fit the same question usually give the same answer. In the [divisibility example](../grade4-arithmetic/Divisibility.lean), the digit-sum test and long division do.

## Other findings

- **A skill that does only part of a question can't be learned alone.** Practice has to end in a right answer. Keeping the subject in mind answers nothing, and neither does finding the stem, which teachers do teach separately. Both would be prerequisites for several verbs. As a result *être* and the regular verbs each make the other easier, only because each contains the subject.
- **Whether an edge helps depends on how the author writes the second skill down.** Suppose that the skill for *nous, vous, ils* lists the steps for finding the stem again, although the singular skill already taught them. Then it takes 407 with or without the singular first, because a step that belongs to the skill being learned counts as new even if it was mastered before. If the author leaves those steps out, it takes 183 after the singular.
- **The Lean tools for calculating effort don't cover these steps.** `Exercise.of` and `work_within` need every step that can come up to write a fixed mark. Steps that hold something in mind, or that copy whatever letter they see, don't qualify. The arithmetic examples have neither. The lower limit `Learnable.least` is also weak for a skill with a few general steps. This is why the tables are simulated.

## Choices in this example

- The subject is one mark, and the verb is written letter by letter. A learner who sees *aller* as one unit is modeled by a step that recognizes the word and makes a note over it.
- *Je* is not shortened to *j'*.
- Verbs with spelling changes, such as *manger* and *acheter*, are left out. *Nous mangeons* is another exception to the same rule.
- Any string of letters with a vowel can be the stem of a regular verb, because new verbs in -er keep being made.

`build.sh` checks the Lean files, and `effort.py` prints the numbers.
