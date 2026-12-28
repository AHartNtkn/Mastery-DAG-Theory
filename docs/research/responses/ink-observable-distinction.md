# What must a learner tell apart?

*Draft research note.*

A distinction is observable to an actor when a permitted experiment yields a difference the actor can perceive. Guaranteed identification of two cases requires one permitted experiment with disjoint sets of possible observed histories for those cases. The history contains the actor's own actions and available results. Hidden cases are outside that history. A distinction is required when grouping cases leaves no common admissible act or winning continuation. An observable difference can be irrelevant to a task, and a required distinction can be inaccessible. Fix what the environment supplies, what the learner can observe, what the learner must deliver, and when. Semantic truth determines which answers are correct. The interface determines which concrete effects count as delivering them. Designers may choose the internal representation freely, including symbolic expressions. The independently specified terminal obligation determines whether a symbolic expression suffices as a deliverable or whether the learner must use it to produce a further effect. The blind act of handing over the object already in a tray can deliver different objects in different cases. An evaluator with access to the request can likewise credit an unchanged board even when the intended use requires the learner to produce an answer. [Charter](../charter.md) · [Free reader theorem](../../../src/lean/Controls/PaperReadout.lean)

## When one response suffices

At each attainable decision history, including any supplied side information, consider all compatible cases. A response is an act applied to the materials of the case and can produce different outcomes across cases. An unrestricted one-step selector exists exactly when the sets of permitted acts have a common element at every such history. A selector supplies an element by choosing once for that history. Conversely, choose an element from each nonempty intersection. This establishes existence, with execution and cost still to be established. The prime-factor choices for 6, 10, and 15 are {2, 3}, {2, 5}, and {3, 5}. Each pair shares a response and the three together share none. Any pair can be grouped, so there is no unique coarsest sufficient partition. [Advice and common choices](../../../src/lean/Advice.lean)

When each publicly prompted use has a unique response, values with identical response profiles across permitted prompts can be grouped. One threshold question divides the naturals into at most two groups. All threshold questions together distinguish every pair of different natural numbers. A hidden prompt contributes no information to the learner's history.

If a result commits the learner to one answer before later prompts arrive, for every possible returned state there must be an answer to which it commits that satisfies every permitted use on every subsequent run. One prime factor of 6 cannot support both “yes, it is even” and “yes, it is 3.” With several stages, one policy must work from accessible histories. With a finite horizon and perfect recall, reason backward. At each history choose an action that meets the immediate obligation in every compatible case and leaves each possible next history winnable.

## When a cell must be inspected

A cell must be inspected if changing only that cell admits a valid alternative whose acceptable replies share nothing with the original ones. Suppose n ≥ 1 items each have a one-digit price printed at their own site. The learner must use the same yes/no marking convention on every display to indicate in a fresh answer box whether the total is at most the spending limit of 9n − 1. On the all-nines display, changing any one price to an eight reverses the answer. Every price has to be read there, even though the learner need never write the total. A supplied summary flag can change the premise by making the single-cell alternatives invalid. Computing the flag during assessment belongs in the charged work. Single-cell sensitivity is sufficient to force inspection of a given cell. If only 00 and 11 are legal encodings and the answer must report the encoded bit in a separate box, some inspection is necessary even though neither cell can change alone.

## Indexed retrieval

An arbitrary finite history can be legitimate material to record. An abstract output can fold the whole history into one value. Retrieving part of that history from the returned state is a separate capability.

## Which distinctions the comparison needs

Full-domain correctness, joint preparation, and continued use impose different tests. Two skills individually attainable under a study budget may be unavailable together within it. A correct answer can leave a state that makes the next task fail. Fix the externally given inputs, permitted aids, deadlines, and who performs the consequential act. Charge conversions the learner performs, including assembly of the next starting context. Where uses are unknown, compare conditionally on a use or uniformly over stated common conditions. Relabeling or regrouping with identical tested outcomes and charges gives no basis for a strict verdict. [Charter](../charter.md)

The DAG comparison asks that each task be performed correctly and measures the attention that each problem takes. It does not ask that the task can be repeated from the returned board. [DAG comparison](../../../src/lean/Programs.lean)

## Adaptive use of a returned board

Suppose a client chooses permitted prompts from public history and the current public observation, acts on the board that the learner returned, and the learner replies again. An invariant closed under one round establishes readiness for every number of rounds. After every permitted prompt the learner must finish, and every reply must satisfy the client's test against the committed answer and reestablish the invariant.
