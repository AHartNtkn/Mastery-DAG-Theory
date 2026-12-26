# Dispatch boundaries in the movement fragment of Ink

*Draft pen-and-paper result about the existing Ink comparison.*

A curriculum can preserve every unpriced movement path at corresponding mastery states, use the same total study investment, and still improve assessment by changing where a learner must select another program. The cheapest execution of each direction-labelled path at each ideal determines the program boundaries and prerequisite order.

## Recovering single visits from exact paths

Fix a nonempty mastered ideal $M$ of $m$ distinct pure movement programs at the open cue, under a hypothetical non-graduating task license. A pure movement program is a word in the unit directions, represented by nested moves ending in `stop`. The word for `stop` itself is empty. By `Ink.eval`, every such program commits on every board, changes only the cursor, and takes one tick per letter. The direction word of a play records the successive unit moves from a fixed starting board. It is auxiliary data. The existing accounting trace uses the same `walk` event in every direction, and the task readout receives only the final board. For example, `EN` and `NE` are distinct direction-labelled paths with identical final boards from any common starting board. Repeating either word the same positive number of times still gives identical final boards. Ordinary task ports therefore cannot in general recover the path. [InkMachine.lean](../../../src/lean/InkMachine.lean) · [TaskContract.lean](../../../src/lean/TaskContract.lean)

Let $L=M^+$ be the words expressible as a concatenation of one or more members of $M$. For $w\in L$, let $d_M(w)$ be the least number of factors in such a concatenation. Here the sequence of factors must be nonempty, and an individual factor can be the empty word when `stop` belongs to $M$. Write $t$ and $r$ for the tick and rival prices. The least assessment time of a licensed play with path $w$ is
$$
T_M(w)=t|w|+r(m-1)d_M(w).
$$

Each licensed nonempty queue has a head that commits, so each executed queue contributes precisely its head word. Conversely, a factorization runs by placing each factor in its own singleton queue. Substitution in `assessCost` gives the formula because the open rival count is $m$ and the total ticks are $|w|$ for every factorization. The license requires at least one queue, so a visit to `stop` can contribute the empty word but executing no queues contributes nothing to the profile. [SkillModel.lean](../../../src/lean/SkillModel.lean) · [SharedRetrieval.lean](../../../src/lean/SharedRetrieval.lean)

If $m>1$, the smallest surcharge $T_M(w)-t|w|$ on $L$ is $r(m-1)>0$. Its level set consists exactly of the words executable in one visit, hence exactly of $M$. For $m=1$ the surcharge is identically zero and the generator is the unique shortest word in its positive powers, including when the generator is empty. Thus even without a separately supplied $m$, the domain and times of the profile recover $M$ at known prices. Include the empty ideal with empty domain. The family of profiles over all ideals recovers the vertices by union, and $p$ is a strict prerequisite of $q$ exactly when $p\ne q$ and every recovered ideal containing $q$ contains $p$. The converse uses the principal ideal of $q$, which excludes any vertex distinct from and not below $q$. Recovery assumes these auxiliary profiles at every ideal under the hypothetical non-graduating license. The graduating example below evaluates only at full mastery.

## Strict improvement at fixed ports

Use a single graduating task with singleton input and one entrant starting at empty mastery. The display is blank with cursor at the origin. Read out the final cursor position and accept exactly the position reached by four east and two north moves, denoted $(4,2)$ in east/north coordinates. Both curricula have the unit programs `E` and `N`, each a prerequisite of each of two mutually incomparable shortcuts.

| Curriculum | Shortcuts |
| --- | --- |
| Candidate | `EEEENN`, `NNNNNN` |
| Baseline | `ENNNNN`, `EEENNN` |

Pair the shortcuts in the displayed order and fix the units. Corresponding ideals have equal sizes and equal languages of unpriced direction words. Before either shortcut is mastered the words come from identical unit programs. At every ideal with a shortcut, both units are already present, so the language is all nonempty east/north words. Each curriculum's shortcuts collectively contain four east and eight north moves. At any corresponding preparation step the outlined tick counts agree, since unit programs each have one move and shortcut programs each have six. Movement contributes no bindings or slots. Study peak is zero everywhere and full mastery costs $14t$ on both sides. These preparation charges hold independently of the chosen order of the two units or of the shortcuts. [InkMachine.lean](../../../src/lean/InkMachine.lean) · [SkillModel.lean](../../../src/lean/SkillModel.lean)

Any accepted play on the baseline has precisely four east and two north moves, since all available moves are east or north. Neither baseline shortcut can occur because each alone contributes more than two north moves. So every accepted baseline play uses six visits and takes $6t+18r$ at full mastery. The candidate can use `EEEENN` alone for the same output in $6t+3r$. Both assessment charges have zero live load and marks. In particular the exact path `EEEENN` has the same physical work on both sides and different visit surcharges.

For any admitted test the baseline passes, map the preparation sequence through the vertex correspondence and use the singleton call to `EEEENN` at every prescribed assessment. Graduation licenses that call at the corresponding full ideal. The task accepts the same output, and the corresponding histories and positions see equal study charges and weakly smaller assessment charges. These inequalities persist under the charge addition used down the continuation tree. The preparation correspondence also preserves frontier membership and peak-feasible reachability at every ideal, so it preserves readiness even away from the prescribed path. This transports a baseline pass for every admitted continuation test, including tests with any study peak cap. A terminal demand with the sole entrant and downward limit `charge.time ≤ 6t + 3r` separates them. It admits the candidate's full study sequence and assessment and excludes every baseline assessment because $r>0$. [SkillModel.lean](../../../src/lean/SkillModel.lean) · [Comparison.lean](../../../src/lean/Comparison.lean) · [SharedRetrieval.lean](../../../src/lean/SharedRetrieval.lean)

## What the distinction establishes

The separation comes from replacing six paid selections by one with the same open cue, four mastered rivals including the selected program, and the same number of movement ticks. The advantage follows from Ink's prescribed charge for selection. Its magnitude, or whether people experience comparable interference when choosing between such routines, would require evidence beyond this model. The recovery result identifies literal movement words under a richer observation than task acceptance. It leaves open which changes of internal structure should count as cosmetic in full Ink, where programs can read, write, branch and decline.
