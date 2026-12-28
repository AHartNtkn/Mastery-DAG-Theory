# F3 · Cue competition and heuristics as choice

> **About an earlier comparison.** This analyzes Lean definitions that have since been removed or cut down. The present comparison is in [InkDAG.lean](../../../src/lean/InkDAG.lean). “Current” and “existing” below refer to the earlier definitions, so check a claim against the present ones before relying on it.

**Draft for review.** A learner can know how to perform a procedure and still have to select it. The Lean model charges for visits to independently retrievable procedures. Tests, moves, and inferences inside a running procedure pay their own machine costs.

At a fixed mastery state, learning another procedure indexed by the same cue can make an unchanged method slower. In an all-tests curriculum comparison, a curriculum can preserve access to the earlier state. The strip example proves both effects and exhibits a two-checkpoint test that uses the earlier access.

## Which procedures compete?

The cue indexes independently retrievable entries. A learned, indexed entry competes even on an input where it would decline. The prescription selects its method before seeing the current input. A method is a sequence of priority queues. Each queue tries its entries in order, keeping the resulting display after every explicit decline, and passes the board to the next queue on commitment. Exhaustion, a stuck inference, or divergence fails. The task checks the last submitted board. The result of each visit comes from the specified machine program, as expressed by `fire_iff`.

Study operates on outlines. An internal operation can supply automatic bindings through study without being an independent cue entry. In the strip comparison, the ordinary sweep and learned shortcuts share one cue. In one variant, an independent move program is outside the cue index. The staging example below also distinguishes study from retrieval. [SkillModel.lean](../../../src/lean/SkillModel.lean) · [CueCompetition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Controls/CueCompetition.lean)

## Law 6 and the scope of the ceiling

For a successful method, let $N$ be the number of mastered entries indexed by its cue, $v$ the number of visits, $r$ the rival price, and $W$ the tick price times the sum of physical ticks. Every attempted entry, including a decline, counts as a visit. Assessment time is

$$
T=W+r(N-1)v.
$$

`paid_decline` accounts for both the physical ticks and the retrieval charge of an explicit decline. `prompted` orders study charges for a fixed outline as mastery grows. In licensed Ink play, executed bindings are already automatic, and live load is determined by shared slots. Time, investment, live load, preparation peak, and marks can each matter to the test. [SkillModel.lean](../../../src/lean/SkillModel.lean) · [InkMachine.lean](../../../src/lean/InkMachine.lean)

`replay` proves that adding a fresh indexed entry increases the time of the same successful play. `break_even` compares traces with a nonnegative increase in rival exposure $(N-1)v$. The physical work saved must exceed the price of that increase. If every rival run saves at most $S$ physical work units, has at least $k$ more indexed entries, and makes at least as many visits as the baseline, `bounded_repertoire` gives $T'+S\ge T+rkv$ for each such run. Strict improvement then requires $rkv<S$. Methods with fewer visits need a comparison of actual exposure.

`no_competition_iff` says a successful licensed call pays only for physical ticks exactly when its cue has one mastered entry. The ceiling concerns independently retrievable entries under the stated bounds on physical saving and visits. Programs with substantial internal control flow can still form a single cue entry. [SkillModel.lean](../../../src/lean/SkillModel.lean)

## Find the first B on a strip

The input is a finite run of $n$ As followed by one or more Bs. The cursor starts at the first glyph. Acceptance checks whether it reaches the first B. The model admits arbitrary Ink programs within the limits, and the theorems below compare particular supplied curricula. The experiment uses unit prices except for a rival price of five. `two_probes` shows that strips with the same occupied sites can produce different commitments after glyph tests. On AA followed by B the two probes pass, while on A followed by BB the second probe declines. Visited entries therefore perform real input discrimination. [CueCompetition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Controls/CueCompetition.lean)

The ordinary sweep $G$ moves east until the current glyph is no longer A. Its time without rivalry is $B(n)=4n+2$, including the final negative test. A shortcut $H_j$ tests for A at offset $j$ and on a hit takes $j+1$ steps east before running the sweep. On a miss it declines at the same cursor after two ticks. The strip shape justifies skipping across the intervening As. `base` teaches $G$. `quick` adds the five-site shortcut $H_4$ after $G$, `extra` adds $H_0$ after $G$, and `crowded` also adds $H_1$ after $G$.

When $H_4$ is mastered in `quick`, the single queue `[H₄, G]` tries it before the sweep. For $n\ge 5$ the hit replaces twenty sweep ticks with seven physical ticks, and the one visit adds five ticks of competition. The net saving is eight ticks. For $n<5$ the miss costs two physical ticks and the two visits add ten ticks of competition. Time rises by twelve ticks. The method always solves the task, with one live slot and zero marks, by `fast_call`. [CueCompetition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Controls/CueCompetition.lean)

## What the judge proves

- **Earlier access.** `sequence_passes` starts empty, studies $G$ for investment five, and takes the first checkpoint with no rival charge. It then studies $H_4$ and takes the second checkpoint with total investment seventeen. The two deadlines use the actual input histories. `sequence_ready` checks a preparation peak cap of two across reachable frontiers.
- **Useful choice.** `quick_over_base` proves strict dominance on all admitted tests. Each earlier `base` prescription still works, and a terminal deadline of fourteen ticks on the input AAAAA followed by B, with a peak cap of two, separates `quick` from `base`. The sweep alone takes twenty-two ticks there.
- **Low leverage.** `extra_dominates_quick` preserves the smaller curriculum's plans by studying the same programs. `quick_dominates_extra` projects out $H_0$ and replaces each call by either the sweep or the five-site queue, depending on the first entry of the source method. The bounds underlying the transport cover every successful source method at its actual mastery state. The two curricula tie on all admitted tests.
- **Crowded retrieval.** `crowded_slower` proves that at full mastery, every successful call takes at least $B(n)+2$ ticks. `crowded_over_base` proves strict dominance over `base` on all admitted tests, with or without the unindexed move program. Matching the old preparation blocks preserves the earlier repertoire, including access to the five-site shortcut before the other shortcuts are learned.

The model distinguishes the execution cost at a specified state from the comparison of the available study paths. The strip results establish the first distinction with arbitrary successful methods at the stated mastery states and the second with arbitrary admitted limits and continuations. [CueCompetition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Controls/CueCompetition.lean) · [IdealExtension.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/IdealExtension.lean)

## Beyond the supplied shortcuts

`Rival.solves_without_competition` constructs one program that scans whole blocks of five As and then sweeps the remainder. It solves the same task with $8\lfloor n/5\rfloor+4(n\bmod 5)+4$ physical ticks and one cue entry. This illustrates why the finite repertoire bound cannot be extended to all Ink programs for the task.

`Staging.study_transfer` shows a different way to limit competition. Practising two separate writes lowers both work and peak for studying their composition. Only the composite is indexed by the cue, and `Staging.writes_both` verifies that it writes both outputs in six physical ticks at unit tick price, with no rival charge even after learning all three programs. The study savings and assessment costs are conditional on the specified indexing and prices. The formal results leave cognitive calibration and optimality over arbitrary supplied curricula open. [CueCompetition.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Controls/CueCompetition.lean)
