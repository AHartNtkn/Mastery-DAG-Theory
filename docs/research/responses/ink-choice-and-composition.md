# Choice and composition at fixed Ink mastery

> **Do not extend the Ink machine.** It departs from the approved model of a skill. [This model is being replaced](../results/ink-cognitive-control.md#this-model-is-being-replaced).

**Draft technical note.** The advice lemmas are Lean-checked. The counting extension, structural argument, and addition witness below are pen-and-paper results.

## Advice and executable knowledge

`Advice.Sufficient` supplies one symbol per request and lets a selector use the observation and symbol to pick an acceptable choice. Lean proves that an alphabet of size $S$ suffices exactly when, at each observation, at most $S$ choices hit the acceptable set of every request with that observation. Equivalently, some symbol assignment gives every occupied observation-symbol class a common acceptable choice. Refining observations, enlarging acceptable sets, or increasing the alphabet preserves sufficiency. Pairwise incompatible requests at one observation require distinct symbols. [Advice.lean](../../../src/lean/Advice.lean)

`SkillAdvice` takes choices to be whole-domain methods at a fixed mastery state. An acceptable method must return a checked call within the assessment limit on every input of the request. At one selector observation, pairwise equal-display conflicts force distinct symbols when each pair has inputs whose accepted submissions are disjoint. The equal displayed inputs can differ between pairs. For a fixed method, the displayed input determines the submission. The hitting-set criterion and generic monotonicity also apply to this acceptance relation. Increasing mastery alone need not enlarge the acceptable sets, since additional retrievable programs can raise assessment cost. [SkillAdvice.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/SkillAdvice.lean) · [SkillModel.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/SkillModel.lean)

The alphabet measures only what the sender transmits. The selector is an arbitrary function that can depend on the entire request specification. Even a one-symbol alphabet can hide a different author-chosen method at each visible index. Using the table as executable knowledge requires a mechanism to represent and consult it and to carry out its decision, including deciding when to stop. The earlier Ink prescription supplied the method and its length, and charged the resulting play. [SkillModel.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/SkillModel.lean)

## An opaque movement family

Fix positive integers $m,N$, one starting board, and a single mastered and retrievable program $E$ that moves east once and commits. Each map $f$ from the $m$ request indices to $1,\ldots,N$ gives a suite of singleton-input requests on the same board. Request $i$ accepts just the horizontal displacement $f(i)$ at the original height. The selector may see the index. The displayed board, cue, and any other information supplied to the executor are independent of $f$ except for the channels specified below. Every successful licensed method here is a sequence of nonempty queues of repetitions of $E$. The first entry always commits, so acceptance fixes the queue count exactly. All the requests have methods within the common time bound $Nt$, where $t$ is the tick price. A visit takes one tick and there are zero rivals. An author who supplies the methods can therefore encode all of $f$ in the stopping points despite there being only one skill.

Fix a deterministic executor before choosing $f$. Give it one persistent setting from $K$ possibilities for the whole suite and one symbol from an alphabet of size $S$ per request. Fix the order and initial conditions and supply no additional suite-dependent input or correctness feedback. A setting and one sequence of $m$ symbols determine at most one displacement vector, even if the executor remembers earlier symbols and runs. Covering all $N^m$ vectors requires $KS^m\ge N^m$.

If $S$ divides $N$, the bound is sharp as an information result. Partition the displacement counts into blocks of size $S$. Store one block index per request in the setting, giving $K=(N/S)^m$ settings, and send the position within the block as the request's symbol. The decoder recovers the count from the block at the visible request index and the transmitted position. The argument leaves the cost and availability of a decoder and stopping mechanism open.

## Structural sufficiency

Fix a charged execution mechanism built from legitimate presented inputs and attained content, including its permitted ways to continue, stop, or get stuck. A guarantee attributed to this structure must hold under every resolution of the choices it leaves unexplained. The guarantee covers termination, task acceptance, and the claimed cost bounds. Conversely, if all allowed runs meet those conditions, resolving a choice cannot invalidate the guarantee. A bad run produces a resolver by following its prefixes and making any permitted choices elsewhere. Using prefixes allows different choices on distinct visits to the same state.

This resolver characterizes the scope of a universal claim. It need not be an executable learner, and it grants the learner no free selector or uncharged memory for control. A charged executable rule may resolve choices and leave only one run. The principle quantifies over choices left by the stated mechanism, which can differ from the methods an Ink author is permitted to prescribe.

## A choice-independent addition example

The task takes two aligned decimal strings of width $n\ge1$, least significant column first, and asks for their sum in $n+1$ digits, including a leading zero when the sum fits in $n$ digits. For $i=0,\ldots,n-1$ the first operand is at $(i,-1)$ and the second at $(i,1)$. The initial cursor and carry zero are at $(0,0)$. All other sites start empty. The readout uses the final cursor $(q,0)$ for the width and reads the $q$ digits at $(i,2)$ and the last carry at $(q,0)$. Missing or nondecimal output glyphs and cursor positions outside the set $\{(q,0):q\ge1\}$ give an invalid submission. Task acceptance checks the returned digit string against the specified $n+1$-digit sum.

Use at least 19 glyphs, radius 2, arity 4 including the target, and a limit of at least 200 rows per table. Both programs sweep while the site at offset $(0,-1)$ is occupied. Each iteration writes a digit and the next carry and moves east once. At column $i$, let $x,y$ be its operand digits and $c$ the carry at $(i,0)$.

| Program | Inferences in execution order |
| --- | --- |
| Direct | Write the residue of $x+y+c$ modulo 10 at $(0,2)$, then its quotient by 10 at $(1,0)$, using offsets relative to the cursor. Each lookup reads $(0,-1),(0,0),(0,1)$ and has 200 rows. |
| Scratch | Write $s=x+y$ at offset $(0,-2)$ from inputs $(0,-1),(0,1)$ in 100 rows. Write the residue of $s+c$ modulo 10 at $(0,2)$ and then its quotient by 10 at $(1,0)$. Each of the last two lookups reads $(0,-2),(0,0)$ and has 38 rows. |

The scratch glyphs represent 0 through 18 and reuse the ten decimal digit glyphs. Every table has one row per specified input tuple, sorted by output glyph and then input glyphs. At entry to column $i$, the cursor is $(i,0)$, the first $i$ result digits are correct, and the incoming carry at the cursor is correct. The next digit, carry, and scratch site are fresh as required. The quotient and residue identity preserves the invariant. After column $n-1$ the guard is false at $(n,0)$, so both programs commit with the correct output and final carry. Each run has a finite evaluation-depth witness, for example $n+6$. [InkMachine.lean](../../../src/lean/InkMachine.lean)

Put both programs in one open curriculum and fix full two-program mastery. Choose either mastered program as a singleton method. Each choice solves every input using one visit per call, with all column iterations executed inside that visit.

| Program | Physical ticks | Marks | Peak shared slots | Rivals on the one visit |
| --- | ---: | ---: | ---: | ---: |
| Direct | $14n+2$ | $2n$ | 5 | 1 |
| Scratch | $16n+2$ | $3n$ | 4 | 1 |

Each iteration takes two guard ticks, two five-tick lookups or three four-tick lookups, one move tick, and one return tick from `resumeAt`. The final false guard takes two ticks. The peak includes one suspended return slot during lookup. At full mastery, bindings in these licensed runs add no deliberate demand. Assessment time is physical ticks times the tick price plus one rival price, and peak load is shared slots times the slot price. Both choices meet the common envelope of $16n+2$ physical ticks, $3n$ marks, five shared slots, and one rival surcharge. The sweep supplies composition and stopping within Ink. The example uses supplied arithmetic programs and a one-visit mechanism. [InkMachine.lean](../../../src/lean/InkMachine.lean) · [SkillModel.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/SkillModel.lean)

The all-members guarantee can fail when mastery grows. Add a retrievable one-step move that writes no result digits and the guarantee fails at the enlarged ideal. At any old ideal that remains valid after extension, unchanged retrieval on old programs and unchanged ports preserve the old calls and their assessment charges. Added vertices outside that ideal are unmastered and count as no rivals. This is preservation at the old ideals.
