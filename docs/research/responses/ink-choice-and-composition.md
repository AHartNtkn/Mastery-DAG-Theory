# Choice and composition at fixed mastery

**Draft technical note.** The advice lemmas are Lean-checked. The counting extension and structural argument below are pen-and-paper results.

## Advice and executable knowledge

`Advice.Sufficient` supplies one symbol per request and lets a selector use the observation and symbol to pick an acceptable choice. Lean proves that an alphabet of size $S$ suffices exactly when, at each observation, at most $S$ choices hit the acceptable set of every request with that observation. Equivalently, some symbol assignment gives every occupied observation-symbol class a common acceptable choice. Refining observations, enlarging acceptable sets, or increasing the alphabet preserves sufficiency. Pairwise incompatible requests at one observation require distinct symbols. [Advice.lean](../../../src/lean/Advice.lean)

The alphabet measures only what the sender transmits. The selector is an arbitrary function that can depend on the entire request specification. Even a one-symbol alphabet can hide a different author-chosen method at each visible index. Using the table as executable knowledge requires a mechanism to represent and consult it and to carry out its decision, including deciding when to stop.

## An opaque movement family

Fix positive integers $m,N$, one starting board, and a single mastered skill $E$ that moves east once. Each map $f$ from the $m$ request indices to $1,\ldots,N$ gives a suite of singleton-input requests on the same board. Request $i$ accepts just the horizontal displacement $f(i)$ at the original height. The selector may see the index. The displayed board, cue, and any other information supplied to the executor are independent of $f$ except for the channels specified below. Every successful method here repeats $E$, and acceptance fixes the number of repetitions exactly. All the requests have methods of at most $N$ steps. An author who supplies the methods can therefore encode all of $f$ in the stopping points despite there being only one skill.

Fix a deterministic executor before choosing $f$. Give it one persistent setting from $K$ possibilities for the whole suite and one symbol from an alphabet of size $S$ per request. Fix the order and initial conditions and supply no additional suite-dependent input or correctness feedback. A setting and one sequence of $m$ symbols determine at most one displacement vector, even if the executor remembers earlier symbols and runs. Covering all $N^m$ vectors requires $KS^m\ge N^m$.

If $S$ divides $N$, the bound is sharp as an information result. Partition the displacement counts into blocks of size $S$. Store one block index per request in the setting, giving $K=(N/S)^m$ settings, and send the position within the block as the request's symbol. The decoder recovers the count from the block at the visible request index and the transmitted position. The argument leaves the cost and availability of a decoder and stopping mechanism open.

## Structural sufficiency

Fix a charged execution mechanism built from legitimate presented inputs and attained content, including its permitted ways to continue, stop, or get stuck. A guarantee attributed to this structure must hold under every resolution of the choices it leaves unexplained. The guarantee covers termination, task acceptance, and the claimed cost bounds. Conversely, if all allowed runs meet those conditions, resolving a choice cannot invalidate the guarantee. A bad run produces a resolver by following its prefixes and making any permitted choices elsewhere. Using prefixes allows different choices on distinct visits to the same state.

This resolver characterizes the scope of a universal claim. It need not be an executable learner, and it grants the learner no free selector or uncharged memory for control. A charged executable rule may resolve choices and leave only one run. The principle quantifies over choices left by the stated mechanism, which can differ from the methods an author is permitted to prescribe.
