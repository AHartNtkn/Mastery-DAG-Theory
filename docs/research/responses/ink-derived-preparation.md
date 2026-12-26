# Preparation derived from Ink study costs

**Draft technical note.** A mastery graph can make a program unavailable. Ink study costs can also explain why an available program would exceed the peak limit. The same repertoire can give different answers to these two questions.

## Four claims about prior study

- **Availability.** In a supplied Ink DAG, a program is offered when it belongs to the curriculum, is fresh, and all its strict predecessors are mastered. The order is an input. The frontier rule applies even if the program would fit at an earlier state. [SkillModel.lean](../../../src/lean/SkillModel.lean)
- **External operational dependency.** Fix a task, its ports, and the class of legal realizations. A particular operation is indispensable in that class when the task has a realization and excluding the operation leaves no realization at any finite cost, however large. State the realization class and what excluding the operation means. Deleting a program from a repertoire can leave another program that implements the same operation.
- **Necessity at a fixed peak.** In a fixed repertoire and effort model, a program can occur before a reachable target on every study path that respects the cap. The claim is about mastering a specific program. A path at a higher cap or with another repertoire can overturn it.
- **Organizational policy.** An author may impose a sequence as a policy decision. When encoded as DAG edges, it has the same effect on availability as any other edges. Its motivation supplies no evidence that an operation is indispensable or that a program is necessary at a fixed peak.

## An open repertoire under a peak cap

Fix a finite set of programs, start with empty mastery, and offer every fresh program in that repertoire. Let the study peak at mastery set S for a fresh program x be antitone under inclusion of S. In Ink this is the live component of study at fixed prices. The checked `measure_antitone` applies because each mastered outline contributes automatic keys and deliberate demand is antitone in those keys. At cap b, a step adds a single fresh program in the repertoire whose peak fits. Mastery persists. Let F be the reachable family and U its support, the union of all reachable sets. [SkillModel.lean](../../../src/lean/SkillModel.lean) · [InkMachine.lean](../../../src/lean/InkMachine.lean)

F is an **antimatroid** on U in the finite accessible, union-closed sense. The empty set is reachable. Truncating a path by its last step proves accessibility. To reach S ∪ T from reachable S, replay a path to T and skip programs already mastered. Each remaining step now starts from a superset of its original preparation, so its peak still fits. For reachable S and fresh x in the repertoire, the step fits exactly when S ∪ {x} is reachable. In the reverse direction, a path to S ∪ {x} contains a step adding x from a subset of S.

For x in U, a *preparation* is a reachable set omitting x from which x fits. Its inclusion-minimal preparations determine all its next-step decisions on reachable states by finiteness and antitonicity. The following are equivalent:

1. Each x in U has a unique minimal preparation.
2. F is closed under intersections.
3. F is exactly the family of ideals of a strict partial order on U.

The minimal reachable sets containing x are precisely its minimal preparations with x added. A path to a minimal reachable set containing x must end with x, since its first prefix containing x must already reach the whole set. Conversely, a strictly smaller reachable set containing x gives a smaller preparation by cutting its path just before x. Under intersection closure, intersect all reachable sets containing x to obtain a least one. Under uniqueness of each minimal preparation, finiteness likewise supplies a least reachable set Q(x) containing x. Define y < x when y is distinct from x and belongs to Q(x). Transitivity follows because every reachable set containing x then contains y. A path that masters a distinct pair contains a prefix with just the first member, excluding mutual dependence. Every reachable set is an ideal, and every ideal I is a union of the sets Q(x) for x in I, hence reachable. Ideals are closed under intersections. The order on the support is unique, and its cover edges give a DAG whose next-step offers agree with the peak-feasible steps at every reachable state.

For reachable x and distinct a, a occurs before x on every cap-feasible path mastering x exactly when x is absent from the greatest reachable set after deleting a. A path avoiding a until x can be truncated immediately after x. To compute the greatest reachable set in the reduced repertoire, repeatedly add any fresh program in the reduced repertoire that fits until none does. If some reachable set contains a program omitted by this terminal set, take a path to that set and find its first omitted program. Antitonicity makes it a feasible addition at the terminal set, a contradiction. Widening the cap or extending the repertoire preserves all old paths if the costs on old states and programs stay fixed. Among old reachable targets and old potential predecessors, the forced relation can only shrink. Every fixed finite Ink program has finite cold peak. At or above the maximum cold peak of a finite open repertoire, every program fits from empty and all subsets are reachable. In this setting a finite peak cost cannot impose an absolute gate.

Lean checks reachability monotonicity, union closure, the next-step equivalence, the deletion criterion, and equivalence between binary intersection closure and exact DAG representation on finite reachable support. The checked `reachable_iff_comparison_reach` identifies this reachability with the compiled comparison model’s peak-bounded study reachability for an edgeless curriculum from empty mastery. The minimal-preparation characterization and greedy saturation argument above are paper proofs. [DerivedPreparation.lean](../../../src/lean/DerivedPreparation.lean)

## What the peak means in comparison

The `Uses` predicate finds programs listed for study anywhere in the prescription, reading the study blocks and skipping assessment method queues. The existing `Ready` promise checks each such program at every peak-reachable state where it is offered. In an open repertoire each prescribed program in the repertoire is offered at the empty reachable state, so `Ready` requires it to fit cold. Conversely, under antitone peak, fitting cold implies fitting at all reachable states where the program is fresh. [Comparison.lean](../../../src/lean/Comparison.lean)

To ask whether preparation makes a program attainable at a cap, bound the peak along the actual prescribed study path. Ink combines the study peak by maximum, and a call contributes zero to this coordinate. For an empty entrant state and a live demand tree with inhabited task input types, a `Deliver` test with the study peak in its downward charge limit therefore checks the path without invoking `Ready`. Ordinary `Pass` with a peak cap also imposes the off-path promise. A sequence that succeeds through earlier study can fail that promise when the expensive program is already offered cold. [Comparison.lean](../../../src/lean/Comparison.lean) · [SkillModel.lean](../../../src/lean/SkillModel.lean)

## Two Ink witnesses

**Ternary addition.** Take the two-program repertoire consisting of the smaller-first triangle H and the full ordered addition table T from `TableStaging`, with unit prices and the existing ternary addition ports. The six rows of H have cold demand six by the raw-row bound and the matching cold lower bound. The checked `half_suffices` gives cold demand nine for T and demand two for T after H, using H and its column exchange. A binary lookup holds three shared slots, giving study peaks of 9 for cold H, 12 for cold T, and 5 for T after H. At caps 9 through 11 in this repertoire, H must precede T. At cap 12, T already fits cold. If the repertoire also contains the swapped triangle, either triangle can prepare T at cap 9. The swapped triangle fits cold at 9, as checked in `TriangleOrder`. Its six rows together with their column exchange cover the nine rows of T. One six-row group cannot cover T, so the demand after the swapped triangle is two, giving peak 5. The demand values for T cold and after H and the swapped triangle’s cold peak are Lean-checked. The derived necessity and the peak of T after the swapped triangle follow from the calculations above. [TableStaging.lean](../../../src/lean/Controls/TableStaging.lean) · [TriangleOrder.lean](../../../src/lean/Controls/TriangleOrder.lean) · [InkMachine.lean](../../../src/lean/InkMachine.lean)

**Two ways to prepare for a full copy.** Use seven ordered glyphs labelled 1 through 7, with limits allowing a seven-row unary table on two adjacent cells. The task displays a glyph in the input cell, leaves the output cell fresh, and accepts precisely the same glyph read from the output cell. For each set below use a single `inferAt` followed by `stop`, with one row per member in glyph order, reading the input cell and writing the matching glyph in the output cell.

| Program | Glyphs in its table |
| --- | --- |
| T | 1, 2, 3, 4, 5, 6, 7 |
| A | 1, 2, 3, 4 |
| B | 1, 2, 5 |
| C | 3, 4, 6 |

Assembly can union whole mastered row groups and singleton raw rows. In width one every column exchange is the identity, and reorder and deduplication preserve the row set. Here no mastered group is the whole target, so any assembly of T needs at least two leaves. At each join, a leaf supplies either a mastered group or at most one raw row, and the join formula counts each leaf at least once. A minimum cover realizes that count using joins and deduplication. The table below gives its sizes. [InkMachine.lean](../../../src/lean/InkMachine.lean)

| Mastered before T | Empty | A | B | C | A and B | A and C | B and C | A, B and C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Demand for T | 7 | 4 | 5 | 5 | 4 | 4 | 3 | 3 |

With A alone the best cover uses A and rows 5, 6, and 7. Adding just B or just C replaces one raw row with one more group, and using that new group alone needs four raw rows. The pair B and C covers rows 1 through 6, then row 7 supplies the third leaf. Even with all three groups, row 7 and at least two groups or singleton rows are needed. With B or C alone, four uncovered rows are needed along with the one group.

Unit prices add two shared slots to each unary demand. The cold study peaks for A, B, and C are 6, 5, and 5, so all their subsets are reachable at cap 6. The full copy program can be mastered after A alone or after B and C together. Thus {A,T} and {B,C,T} are reachable but their intersection {T} is unreachable. No strict prerequisite DAG on these four vertices gives the exact offers. With C deleted, every path to T masters A first at cap 6. Widening to cap 7 lets B suffice, with C still deleted. The same full copy program realizes the external task at the same ports in each case. The copy calculations and reachability claims are paper proofs.

## Limits of the replay argument

With two independent programs each costing one unit of investment and a cumulative cap of one, either singleton is reachable and their union is unreachable. This can happen even with constant per-program costs and zero peak.

Assessments with competition can distinguish joint from separate mastery. Offer two independently available Ink programs that move east or west one cell and commit, with one shared open cue. Fix a movement task on a blank board that accepts either displacement by one cell. Price ticks and rivals at one. At either singleton a one-visit method passes a time bound of one. At the joint state every licensed method takes at least one visit with one rival and so costs at least two. The family of mastery states admitting that assessment within the time bound fails union closure, even though the study-only family remains an antimatroid. [SkillModel.lean](../../../src/lean/SkillModel.lean)
