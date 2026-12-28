# Ink table demand as a covering problem

> **Do not extend the Ink machine.** It departs from the approved model of a skill. [This model is being replaced](../results/ink-cognitive-control.md#this-model-is-being-replaced).

> **About an earlier comparison.** This analyzes Lean definitions that have since been removed or cut down. The present comparison is in [InkDAG.lean](../../../src/lean/InkDAG.lean). “Current” and “existing” below refer to the earlier definitions, so check a claim against the present ones before relying on it.

*Draft. The table-cover and zero-demand characterizations are formalized in Lean. The decision procedure, certificates, and complexity classification below are pen-and-paper results.*

## Covering the target rows

Fix Ink limits, a known-key predicate, and a well-formed target table with row set $T$ and $w$ input columns. Write $d$ for the demand of its lookup key. An admissible group is empty, a raw singleton, or the entire row set of a known lookup table of width $w$ after applying one input-column permutation uniformly to every row in that group. Each trained group can use its own permutation. Output glyphs stay in the output column, and the source ports may differ from the target ports. A table cover is a nonempty list of admissible groups with union $T$. Groups may overlap.

`Ink.tableCover_minimum` identifies the minimum cover length with $\max(1,d)$, and `Ink.tableCover_iff_le` gives the corresponding budget test. In the forward construction, assembly leaves supply the groups. Joining adds their lengths, a swap acts on every group below it, and reordering and deduplication preserve row membership. Conversely, build and join the groups, then deduplicate to the target. `Ink.table_demand_zero_iff` establishes that $d=0$ exactly when a single known equal-width table has row set $T$ after a uniform input permutation. Lean represents permutations by sequences of adjacent swaps. Every permutation is a product of these swaps, and swaps past the end act as the identity. [Cover proofs](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/a50f61d620a66cd3123935bc7714e02144943321/src/lean/InkCover.lean) · [Zero-demand proof](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/a50f61d620a66cd3123935bc7714e02144943321/src/lean/InkTableReuse.lean)

## Finite decision at explicit mastery

Given a finite list of mastered Ink programs, collect all direct bindings in their written outlines, including nested bodies. This yields exactly the automatic keys of `SkillModel.easy`. Keep the lookup keys of width $w$, enumerate their $w!$ input permutations, and discard groups with rows outside $T$. Add the raw singletons from $T$ and the raw empty group. These are all the groups that can occur in a cover. First check for a trained group equal to $T$, including when $T$ is empty. In its absence, demand equals the least length of a nonempty cover. Searching covers of length at most $\max(1,|T|)$ suffices. [Ink outline and assembly](../../../src/lean/InkMachine.lean) · [Automatic keys](../../../src/lean/SkillModel.lean)

The Lean characterizations allow any predicate `known : Code limits → Prop`. Finite decision here uses the explicit mastery list to compute membership. The search uses written bindings and requires no execution. Program termination and mastery DAG comparison are separate questions. A cover bounds the assembly charge at the supplied mastery state. The procedure's code controls which lookups execute. The complete set of automatic keys comes from that fixed mastery state. An upper-bound proof may omit any known group it does not use. A lower-bound check that omits an admissible group can certify a bound that fails for the full key set.

## Upper and lower certificates

A cover of length $m$ proves $d\le m$. Verify each raw group or its source key and permutation, then check the union. For budget zero, verify a single trained group exactly equal to $T$.

For a lower bound, supply a natural-valued function $p$ on subsets of $T$ satisfying
$$
p(\varnothing)=0,\qquad p(R)\le 1+p(R\setminus G)
\quad\text{for every }R\subseteq T\text{ and admissible }G\subseteq T.
$$
Start with $R=T$ and remove each successive group in a cover. The inequalities telescope to $p(T)\le m$ for its length $m$, since the final residual is empty. Applying this to a minimum cover gives $p(T)\le\max(1,d)$. Check the inequalities against every admissible group within $T$.

For nonempty $T$, a matching certificate always exists. Define $p(R)$ as the least number of groups contained in $T$ whose union contains $R$, allowing the empty list for the empty residual. The raw singletons ensure existence. Adding $G$ to a minimum cover of $R\setminus G$ gives the inequality. Groups can extend beyond $R$ within $T$. At $R=T$ the minimum equals the nonempty cover minimum. For empty $T$ the nonempty cover minimum is one directly. To conclude $d\ge1$ from a cover lower bound of one, independently rule out an exact trained match. This test also distinguishes zero demand from the raw empty group's cost of one when $T$ is empty. The full subset certificate can be exponential.

## Complexity with variable limits

With explicitly written tables and mastered programs, deciding $d\le k$ is NP-complete when the limits are part of the input. For $k=0$ the witness is a single aligned trained group. For $k\ge1$ it is a cover of length at most both $k$ and $\max(1,|T|)$. Each trained group specifies its source key and a permutation of the input columns. Key membership, permutations, row alignment, and the cover union can be checked in polynomial time.

For hardness, reduce from Exact Cover by 3-Sets on a universe $U$ of size $3q>3$. The bounded smaller universes can be decided directly, so the restriction preserves NP-hardness. Use radius one and arity two with the same input port and distinct output port for every table. Give each element a distinct cue glyph and use one extra glyph as the common output. The target has one row per element, sending its cue to that output. Set the row limit to $3q$. For each proposed triple, add a mastered single-lookup program with precisely its three rows, with all table rows sorted canonically. These programs expose exactly the triple lookup keys. The only input permutation is the identity.

Take budget $q$. Zero demand is impossible because the target has more than three rows. Covering $3q$ distinct rows with at most $q$ groups of size at most three forces exactly $q$ pairwise disjoint groups of size three. These give an exact cover by the input triples. Conversely, any exact cover by input triples gives demand at most $q$. The reduction has polynomial size and uses growing glyph and row limits. Its hardness conclusion concerns the local decision with variable limits.
