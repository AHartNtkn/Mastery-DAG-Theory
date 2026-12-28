# Robust readiness for Ink order deletions

> **Do not extend the Ink machine.** It departs from the approved model of a skill. [This model is being replaced](../results/ink-cognitive-control.md#this-model-is-being-replaced).

> **About an earlier comparison.** This analyzes Lean definitions that have since been removed or cut down. The present comparison is in [InkDAG.lean](../../../src/lean/InkDAG.lean). “Current” and “existing” below refer to the earlier definitions, so check a claim against the present ones before relying on it.

*Draft, pen-and-paper.*

For a finite Ink curriculum, one baseline per vertex and one additional demand function per distinct lookup held by that vertex suffice to check the exact order-relaxation certificate uniformly when the positive partial discounts are unknown. The comparison keeps the programs, outlines, cue index, prices, cold-start demands, and zero-demand judgments fixed. The demand functions serve as counterfactuals for the check. The ordinary curriculum comparison uses the fixed demands specified by the [Ink machine](../../../src/lean/InkMachine.lean).

## Certificate and uncertainty

Let the old and new curricula have the same finite vertices and cue index, and let the new strict order be a subset of the old strict order. For a vertex `q`, write `O_q` and `N_q` for the sets of keys made easy by its old and new strict predecessors, respectively. Here `SkillModel.easy` takes the direct bindings of mastered outlines. The key universe consists of the standalone lookup, requirement, and sweep keys, specifically `inferAt table stop`, `require sensor stop`, and `sweep sensor body stop`. These include every key held by an Ink outline.

Fix positive prices as in `SkillModel.Weights`. Let `Z(K,k)` mean `Ink.demand K k = 0` and `R(k)` be the Ink demand at the empty key set. Quantify over all common functions `D(K,k)` with natural values, antitone under inclusion of known key sets `K`, with `D(∅,k)=R(k)`, and with `D(K,k)=0` exactly when `Z(K,k)`. Use the same `D` throughout both curricula. Antitonicity gives `D(K,k) ≤ R(k)`. A requirement or sweep key has `R(k)=1`, so its demand follows entirely from `Z`. Ink demand itself belongs to the class.

To interpret a counterfactual as the demand field of `SkillModel.Computation` on the full `Ink.Code` type, let `S` be the standalone key universe just defined. For a queried key `k` in `S`, use `D(K ∩ S,k)`. For any other key use 0 if `k` belongs to `K` and 1 otherwise. The extension is antitone, preserves Ink's cold-start demands and zero status, and satisfies `Computation.automatic`. In particular, if a standalone key is known, it belongs to `K ∩ S` and its fixed Ink zero status forces demand 0. Ink's actual lookup assembly only consults standalone lookup keys, and its other zero judgments are given by key membership. Outlines and executions are the same as in Ink.

Write `L_D(K,q)` for the maximum live load of a moment in the study outline of `q` with known keys `K`, taking the maximum to be zero on an empty outline. Define `C_D(p)` as the maximum of `L_D(O_q,q)` over `q = p` and all old strict predecessors `q` of `p`.

The `prior_fits` field of [`OrderRelaxation`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/OrderRelaxation.lean) requires that every cap at which each old cone procedure fits at its own old predecessor state also admit `p` at its new predecessor state. The old premise holds exactly at caps at least `C_D(p)`, so the field is equivalent to `L_D(N_p,p) ≤ C_D(p)` for every vertex `p`.

## Finite check

Define the baseline `m(K,k)` by the following cases.

- If `Z(K,k)` holds, use 0.
- If `Z(K,k)` fails and `K = ∅`, use `R(k)`.
- Otherwise use 1.

For each vertex `p`, check `L_m(N_p,p) ≤ C_m(p)`. For each distinct lookup key `k` held in the outline of `p` for which `Z(N_p,k)` fails, also check `L_H(N_p,p) ≤ C_H(p)`. The common function `H(K,j)` equals `R(k)` when `j = k` and `K ⊆ N_p`, and equals `m(K,j)` everywhere else.

Every function in these checks belongs to the uncertainty class. For `m`, the zero status is preserved by growing `K`, and every positive value is at most `R`. Also `m ≤ D` pointwise for every admissible `D`. For `H`, the raised region is downward closed in `K`, and a key positive at `N_p` is positive throughout that region. Setting that region to the cold-start value preserves the zero status, the empty-set value, and antitonicity.

There are finitely many checks and each uses only the key sets of the relevant predecessor states and the keys on finite outlines. Zero demand for requirement and sweep keys is membership in the known set. For lookup keys, [`Ink.table_demand_zero_iff`](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/a50f61d620a66cd3123935bc7714e02144943321/src/lean/InkTableReuse.lean) tests whether a known table of equal width supplies exactly the target rows after a uniform input-column permutation and row reordering. This is a finite test on these states. Raw table demand is the maximum of one and the row count. The raw singleton construction gives the upper bound, and `Ink.assembly_bound` with bound one and no known tables gives the matching lower bound for tables with at least two rows. An empty known set cannot yield a zero-cost assembly by the zero-demand characterization, which gives the lower bound for the remaining tables.

## Exactness

A `lookup` moment holds its lookup key once. The other primitive moments hold only requirement or sweep keys, or no keys at all. A suspended sweep increases shared slots and adds a frame with one sweep key. By the recursion in `Ink.outline`, every moment therefore holds at most one lookup, exactly once when present. All other contributions to the live load are fixed for the given state. In particular, changing the held lookup demand by `δ` changes that moment's load by `focus × δ`, with the same coefficient at every such moment. This is a fact about the Ink outlines and the per-frame calculation of `momentLive`.

If any finite check fails, its admissible function witnesses failure of uniform validity. Conversely, suppose an admissible `D` fails the inequality at `p`, and choose a moment attaining `L_D(N_p,p)`. Such a moment exists since strict failure gives positive new load. If the moment contains no lookup with variable demand at `N_p`, its load is identical under `m`, and every old cone moment costs at most what it cost under `D`. The baseline fails.

Otherwise let `k` be that moment's lookup and use its check `H`. Put `Δ = R(k) − D(N_p,k)`. The new moment gains exactly `focus × Δ`. For any old cone moment, the only possible increase arises if it holds `k` and its state `K` satisfies `K ⊆ N_p`. In that case `D(K,k) ≥ D(N_p,k)`, so its increase is at most `focus × Δ`. Every other old moment has demand for its held keys bounded by their values under `D`. Thus the old cone maximum increases by at most `focus × Δ`, and the strict failure persists under `H`. This proves equivalence of the finite checks and uniform validity of the certificate.

The equivalence concerns the empty-start `OrderRelaxation` hypothesis. It yields the sufficient shared-port preservation conclusion of `OrderRelaxation.portDominates` when the checks pass. Failure exhibits a permitted demand function and a cap falsifying this particular readiness certificate. The external comparison on a given family of tests can still hold. This check also leaves open bounds on partial discounts that depend on the actual Ink assembly rules. [`Ink.cold_le_of_easy_zero`](../../../src/lean/InkReuse.lean) uses assembly substitution to compare actual Ink demands under zero coverage. The uniform check here assumes only inclusion antitonicity, cold start, and the fixed zero judgments.

## A deletion that passes in Ink and fails the uniform check

Use unit prices and three single-lookup programs `A,B,T`. Their tables have the same target and one input port, all return glyph `0`, and their respective input sets are `{0,1}`, `{2}`, and `{0,1,2}`. Choose Ink bounds allowing these glyphs, ports, and rows. The old order has `A<T` and `B<T`, with `A` and `B` incomparable. Delete `B<T`.

With actual Ink demand, the cold costs for `A,B,T` are `2,1,3`. The corresponding cold peaks are `4,3,5`, since each moment holds two shared slots and one lookup. In the old state for `T`, the two trained groups can be joined at cost `2`. In the new state, the trained group `A` and raw row for input `2` can also be joined at cost `2`. Thus the new peak of `T` is at most `4`, and the old cone peak is `4` because of `A`. The unchanged predecessor states for `A` and `B` satisfy their own comparisons.

The lookup for `T` has positive demand in both predecessor states. Neither contains a known table with the same rows as `T`. For the check raising its demand to `3` on the subsets of `N_T={k_A}`, the new peak of `T` is `5`. The old state `{k_A,k_B}` is outside this region, so the baseline assigns the old `T` demand `1` and peak `3`. The old cone still peaks at `4`, and cap `4` witnesses failure.
