**Settled H2 baseline (Rev 4, audited by orchestrator & fresh adversarial reviewer)**

# H2. Uniform library learning over bounded relational networks

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

The search unit is a typed box occurrence in [H1](H1-weak-constraint-relational-language.md). Learning alternates between covering another task and compressing the joint solution. A first successful wiring can settle a task. The optimum reported below is over visited, verified packages only.

## 1. Contract, price and freeze

Fix a finite nonempty ordered set of task IDs with nonempty finite training multisets. A row supplies a public `Prompt` and a terminating offline predicate on its emitted spelling, optionally with a solved spelling. Require that acceptance certifies the **whole** response condition for that prompt across its realizations. Require independent H1 §3 provenance admission. Neither fact follows from fitting a dataset. A solved spelling supplies a constructive target. If the predicate allows alternatives, keep accepting alternatives too. Without solved answers, use forward enumeration and the predicate on completed outputs. There is no oracle for internal wires.

Require one common public interface representable by one H1 entry. Tasks may be slices of that interface. If the presentation already distinguishes tasks by an observable case, the learner can partition there. A task ID is never an extra input. For overlapping slices the same program must satisfy all applicable tests. Incompatible presentations require a specified common public rendering before this problem is defined.

Fix `PublicSignature(entries, labels, slots, absence_label, answer)` with a concrete answer sort for learning. Entries and answer are **indices**. Ref, Label and Bool are 0, 1 and 2. Fix the declaration closure of the public types in order as a charged prefix of `Library.sorts` starting at 3. This includes any answer `TreeDecl`, its ordered `Variant` field sorts and any referenced enums. The signature contains no tree declarations. Append private sorts without shifting public global constructor tags. Check this prefix separately from `validate`. A prompt contains raw records and ground entries, including `Term(tag, fields)` for trees. Decode solved preorder spellings by the declared field sorts. Treat references as opaque within each prompt. Never compare addresses across prompts for a learned test.

Use H1 §4's `Profile()` unless fixed otherwise in advance. Build `Library(sorts, tables, definitions, entry)` with entry head `(*entries, answer)`. Require `validate`, `encode(lib, sig, L=profile.L)`, `decode` under the same signature and cap, and byte round trip. Sort **every** table by increasing ordinal tuple before encoding, equivalently stable radix passes from last column to first as in `canonical.py`. Preserve variant, guard, box and port orders. Number new locals by first use. Use reachable structural keys `canonical_skill` with actual boundary sort IDs for indexing, never as the charged image. Emit only reachable implementation records plus required declarations and dependencies, remapping indices consistently. Reserve definition zero for entry. Keep surviving dependencies in allocation order within each namespace, allocating synthesized helpers on completion and appending Sleep helpers in proposal order. For a displaced entry retained as a dependency place it before the other old definitions. Price all bytes including the directory, declarations, arm padding and dispatcher.

For a package covering task set $S$, run the decoded image with `run(lib, prompt, profile=profile, trace_events=True)` on **every occurrence** in $I_S$, their multiset union. Require `status == "success"` and acceptance everywhere. Malformation, exhaustion, inconsistency, stuck or wrong output disqualifies it. Let $B$ be encoded bytes, $T_i$ ticks and $P_i$ peak paper. Require $8B \le \texttt{profile.L}$ (bits). Fix positive rational prices before search. Minimize

$$
J_S = c_B B + c_T \sum_{i\in I_S} T_i
      + c_P \max_{i\in I_S} P_i + c_C \sum_{i\in I_S} C_i .
$$

Space is reusable between exercises. Time and effort are spent each time. Charge $C_i$ by a **fresh** `cognitive_load(result, w_j=..., alpha=..., rho=..., auto_cap=..., prepared=...)` for that run. For reproducible exact comparisons of the executable score, take the exact rational value of each returned finite float before summation. Fix the numeric environment, finite nonnegative weights covering every observed event class, $0\le\alpha<1$, $0<\rho\le1$, and natural caps. Reject invalid parameters. Use scalar defaults and empty preparation as in the runtime unless specified. Any site weights and prepared certified skills must be resolved by a fixed policy against each image's canonical numbering, never carried by stale indices.

* In invocation creation order, mark the first `auto_cap[mode]` invocations of each prepared (canonical definition, ground mask) per exercise. A scalar cap applies per mode. Missing map caps are zero. Count a use even under a marked ancestor. Discount the owner or any descendant of a marked invocation once.
* Use the runtime's event owner. Entry owns its initial dequeue. Call dequeue belongs to the installer, expansion creates the invocation for the selected body with the mask then observed. Synthetic child calls belong to the split installer until expansion. A table has row events and no separate invocation.
* For each dequeue and row probe including failed work, increment the within-run counter for $j=(\text{site},\text{observed mask},\text{kind})$. Add $w_j k_j^{-\alpha}$ times $\rho$ if discounted, otherwise the full term. FIFO interleaving is preserved.

Thus shuffling exercises changes neither counters nor sums. Use increasing $(J_S,B,\text{image bytes})$ to select among verified alternatives on **the same** $S$. Coverage takes precedence during growth. Never freeze partial coverage. After final joint compression choose one minimum visited full package, seal its exact bytes, interface, profile and scoring settings, then evaluate the unseen split once. No transfer observation enters search, budgets, tie breaking, stopping or retries.

## 2. Wake, compress, repeat

Start with no incumbent and an empty ledger. Fix the task order and a nonempty finite budget schedule. Each Wake has one counter shared by reuse, synthesis and counterexample restarts. Verify means §1 on the entire proposed coverage, including every repeated row. Cache by normalized image and coverage under the fixed interface. Record every verified full image, including Sleep trials.

```text
route = public_case(tasks, schedule[0].b)
S, lib = {}, none
for budget in schedule:
    repeat:
        grew = false
        for t in task order outside S:
            target = S union {t}
            reset Wake counter to budget.b
            for candidate in chain(unchanged(lib), reuse(lib,target,t), synthesize(lib,target,t)):
                if Verify(candidate,target) fails:
                    feed failures to active synthesis if applicable
                    continue
                S, lib, grew = target, candidate, true
                lib = Sleep(lib,S)
                break candidate loop
            if S covers all tasks:
                return freeze(minimum full image in ledger by §1)
    until not grew
report uncovered tasks and all truncations
```

Use lazy concatenation with the selected route fixed for both growth streams. With no incumbent the first two streams are empty. Stop the candidate stream at counter exhaustion. Keep existing branches when filling a disjoint public case. Otherwise solve on the union, exposing the old implementation as immutable callable definitions with indices relocated. The old entry can itself be called as a private definition. No hidden router survives packaging. Rebuild the index after each installation. Read definition masks from invocations and table masks from dequeue events at their canonical sites. Keep the witnessing package, prompts and run results for each mode. Certify only the observed context and whole-run costs. To claim standalone progress, replay the isolated wiring separately. Index other masks as unproved possibilities.

Give public routing a separate one-time allowance equal to the first Wake limit. A single task starts without routing. Exclude the answer. Scan unary input formals `(i,)` in increasing index order, then distinct Ref input pairs `(i,j)` with $i<j$ lexicographically. Charge each tuple and candidate partition. Unary Ref has no legal guard. Require one occupied cell per task and no shared cells. For Ref pairs use SAME then DIFFERENT. For atoms or tags skip overlapping task observation sets. Try naming every task, then exempting one task at a time in task order. Each named set must be a singleton. Emit named cases in increasing ordinal order, with at least one explicit case and every named value (including Label and global tag) below 256. Whenever the names do not exhaust the declared sort, append operand-free ELSE for the exempt task or, if unobserved, an empty ELSE clause `{}`. Reject more than ten arms.

Prefer fewest total arms including unobserved ELSE, then tuple scan order, then §4 Step 3 guard order on that tuple. Use only public observations and task membership. Report truncation. Use the best visited separator, or the union rule if none qualified. An unfilled branch is an empty conjunction with the answer unbound, hence stuck at entry. It confers no coverage. This optimization can miss cheaper joint solutions.

**Counterexamples.** For a fresh solve start with the first row per requested task in fixed inscription order (structural preorder with record order and ordinal fields, absent first, solved spelling as last key, include all ties). For a disjoint new arm request only its task, retaining existing branches unchanged. For a union solve request every task in the union. Send each subgoal only its active environments. Check every completed candidate against all rows of the proposed coverage, retaining multiplicities for pricing. Only operational or predicate failure counts as a counterexample, even when a solved spelling differs. Add **all** failing rows to active set $A$. If it grows, rebuild behavioral classes, demanded values, inferred tables and partitions from scratch on the larger set. Otherwise block that image and resume the next derivation. Keep the work counter across rebuilds. With predicate-only rows cache emitted candidates and failed tests, never infer a particular required value from rejection. A failing row is never silently waived. The working set saves synthesis work only.

## 3. One-box reuse before invention

Index completed definitions by `(canonical_skill(lib, index), boundary_sorts)` and tables by ordered sorts and sorted tuples. Keep observed masks separately. Generate wirings lazily at each site. A table gives a TABLE, a completed definition a CALL. Use ground sources common to the batch (including public case operands), and distinct unknown cells for the demanded results. Require every result to occur. Sources may be unused. A ground check can have no results. For CALL reject any mask missing any formal in `definition.clauses[0].guard.wires` before generating actuals. A lone sleeping call has no producer to wake it.

1. **Tier 1** uses pairwise distinct actuals drawn only from compatible ground sources and demanded cells.
2. **Tier 2** additionally permits repetitions and fresh unknowns. Enumerate only vectors with a repetition or a fresh local. Introduce fresh classes by first occurrence, reusing only same-sort classes.

Finish Tier 1 across records before Tier 2. Within each tier take tables then definitions by index, unobserved masks before observed, then increasing mask (bit zero is port zero). Freeze mask history at Wake start. Traverse ports left to right, trying compatible source positions, result positions, existing locals and one new local in that order, respecting the mask. Charge §4's shared counter for each record, mask and attempted vector prefix, including rejected choices. A complete vector's last charge includes one batch probe. Never materialize a Cartesian product. No tier runs past exhaustion.

At task level `reuse(lib,target,t)` installs the wiring in entry and probes with unknown answer on every row of `t` for a disjoint arm or every row of `target` for a union. Verify always replays the entire target. At fragment level probe with givens only, repeating on newly exposed sources. Require retirement and check available demands. On predicate-only rows require retirement and predicate acceptance of the completed output, with no spelling demand on intermediate wires. H1 filters repeated wires and ground columns and merges unanimous columns. A successful probe uses exactly that box at the site.

## 4. A single search over open clauses

A search state contains an ordered partial clause graph with typed cells, a vector of active environments, outstanding value or success/clash demands, and one open recursion target, the current entry. Separate **given** from **wanted** values. Never feed a wanted answer to the executing entry. For discovery only, propagate ground demands backwards through equality, constructors and known finite supports. A forced clash prunes that completion. Unknown remains unknown. Construct syntax as holes close, allocating shared producers just once. In particular a requested answer field can be wired directly to an existing local.

Use a finite budget $(d,h,g,b)$ per Wake and a separate Sleep proposal budget. Here $d$ is maximum producer depth between entry calls, $h$ maximum nesting of new definitions along a synthesis path (including entry), $g$ maximum new boxes per proposed graph across new definitions, and $b$ bounds elementary search expansions. Count each attempted typed extension, partition, mode wiring, recursive binding and CSP branch, including rejected ones. Report truncation distinctly from exhaustive failure. Charge before work, including partial generator choices, failed probes and recursive restarts. A charged final choice may finish its batch and verification. In Sleep bound graph alignments and CSP branches too. The examples use $(8,8,64,100000)$ and 100000 Sleep expansions per round. These are search parameters, never runtime permissions. Increase budgets between stalled passes if configured. Apply H1 formation bounds immediately, including 8 ports, 32 wires and 16 boxes per arm, 10 arms, byte operands, anchored sorts, productivity, strata and actual image capacity.

### Producers and observations

Use a forward observation table for each fixed batch, ordered typed interface and partial clause context. Seed the empty prefix with all given wires in wire order at depth zero before generating any boxes, including zero-input primitives. Each added box has depth one plus the maximum depth of its inputs (zero for the empty maximum). Expose its fresh outputs together. Keep depth at most $d$. Share identical producers on identical actuals. Count only the union of dependencies used by a completion, once each. A free field can use a producer wire directly. A distinct pinned result needs a producing port or a copy.

For a closed producer with fixed given ports evaluate on **all** active environments. For discovery use H1’s offline FIFO transitions with a fresh profile allowance per environment. Follow `execute` through prompt allocation, then in place of the entry call install the ordered fragment directly in a fresh root frame with one pinned cell per distinct boundary wire. Import the given values in wire order as inputs, preserving Ref ordinals and aliases. Leave locals unpinned. Dispatch through split returns until clash or quiescence. Require an empty store and all requested ports ground, reading them directly without emission. A no-output test needs only the clear empty store. Reject an exhausted probe as inconclusive. Only the real package earns acceptance.

Key successful, fully retired producers by ordered interface sorts, input mode and alias context, output sorts and the exact ordered vector of output tuples. Compare trees by structural unfolding including tags and typed leaves, never host `Term` identity. Compare two Ref observations at the same row by occurrence identity. Multi-output observations include all exposed ports together. Maintain the structural provenance of available proper subterms for recursion separately. Do not equate residual constraint stores by their known columns. Open constraints retain syntax and domains until grounded or discharged. A closed test can instead key on its full success/clash vector, with stuck and abort kept distinct from clash.

For a fixed pool of producers, order the queue by incremental encoded bytes (including arm packing and newly reachable records once), then added box count, then first-use syntax order. Generate siblings in syntax order. Pop the minimum, probe it and admit only the first success for each key. Only admitted entries feed further extensions. Enqueue all eligible one-box extensions before the next pop. Appending a packed box strictly increases bytes in the fixed context, so no later candidate can improve a settled key. Suspend the queue across goal backtracking. A changed batch starts a fresh table. Charge extensions at generation. If generation stops mid-list, report truncation and do not pop from an incomplete queue.

In Step 2 generate projections in parent wire order and elementary observations in opcode, auxiliary and port order. Settle each breadth-first projection frontier with earlier layers fixed as givens. Number the retained projections in parent wire order. Settle one-box observations on the resulting wires by the same rule, then visit survivors in agenda order. Step 4 starts from the original givens and uses one queue across sizes, including projections among its extensions. Keep these pools separate so a shortcut tried early cannot preempt a cheaper join. The agenda below orders attempts to satisfy a goal from settled entries. It never replaces a representative.

This observational equivalence is a heuristic even for fully ground fragments. Two representatives can differ on a new row, in sharing benefits, in inverse modes or in paper use. Rebuilding on counterexamples repairs the first distinction on the enlarged set. It does not imply globally cheapest completion.

### Deterministic agenda

Backtrack depth first over the following goal alternatives. Enumerators within an alternative are lazy. On failure resume at the last choice with remaining candidates. Intern identical completed helpers by ordered syntax and actual sort signature. Iterate rows in the fixed order and fields in declaration order. Carry already selected projections into the next field’s givens. For a multi-field demand take the union of selected producer graphs in first-demand order, then install the consumer. Number local wires in box port order. This fixes the traces below.

```text
solve(goal):
    yield matching free wires in wire order
    yield §3 probes on givens, then matching literals
    yield common-root builds via solve on fields in order
    for each breadth-first projection layer including depth zero:
        if depth > 0: yield newly exposed matching free wires, then new §3 wirings
        yield decreasing entry calls on available wires, then elementary observations
        yield direct tables, then Boolean one-box covers
    yield Step 3 cases via solve on occupied arms in guard order
    yield Step 4 forward joins including computed decreasing entry calls
    for Boolean demands yield general lower bodies in box order
```

Each yield streams all alternatives lazily until the caller accepts or the budget ends. Only matching, well-typed completions advance. Use the following rules.

1. A free wire costs zero boxes only where the consumer can take that actual directly. For a pinned result try EQUAL in the elementary layer. For a common solved tree root introduce its constructor and solve its fields. Nullary roots close immediately. With missing solved values skip shortcuts needing complete demands. Enumerate forward outputs and submit them to Verify.
2. Open common-tag ground trees by one projection each (parent wire order, fields in declaration order), through depth $d$. At each layer include earlier wires and require a newly available input for repeated searches. Elementary observations are single primitive boxes (EQUAL through IDENTITY in H1 opcode order), then auxiliary and port order, using unordered distinct pairs for symmetric checks. Try direct tables for enum results and the first split layer for Bool. Include only dependencies actually used.
3. Partition on a ground operand tuple with at least two occupied cells. Order by all demanded root tags constant within cells first (neutral when unavailable), decreasing occupied count, then increasing producer depth, unary before binary at equal depth, then lexicographic wire positions. Use pairs $w_1<w_2$ of Ref wires at depth $\max(\mathrm{depth}(w_1),\mathrm{depth}(w_2))$. On the same operands prefer all observed cases named, then nonempty subsets of encodable observed cases by decreasing size and lexicographic ordinal list, breaking ties by guard opcode. Name only encodable Label or enum atoms or global tree tags in increasing order. Append operand-free ELSE exactly when the sort is not exhausted. For two distinct Ref wires use SAME then DIFFERENT. An unobserved ELSE gets the empty clause `{}` with zero boxes. Use entry’s own guards only for the whole unpartitioned entry on input formals. Otherwise solve the induced subsets with all parent givens virtually in scope and each demanded result pinned as a distinct helper formal from the start. Even a matching parent wire requires an EQUAL to that formal. Include the source in the used context and count each copy in the arm and Step 4 budget. After solving, lift to a helper with discriminant operands first, remaining used context once in first-use order across ordered arms and ports, then demanded results. Reject above eight ports. Pass parent locals as actuals and keep their producers outside. No claim extends to unobserved cells.
4. **Bounded joins.** Extend the empty prefix and each settled prefix by `LITERAL`, `CONSTRUCTOR` build/projection, `LABEL`, `LINK`, `IDENTITY`, existing `TABLE`, and completed `CALL` boxes (excluding `EQUAL`, since copies are handled at completion below). Order syntax by opcode, auxiliary, increasing ground mask and port vector (available wires by number, fresh outputs by first use). Require ground sources including guard operands, at least one fresh output and full retirement on the batch. Key a prefix on **all** its exposed outputs in introduction order. Also enqueue decreasing entry calls on tuples using at least one computed input when every smaller answer is known. For discovery, substitute these tentative values at the call outputs and probe subsequent boxes on those givens. Keep the CALL in syntax, depth and cost. Only full replay can establish retirement of the recursive program. A call requiring a new demand is a terminal attempt.

   Before extending each settled prefix (including the empty one), try completions by exact total box count from the prefix length through the remaining $g$. At each size try result tuples by wire number, then decreasing call completions on computed tuples, a final new direct table in column order, the latent pair below and Step 3 cases on newly computed discriminants. These cases are the only helper cuts here. Restrict the original arm demands to each cell. Wire fresh producing ports directly to pinned results where possible. Require connected dependency closure. Count the prefix, all copies, one box for a terminal call, one box for a direct table, two for a latent pair, and the helper call plus all newly installed arm boxes for a lift. Reject unused prefix boxes.

**Recursion.** Within a selected entry arm, including its lifted subgoals, the sole recursive target is entry with its original input sorts and answer sort. Step 2 first tries replacing one tree input by a projected strict subterm of the same sort while preserving all other inputs. Then try remaining available input tuples. Step 4 also tries tuples built by its producers, including a table-computed enum or a rebuilt smaller tree. Within each group use lexicographic wire order. On every active row require strict lexicographic decrease from the enclosing entry inputs in (total ground tree size counted by constructor occurrences, enum input ordinals in formal order). For a known smaller input in the same public environment—including read-only solved training rows of frozen arms already covered in $S$—use its solved result as a tentative observation. Index by raw records and typed ground inputs, never row number. For a terminal call require matching result sort and compatibility with any wanted vector. For a missing pair require a concrete demand. Post it on entry and route by its guards. Missing-pair posting targets only mutable occupied arms of the current solve (pending, open, or completed within this solve); reject any missing-pair insertion that routes to a frozen arm from earlier Wake coverage, an unfilled arm for an uncovered task outside `target`, or an unobserved `ELSE` arm. If entry has a single TRUE clause with a lifted case, restart that entire clause including the search for the lift. Reject conflicting results for the same key or any cycle without strict decrease. On a new key extend the selected arm’s active environments. For a pending arm queue the pair for its first solve. For an open or completed arm save the proposing continuation, unwind to the selected arm and solve its enlarged batch afresh with the same guards. Preserve the enlarged obligations across this restart, replay later arms in order and process the next new key in row order. A matching memo hit needs no restart. Trail the insertion at the proposing choice. If re-solving fails, restore the previous obligations and resume after that choice. Keep only obligations justified by the final calls or original rows, checking the selected graph on all of them. Never compile a lookup of these examples. The emitted instruction is an ordinary call. Reject unconditional cycles and any split cycle or split depth above two. The decrease test guides discovery. Only actual bounded replay proves operational success on the slice.

### Finite relations

For a proposed table occurrence with ground input and demanded output columns, collect the distinct required **full tuples**. In the direct case this union is the unique inclusion-minimal relation containing the observations. Reject incompatible repeated ports and any input with conflicting required outputs in the proposed functional mode. Recheck unanimity under every requested mask. For a varying single output skip constant input columns, which cannot distinguish two rows. Try subsets of distinct input wires in increasing cardinality then wire order, results last. Allow zero inputs only for constant demands. Columns must be enums, never Label, width 1–5 and rows 1–200. Materialize exactly the sorted union. A later counterexample can force another row.

**Latent pair.** For one demanded enum result try two occurrences of one new table in an already selected arm. For each width 2 through 5 use the demanded enum sort for the latent wire. Choose a ground input list of enum wires of width minus one in lexicographic wire order with repetitions allowed, then a second input list with one position filled by the latent wire (position first, then remaining ground wires lexicographically with repetitions allowed, matching the first list’s sorts). The first occurrence produces the latent value, the second the answer, so both last columns and the replaced position must have that sort. Direct templates above cover widths 1 through 5 (width one for a constant with no inputs, after literals). No guard depends on a CSP variable.

Use one latent cell per active environment and a membership bit per possible ordinal tuple, at most $10^5$ bits. For each cell value form its two required tuples. Discard values implying conflicting outputs on equal inputs within the pair or against forced rows. Force both bits for singleton cells. Iterate in environment and ordinal order to stability. Reject empty domains, conflicting forced outputs or more than 200 forced rows.

Branch first on the smallest nonsingleton domain (ties by environment), ascending ordinal. Once singleton everywhere, the selected union determines every bit, with all others absent. There is no optional support branch in this fragment. Enumerate feasible unions by increasing row cap 1 through 200, pruning above the cap and skipping smaller and duplicate leaves. Within a cap use depth-first branch order. Replay concrete solutions, continuing on failure. Truncation gives no minimality certificate.

### Scoped Boolean demands

For a Boolean vector still unexplained, introduce `split R(xs; z)`. Try Bool as witness sort first, then other available enums by sort index, then fresh enums by cardinality 1 through 10. Synthesize a strictly lower head on up to seven context wires followed by the witness. On positive rows require some child to finish clear with no boxes. On negative rows require **every** child to clash. A stall is no refutation. An earlier stall with a later success is allowed. Exhaustion aborts the entire attempt.

For the first layer partition the lower head on its witness atom. Build the same chart of one-box ground tests on the context, including equality, literals checked against ground cells, constructor checks and available relational boxes. Require every port to be an already ground context wire, with no fresh locals. For this layer use witness-independent arm bodies, distinct same-sort pairs for equality, and only tests with a nonempty positive success set and clashes on all negatives. Settle one-box tests by the observation rule, breaking syntax ties by Step 2 primitive order then §3 relational order. Visit survivors in that test order. In increasing test order try covers of the positive rows by at most the witness cardinality many tests, increasing number of tests then lexicographic combinations. Bind in order to successive atoms, repeating the last for surplus cases. Pass only the union of used context wires in first-use order. This is a demand-driven join of ordinary guarded arms. Run the resulting split on the whole active vector. A child has fresh ground cells and exports only the Boolean through H1's split rule.

For general lower search enumerate bodies $R(\vec x,w)$ by increasing box count from one, then witness sort $E$, context subset size, context positions and ordered syntax (TRUE first, then formal operand tuples lexicographically with $i<j$ for Ref pairs, then guard opcode and lexicographic nonempty subsets of encodable atoms or tags, arm lengths lexicographically, then opcode, auxiliary, port vector). Use one head, ground context plus witness, no output, conjunctions of primitives, known tables and completed legal calls with typed locals numbered by first use. Use increasing named cases with ELSE exactly for a nonempty complement, and SAME then DIFFERENT for Ref pairs. Allow witness-dependent checks. Apply LITERAL only to wires whose sort is already anchored by formals or preceding typed incidences, including through equality. Evaluate each fixed body on every active row for every atom in $E$ with fresh cells. Require clash for **all** atoms on each negative row and clear empty-store success for **some** atom on each positive row. A stall proves neither. This takes $O(|E| n)$ bounded child evaluations per body without enumerating assignments of witnesses to rows. Probe abort is inconclusive. Replay the actual split with H1 short-circuit order and resource limits.

## 5. Sleep and its proof obligations

```text
Sleep(lib,S):
    index(lib)
    repeat:
        reset round counter
        best = lib
        for move in concatenation(Factor(lib), Consolidate(lib), Extract(lib)):
            if certified(move) and Verify(move.image,S) passes:
                if J(move.image) < J(lib): best = min(best,move.image) by §1
        if best == lib: return lib
        lib = best
        index(lib)
```

Charge each subset extension, alignment, family extension, permutation, proof branch and proposal before attempting it. On exhaustion end the stream, discard any incomplete proof, report truncation and decide using completed trials. For consolidation take definitions before tables, keeping the earlier record. Visit pairs by index and permutations lexicographically. For extraction take connected cuts by decreasing size then occurrence order.

**Alignment.** Scan actual arms in definition and clause order. For Factor take sizes descending, then seed pairs in occurrence order (definition, arm, box). Require box-disjoint occurrences from the initial seed pair through every growth and family extension. In the same definition and arm their box index sets must be disjoint. Match identical opcode, auxiliary and ordered port sorts. Grow paired connected subsets by matching incidences from the same selected box position and port to the same incoming port of a matching new box on both sides. Enumerate edges by selected position, outgoing port, incoming port and box indices. Preserve clause order under the pairing. At the requested size retain every distinct pair of ordered index lists once. Extend to larger disjoint families in occurrence order by intersecting their shared port incidences, requiring the common graph to remain connected. Visit extensions before their own prefix in depth-first order, siblings lexicographically. Extra site-specific equalities go to the alias check below. Thus a link from port 2 to 1 cannot match a link from 1 to 2 merely because the opcodes agree. For single-site extraction enumerate connected subsets by increasing index lists within size. Every proposal requires formation, capacity, the relation certificate below and renewed §1 replay.

**Generalize and Factor.** For each aligned port position form the vector of original wire IDs, one component per occurrence. Equal vectors share one template variable. Distinct vectors stay distinct even if their components agree at some sites. Require common sorts. Mark a variable exposed if any component is pinned, used outside its cut (including guards), or identifies two distinct template variables at that site. In the latter case expose both to restore the alias. Hide every other variable. Require the template connected after generalization, with at most eight exposed wires. Order boundary classes by first use **outside** the cuts, scanning sites in order, formals first, then surviving boxes in clause and port order. Append all remaining exposed classes in template incidence order, including wires shared only between disjoint cuts in one arm. Generalize is a proposal for sharing, never permission to weaken a constraint.

Install one true definition with this boundary. Substitute one call at the first selected position per occurrence. Map each formal back to its component. Thus `F(x,x)` and `F(a,b)` can instantiate the same two formals. If a component is purely internal here but exposed elsewhere, give it a fresh local here, **one per original wire across the entire arm**, preserving all aliases. This includes outputs unused by this caller. A dead local still participates in propagation. No caller can omit a constraint. Check by expanding each substitution and comparing the original incidence graph up to private renaming and conjunction order. Reject if the check fails.

For any fixed interpretations of referenced relations, inlining this fresh definition recovers precisely the old existential conjunction by reassociation and renaming. Repeated actuals impose exactly their original equalities. Unused results become existential again. For recursive contexts the new helper equation defines its interpretation uniquely given the old symbols. Substitution gives an order-preserving correspondence of fixed points within a positive stratum, hence the same least solution. Respect lower strata and reject any invalid dependency change.

**Mode consolidation.** Try equal-arity sort-preserving boundary bijections between definitions, rewriting formals, guard operands and all caller actuals consistently. Require identical ordered bodies after renaming locals and matching dependencies. For cycles require a consistent simultaneous matching of the recursive equations, checking every paired body once. At each newly paired dependency try sort-preserving bijections consistent with the call’s actual mapping in lexicographic order of the image of the formal list. Backtrack over ties from repeated actuals and reuse the chosen mapping on every revisit. If either paired definition is a split target, keep the last witness port fixed. Keep the public entry order fixed. Likewise merge tables whose sorted tuple sets coincide after column permutation. Substitution is a renaming or identification of identical equations. Equivalently each finite approximant from bottom agrees under the pairing, so least solutions agree. Coincidence on training vectors alone cannot certify this move.

**Exact table extraction.** Consider a connected cut with one to five enum boundary variables, all cells enum, using equalities, literals, known tables and acyclic positive calls with true or atom partitions in this fragment. Order the boundary as for Factor. Exclude split, recursion, public observations and other sorts from this certificate. Initialize full enum domains. After each refinement intersect equalities and literals, discard table rows unsupported by domains or aliases and intersect each column with surviving projections to a fixed point. Prune inconsistent branches.

Enumerate boundary assignments outermost, branching on the smallest nonsingleton boundary domain, ties by boundary order. For each fixed assignment inline calls depth first in box order with fresh locals, branching in clause order on feasible guards including the exact ELSE complement. For each fully expanded alternative branch on the smallest nonsingleton internal domain, ties by first use. Traverse domain branches depth first in ascending ordinal order. Stop all alternatives for this assignment at the first verified complete internal witness. Certify absence only after exhausting every branch for that assignment. Collect distinct boundary tuples, pruning already witnessed projections and stopping on the 201st distinct tuple. Only a completed search with 1–200 tuples qualifies. Use the first table by index with identical ordered sorts and rows, otherwise emit the sorted result. Replace the cut by one table box at its first position.

Every filtering step retains every solution. Branches cover all remaining values, and a checked leaf satisfies every conjunct. Existential projection therefore gives exactly the collected relation. This proof includes tuples never observed in training. Search can still be exponential on weak constraints.

**Why both gates matter.** The rewrite arguments establish equality of projected entry relations before and after each Sleep move. H1 §3 then preserves each initial relation through its own run, including both split polarities. Successful termination with pinned ground answer and empty store proves that the projected relation there is exactly that singleton spelling. Thus each accepted rewrite preserves the training spelling and its admitted meaning. Replay is indispensable because existential equivalence does not guarantee retirement, timing, space or cognitive cost. Wake inventions, including inferred minimal tables, have only the verified training guarantee. They make no claim of equivalence off that slice.

## 6. Two traces

Use the budgets in §4, default H1 profile and cognitive parameters, and
$J=B+\sum T_i/10^6+\max P_i/10^4+\sum C_i/10^3$.
These are illustrative prices. The counts below trace individual choices by hand. They do not measure total search debits or establish budget sufficiency. Resource figures come from encoding, decoding and executing the displayed networks in H1.

### A. A relation used in two directions

Use `EnumDecl(3)` at 3, entries `(Bool,3,3)`, answer 3, no records. Write the data arguments $a,b$ and answer $z$. The two training slices have public first atom 0 (Give) and 1 (Find), in that task order. Give's solved outputs by increasing $a$ (rows) and $b$ (columns) are

| $a$ | 0 | 1 | 2 |
|---|---|---|---|
| 0 | 1 | 2 | 0 |
| 1 | 0 | 2 | 1 |
| 2 | 2 | 0 | 1 |

Find's training pairs $00,01,12,22$ have outputs $2,0,1,0$. At $00$ the identical data require 1 and 2 respectively. No mode-blind deterministic entry can fit. Even the second and third columns of the relation have different roles.

1. The public Bool separates the slices. On Give's first row $00$ neither wire gives 1. A literal 1 fails six of nine rows. Add all six. Neither unary projection determines the answer on these seven rows. Of the two unary input subsets both fail, the sole binary subset works. The sorted table of seven triples misses $121$ and $221$ (digits denote $a,b,z$). Both missing inputs clash on full replay. Add both, rebuild, and the nine triples now pass all nine. Sleep indexes this table $R$ with observed mask 3. A single table box has no profitable cut.
2. Find's unfilled arm is stuck. Among the six distinct full-data wirings of $R$, the first untried mask is 5. Its first source order gives **$R(a,z,b)$**. The batch probe passes all four Find rows. Verify passes those four and all nine Give rows. At $00$ only $(0,2,0)$ survives. The middle port becomes 2, the table retires. No fresh synthesis runs for Find. Only this permutation passes all four Find tests among the six. The joint entry has just the two atom guards and one table occurrence per arm. The differing actuals share one table. Wrapping these single boxes increases cost.
3. Freeze the 53-byte image at 12,226 training ticks, peak 144 and total load 143. On the five unseen Find inputs $02,10,11,20,21$ it emits $1,0,2,1,2$. Each is the unique middle atom in the corresponding support. Transfer here is to new prompts in a previously sparse mode of a fully observed finite relation.

### B. Structural recursion with an existential test

Use one tree entry of sort 3 and answer sort 4. The charged declarations in order, with global tags in declaration order starting at zero, are

```
3  End | A(5,3) | B(5,3) | C(5,3)
4  Done | A'(Bool,Ref,4) | B'(Bool,Ref,4) | C'(Bool,Ref,4)
5  U(6)
6  V(7)
7  W(8)
8  Quad(Ref,Ref,Ref,Ref)
```

Every prompt has four records with label 0 and no slots. Abbreviate a payload by the fields of its wrapped Quad. Use $N=0123$, $L=0023$, $R=0122$, $D=0022$. The solved rows consist of End → Done, and for each tag A, B, C the four singletons $N,L,R,D$ plus the two-node input $N$ followed by the cyclic next tag with $L$. The solved output has corresponding primed tags ending in Done. The first fields by payload are $0,1,1,1$ respectively, and the Ref field copies Quad position 1, 2, 3 respectively by input tag (one-based). These descriptions specify the rows only.

1. End alone yields Done. All 15 other rows fail that constant. On rebuilding, four different answer roots rule out one constructor. No given answer wire exists. The sole initial discriminant is the input tag. Its full four-cell partition gives sizes $1,5,5,5$ and fixes the answer root in each. Each nonempty-list arm now demands three fields.
2. In each such arm five input projections expose the tag fields, U, V, W and Quad fields $x,y,u,v$. Tail tags vary. Neither Boolean constant fits. The six unordered distinct Ref identity tests in order $xy,xu,xv,yu,yv,uv$ have positive supports $\{L,D\},\varnothing,\varnothing,\varnothing,\varnothing,\{R,D\}$ on these rows. Both $N$ rows are negative. There are no exposed enum inputs. No single atomic test fits.
3. Try Bool witness. For a one-box lower arm, the six Ref equalities give exactly the two useful supports above. Common-tag checks cannot refute both negatives, and the End tail check succeeds on the singleton negative. There are no other distinct equal-sort tree pairs with useful support (the whole input and its strict tail cannot be equal). Two singleton covers fail, the sole two-test combination covers. Intern the resulting lower definition once, here called Q. Its head takes four Refs and Bool. Guard 0 checks $x=y$, guard 1 checks $u=v$. On $N$ both children clash, giving false. On $R$ the second succeeds after a clash. On $L,D$ the first succeeds. This is eight child attempts per five-row arm at the outer node.
4. The Ref field matches one of the four projected wires, distinguished already on $N$. For the last field the unique smaller same-sort projected input is the tail. Its responses are present as End and a next-tag singleton. One back edge fits all five demands per arm. Build the primed constructor with the three results. In total there are three recursive sites, one shared lower definition and 18 non-End activations across training including nested calls.

Before Sleep the three guarded arms differ in their outer tags and selected field. In box order they open the input, project U, V, W, Quad, run `split Q(x,y,u,v;b)`, call entry on the tail and build the primed root. End builds Done. The five common connected boxes between the input projection and recursive call form a chain. Its 15 nonempty intervals are the possible connected cuts within that chain. The whole chain wins. The records in allocation order are entry, Q and F. The first arm exposes $p$ in the input box and $b,x$ in the output box. The next two add $y,u$ in order. Thus the helper boundary is $(p,b,x,y,u)$.

```
F(p,b,x,y,u) = [true] {
    U(p;s) V(s;t) W(t;q) Quad(q;x,y,u,v) split Q(x,y,u,v;b)
}
A arm: A(i;p,j) F(p,b,x,_,_) entry(j;t) A'(o;b,x,t)
B arm: B(i;p,j) F(p,b,_,y,_) entry(j;t) B'(o;b,y,t)
C arm: C(i;p,j) F(p,b,_,_,u) entry(j;t) C'(o;b,u,t)
```

Each underscore is a separate fresh local. The shared boundary is the union of needed results. $v$ stays private in every occurrence. The two result columns below cover **all 16** exercises with identical outputs.

| Measure | Inline | Factored |
|---|---:|---:|
| Bytes | 202 | 191 |
| Total ticks | 62,090 | 66,914 |
| Maximum peak paper | 680 | 752 |
| Total load | 248 | 269 |
| $J$ | 202.378090 | 191.411114 |

The call costs more work. Its byte saving pays for that work at the stated prices. The next shortest three-site interval extraction uses V through split at 197 bytes. Freeze the factored image. The unseen list A($R$), C($N$), B($D$) produces preorder `(5,1,0,7,0,2,6,1,0,4)`, including a false result at the middle node, in 11,070 ticks with peak 872 and load 44.

## 7. Limits

For $n$ active rows and $m$ available typed wires, an arity-$r$ extension can require $O((m+r)^r)$ assignments before typing and symmetry pruning, $r\le8$. Charge actual propagation per row, including up to 200 table rows per firing. Hashing observations costs at least the inspected value volume. A single sort with $v$ possible observed values can already have $v^n$ distinct scalar behaviors. Decomposition pays per demanded field until ambiguities force joins. Guard subsets, covers, graph alignments and latent CSPs can all grow exponentially. Even one 16-box arm admits up to 65,535 nonempty subsets before connectivity filtering. Direct table construction for a fixed fully specified wiring takes linear work in observed tuple volume using bounded radix sorting. Finite extraction is exact only on completed searches. An unconstrained projection may have essentially no pruning.

Step 4 omits arbitrary helper cuts, fresh latent sorts, multiple unknown tables, latent guard choices and negative or split constraints over unknown supports. Wake recursion targets only the current top-level entry. Its decrease measure does not cover recursion along Ref links. General lower search does not invent nested heads. For fixed available wires and complete mode iteration within budget the first passing direct wiring is found if one exists. For fixed fully observed table calls the union argument settles the minimal rows. Neither result extends to arbitrary recursive programs. A sparse predicate, long unobserved recurrence, dependence on residual propagation, or a global invariant with no useful local observations can exhaust the budget. At most the number of training rows many strict active-set enlargements occur per solve. Each successful growth covers another task. Sleep descends strictly through finitely many bounded images. With the stated finite schedules and terminating offline tests the procedure stops with one verified image or an explicit failure. No completeness, global MDL optimum, human calibration or unseen correctness follows from that termination.
