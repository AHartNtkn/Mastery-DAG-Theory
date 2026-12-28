# Competition from overlapping Ink cues

> **Do not extend the Ink machine.** It departs from the approved model of a skill. [This model is being replaced](../results/ink-cognitive-control.md#this-model-is-being-replaced).

**Draft research note.** At a read or recall, count compatible competitors at each positive support threshold. A response's support is the greatest number of sampled facts shared with any one of its compatible cues. Also count the distinct competitors suggested by each sampled fact. A partial match contributes to the price while exact eligibility still governs recall. An intention can settle the chosen response while leaving competition in the read.

This is an approximation for a fixed memorized repertoire. [Experimental evidence](ink-retrieval-evidence.md) supports testing interference from a recurring stimulus despite a different task or a conflicting instruction. It does not establish the units of interference, equal strengths for memorized associations, or a lasting association to every incidental detail. [Earlier Ink assessment](../results/ink-mastery-and-comparison.md) uses one open cue and charges per visited program. The [Lean control model](../results/ink-cognitive-control.md) measures overlap at each directed read and recall.

## The information available at a decision

An observation is a finite partial assignment of values to roles. For a local Ink read, a role is a relative site and a value is a glyph or a sampled blank. An unsampled site has no value. Reading the same fact twice gives one pair in the assignment. Its two readings can still take time. Testing occupancy on a sampled glyph does not produce another observation.

A memorized association $(C,h)$ consists of a nonempty observation pattern $C$ and the consequence $h$ learned in response. The finite relation $M$ contains all such associations exposed by the acquired transitions, including internal ones and those outside the intended method. A positive occupancy test contributes a case for every glyph. A fixed fallback such as declining a failed requirement contributes no learned case. For a table with operands, expand each supported input tuple with a uniquely determined result into its operand facts and the corresponding write followed by its acquired continuation. Checking that the target is fresh before the deposit is a physical precondition. It supplies no operand association. A blank *used as a cue* counts like any other value. A color used for recognition can be associated with a response even if an independent correctness proof shows the color redundant. Neither a relevance annotation nor a proof that a competitor will fail changes $M$.

A consequence is the commitment made now. It includes the actual control that will be entered, as well as any resolved action. For charging interference, compare the acquired terms structurally after replacing every lookup table by its unanimous dispatch. The dispatch retains the target, ordered operand sites and the partial map from tuples to their unique answer. Rows on a conflicting tuple add nothing to that map. Preserve movement, orientation, the written control around each lookup, and the acquired targets of calls. Include a return destination if the choice stores it. A return to an already fixed caller carries no fresh choice of caller. Returning, halting successfully and declining have different effects. Two ways to halt successfully without any difference in action or remaining control are one consequence. Administrative names, proof terms and packaging have no role. The pricing key is derived from the written command. Execution and recall retain each raw choice, and exact acquired call membership, capacity and study continue to use the written terms.

Two lookup arms can share a successful row and disagree only on proposals for a conflicting row. Their unanimous dispatch gives the same pricing key. Applying any common response key to acquired and selected responses can only weakly lower the compatible support counts at every positive threshold, as well as the individual thresholds. For compatible support, aliases combine by taking the maximum of their supports. Combining evidence across different underlying cues could instead increase support when two aliases merge. Injective keys preserve the profile. [Lean overlap theorems](../../../src/lean/InkOverlap.lean)

Distinct acquired commands can still have identical completed graphs. [Entry recall](ink-indexed-recall.md) explains why completed graphs lose information about starts.

A lookup resolving to a write and a branch entering that same unconditional write give one pending deposit when target, glyph and acquired tail agree. The instruction that obtained the result has already dispatched. Both still have to check freshness. A lookup without a unanimous result is stuck, whereas a failed requirement returns a decline that a caller can handle.

For this measurement two presentations agree when they give the same relation, observation and selected consequence, up to a common bijection preserving role and value types, control structure and incidence. This is a local comparison. Preparations and whole executions may still differ.

## Two counts

Fix the paid observation $E$. A pattern is compatible with $E$ if it agrees on every common site. Count it as a rival source only when there is at least one common site. Let $A$ collect such consequences and $S_f$ those associated with the observed fact $f$.

$$
 A=\{h\mid \exists(C,h)\in M,\ C\cap E\ne\varnothing,\ C\cup E\text{ is a function}\},
$$

$$
S_f=\{h\mid \exists(C,h)\in M,\ f\in C\}\quad(f\in E).
$$

Here observations are sets of role–value pairs. The controller determines whether a response is licensed. A default decline can occur with no matching association. An automatic recall must have a licensed start with $C\subseteq E$. A shared fact alone can suggest a response but cannot establish that its unsampled requirements hold. The counts by themselves grant no right to select any response. For the actual consequence $a$ record

$$
 n=|A\setminus\{a\}|,\qquad b_f=|S_f\setminus\{a\}|.
$$

For every compatible rival, also record the largest $|C\cap E|$ among its compatible cues. The profile records these positive supports and the positive individual counts $b_f$. Their histograms retain the size of a rival's strongest matched conjunction and the per-fact competition. They omit which facts supply each rival's support and which weaker cues also suggest that rival. Additive pricing assumes contributions from both views of the same memory. A charge does not supply the learner with unobserved facts or possible paths.

The per-fact count is deliberate. An indicator for *any* overlap would already be on for every entry in a two-by-two table of distinct results. Even counting the union of partially supported alternatives loses every additional color effect if the same alternatives share a blank. Dividing matches by cue length lets extra discriminating copies dilute existing support. The counts above have none of these properties. They identify every consequence at most once per fact, irrespective of the number of supporting patterns.

The flat compatible price is one instance. More generally, charge $\sum_h u(\mathrm{support}(h)) + \sum_{f\in E}g(b_f)$ for nondecreasing curves $u,g$ with $u(0)=g(0)=0$. The example below uses $u(j)=r$ for positive $j$ and the illustrative real-valued $g(b)=s b/(1+b)$. Lean's admitted prices are natural-number valued, and every admitted law gives zero charge at the zero profile. Nothing in the evidence fixes the curves.

For finite traces, count separately at each positive threshold how often a compatible rival met it and how often an individual fact's count met it. These totals are weakly smaller exactly when the additive charge is weakly smaller for every admitted pair of monotone natural-number curves. The increment of a curve at each threshold gives its multiplier, and a single step curve detects a violation. This compares fixed traces on competition alone. A curriculum comparison uses one shared law. [Trace comparison](../../../src/lean/InkOverlap.lean)

## What changes the assessment?

Assume enough sites, glyphs and rows. Write a pattern by listing its values in fixed site order. Each row specifies the whole association relation at this comparison. Unless stated otherwise every result is a different consequence and the intended response matches. The counts are local examples over the relation. Each distinct consequence can be a different write followed by halt. The last column uses the illustrative price.

| Learned alternatives and observation | Compatible rivals $n$ | Positive counts $b_f$ | Surcharge |
| --- | ---: | --- | ---: |
| 100 distinct unary cues, read one | 0 | none | 0 |
| All pairs from two ten-glyph fields, read both glyphs | 0 | 9, 9 | $1.8s$ |
| Same pairs with one common blank explicitly included in every pattern and read | 0 | 9, 9, 99 | $2.79s$ |
| 100 consequences on the same unary cue | 99 | 99 | $99r+0.99s$ |
| $(R,1)$ and $(B,2)$, read $(R,1)$ | 0 | none | 0 |
| $(R,1)$ and $(R,2)$, read $(R,1)$ | 0 | 1 | $s/2$ |
| $(R,1)$ and $(R,2)$, read $(R,1)$, both lead to the same consequence | 0 | none | 0 |

In the second row, each glyph at its own site supports the selected response and nine others. A repeated glyph at a different site alone supplies no match. Packaging the rows as separate facts or a table leaves both counts fixed when it preserves the acquired responses. Changing the continuation, combining identical outputs with identical continuations, or moving the decision to another read changes what is in memory. Multiple supports of the same consequence contribute once at each fact and once at most to the compatible count.

**Prompts and intentions.** If $R$ is the stimulus and the number is the task prompt, the penultimate row captures a common stimulus despite conflicting prompts. A held pointer to a particular procedure is control, so it never supplies a common observed fact across a hundred unrelated stimuli. With two learned unary cases $R$ leading to different outcomes, a pointer choosing one leaves one compatible and one individual rival. If the prompt itself is an observed operand, the prompt can also retrieve a response. Interchanging which site carries the prompt leaves the counts unchanged under a common exchange of roles.

An observation retained as evidence would keep its role and value. Sampling the same two sites in either order before one decision would yield the same counts. In the controller with no retained field across decisions, a first read can instead install control for a second read. Now there are two assessments. For example, read $1$ or $2$ first and enter the corresponding test of $R$. The first read has disjoint cues. The second has two unary $R$ associations and costs $r+g(1)$ in rivalry. Reading the pair at once costs $g(1)$. Reversing the stages can genuinely change the memory. A single $R$ case leading to a test of $1$ or $2$ has no competitor at either read. This last comparison assumes only those cases are learned in each variant and concerns rivalry alone. It depends on where the decision is made, even if the final boards agree.

**Shared prefixes.** Compare two positive requirements for red, followed respectively by east then north and east then south. At red both acquired residuals match. A directed call to the first still has $n=1$ and $b_{\rm red}=1$, costing $r+g(1)$. Make the second requirement blue and both numbers fall to zero. If both red continuations are east then halt, the counts are also zero.

In the red and blue pair, direct execution of the blue requirement on red takes its fixed decline. The red route now competes with that decline, costing $r+g(1)$. There is no learned red case from the blue requirement itself. If an explicit branch instead memorizes a red case leading to decline, that decline competes even when the first procedure is directed to take the north route. Both readings distinguish a learned instruction from the machine's fixed fallback.

Factoring out a common east step is genuine sharing only if the machine takes it without recording which of the two tails to use. The remaining decision must then be executable from available evidence and control. No set of matching tails survives as an unpaid address. In the [unused sweep bodies example](ink-prefix-recognition.md), $2^d$ residuals with distinct final writes selected on the same first observation already give at least $2^d-1$ compatible rivals at that read whether or not their unused bodies differ. The count can overstate competition between aliases differing only in dead code. It does not compare residuals by their future paths.

## Padding and new cues

With fixed $a$ and $E$, enlarging $M$ cannot lower any support threshold count or individual threshold count. Common renamings preserve incidence. Adding an already present pair changes nothing. These statements apply at a fixed decision. A change of memory that removes associations requires separate scrutiny.

* Appending a common constant at a fresh site to all patterns and the read preserves all old individual counts and adds one for the new fact. The compatible total stays fixed for patterns on one common field read in full, while the strongest support of each already compatible rival increases by one. Previously disjoint fields can now share evidence and raise the count. In the two unary cases $1,2$, appending $R$ gives exactly the penultimate row. No rule on this memory can both discount every such physical constant and detect that shared stimulus. Calling it padding or part of the question cannot decide its effect. An extra site costs a real observation. A blank required only for safe deposition never entered these patterns.
* Duplicating a discriminating operand at a new site throughout the same field, with a consistent copy in every case and on the board, preserves the old counts and repeats the count at that operand. A copy that distinguishes all responses adds zero competition. It cannot cancel the interference from red. Creating and reading a copy must still be accounted for.
* Suppose two responses formerly used $R$. Learning them instead on $(R,1)$ and $(R,2)$ removes the compatible rival on a joint read and retains the red association. Appending associations while retaining the old red cases in $M$ cannot produce that saving. A distinct marker has to be supplied or produced, observed and bound in the learned response. It may or may not repay that work.

## Why compatibility matters

Let $N$ distinct responses all require red. Append to each pattern a different private site required to be blank. Read red and just the chosen site's blank. Counting only complete matches would lower the rival count from $N-1$ to zero for one extra read, even on a board satisfying every pattern. The selected field could encode a choice while appearing to resolve conflict. Compatibility keeps all $N-1$ rivals. To remove one by expanding the read, the learner has to observe an actual disagreement with every previously compatible pattern suggesting it. Individual counts at old sites cannot decrease.

The converse is costly. Start with $N$ cases, each requiring red at a different site $p_i$ and each leading to a distinct write. Add the same explicit blank at site $o$ to all their cues. Read just $o$ and $p_1$, finding blank and red. Only the first case has complete evidence. Every other case agrees on the shared blank. The profile jumps from zero to $n=N-1$ and $b_{(o,\mathrm{blank})}=N-1$, with zero at $p_1$. The linear rival term alone costs $r(N-1)$, unbounded as the window and control capacity grow. A mandatory freshness check would have no such effect.

Replace the blanks in both examples by red. The two final memories and reads can now be identical. A rule based on those observations alone cannot both preserve the full cost of the shared red cue after adding private sites and ignore the shared red cue added to otherwise private fields. Compatibility errs on the side of counting suggestions. If evidence supports a bounded cost even for many compatible suggestions, one could replace $rn$ by a bounded increasing function of $n$ and also bound $g$. This would limit the cost of the shared blank **and** of many genuine alternatives on one red cue. A nonlinear price on the total compatible count would need a different trace comparison theorem.

The flat compatible price treats a partial rival sharing one fact like a full rival with stronger support. For example, if a red case is selected and $N$ other cases require red together with different glyphs at one other site, reading red alone gives $N$ compatible rivals of support one. Reading the other site as well and finding a blank can remove all compatible rivals while preserving the individual red contribution. Finding one of their glyphs yields one rival with support two. Graded pricing can distinguish those cases, while the price at support one still controls the cost of weak compatible suggestions.

## Limits

The aggregate profile omits correlations among observations and partial associations that matter only in combination. Two cues with one matching site have the same individual contribution whether one or ten other sites disagree. A coarser sensor that reveals occupancy alone would need a different observation model. The measure assumes that reading a particular site can activate an association learned at that relative site in another procedure. It predicts nothing about a stimulus never sampled, practice frequency, delays, or differential strength of competing goals. Whether those assumptions, the distinction between incidental and explicitly bound evidence, and a price curve give credible curriculum comparisons remains open. Lean checks the local profile laws and independent assessment. Invariance under replacing acquired procedures remains open.
