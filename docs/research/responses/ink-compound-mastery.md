# What justifies decomposing mastery of a procedure?

*Draft paper results.*

An exact procedure can determine where it admits serial decomposition. Whole-procedure execution, even when automatic on every input, leaves open which pieces can be started independently and which earlier mastery lowers the work inside a new procedure. The distinction matters for prerequisite claims.

## Serial decomposition of an exact procedure

Fix a finite set of action labels, each with a fixed nonempty finite set of public replies. A procedure is a finite rooted tree whose internal nodes specify an action and have one child for each reply to that action. Every leaf is the same success symbol. Actions operate on public state, and successive factors receive only the public state at handoff. Equality is literal tree equality, preserving action labels and the child at each reply. The composition $U\cdot V$ substitutes the identical tree $V$ at every leaf of $U$. The success leaf is its identity. A proper serial cut is a factorization $T=U\cdot V$ with both factors nonidentity.

Form the rooted DAG whose vertices are the distinct residual subtrees of $T$, with an edge to each immediate reply subtree. Keep the reply labels when reconstructing trees. Every formal path counts, including paths untested or unrealizable from the allowed initial displays. A vertex dominates the terminal vertex if every root-to-terminal path contains it. Proper serial cuts correspond bijectively to terminal dominators other than the root and terminal. The order of these cuts in a run is fixed, and cutting at every one yields the unique finest serial factorization with identity factors omitted.

**Proof.** In $U\cdot V$, every branch passes a substitution site, so the vertex for $V$ dominates the terminal. Conversely, given a terminal dominator $V$, replace every occurrence of $V$ in the tree by a success leaf to obtain $U$. Every branch meets such an occurrence, since each DAG path followed from the root can be unfolded in the tree. Each edge strictly decreases height, where height is the longest remaining branch length. Thus a branch meets $V$ exactly once, and substitution reconstructs $T$. In any factorization with suffix $V$, the substitution sites are precisely these occurrences: an additional occurrence on a branch would repeat the same height. This proves uniqueness of $U$.

Every path visits the terminal dominators in descending height order. Include the root and terminal as endpoints, identifying them when $T$ is the identity. For consecutive vertices $X,Y$ in that order, every path from $X$ to the terminal meets $Y$, since it extends to a path from the root. Truncate $X$ at $Y$ to obtain the intervening factor. Splicing these factors reconstructs $T$. If one such factor split as $L\cdot M$ with both nonidentity, $M\cdot Y$ would occur on every root-to-terminal path, with height strictly between those of $X$ and $Y$. Indeed the height of a composition is the sum of the heights. This contradicts consecutiveness. Conversely, omitting any proper cut combines two or more of the consecutive factors. Hence every factorization is obtained by grouping consecutive factors, up to identity. ∎

Literal equality of finite success-only trees is a scoped illustration of how a procedure can justify a serial cut under a precise equivalence. It yields possible handoffs within that model. A broader equivalence may be used where it has been justified, even without a decision procedure for it. Independent access and transfer require further evidence. Different notions of equality, failure, and looping would require separate results.

## Whole execution leaves restart access open

Take a word of $n\ge 1$ actions with one reply each and unit physical ticks. Its $n-1$ internal serial cuts each have a different remaining length. Implement the word with a controller whose private position advances by one at every tick until success. Ordinary entry initializes that position to zero. Keep the controller, actions, public states, tick prices, and automatic execution from ordinary entry fixed. For any subset of the $n-1$ internal positions, expose fresh entries that initialize the private position precisely at that subset, with the caller supplying the corresponding public state. The public history reached at an internal position within a run does not by itself give the caller an entry there. A fresh entry elsewhere cannot match that suffix, because its remaining tick count differs.

All $2^{n-1}$ access patterns agree on the complete ordinary-run observations, including timing. Here restart means direct fresh entry at the cut, with no prefix replay. The example varies the entry interface, which ordinary runs leave untested. A restart claim requires a guarantee that the interface admits fresh entry at the cut and produces the intended suffix from the claimed public states. A part may incur zero deliberate work inside the original run even when it cannot be requested separately.

## Identical procedures can support opposite transfer judgments

Use five actions $A,B,C,D,E$. Each copies a bit from a common origin to its own blank cell among the eight cells surrounding the origin. The cursor stays at the origin. The two allowed initial displays have origin bit zero or one and all five destinations blank. Take $P=ABC$, $Q=ABD$, and $R=EBC$. Each action is a two-row copy lookup, and across the two inputs every executed lookup uses both rows. Within each procedure every destination is fresh when written. The procedures and all their recorded action labels, replies, writes, and physical ticks are fixed.

Consider two deliberate-work laws on this repertoire. The first always groups the first two events and leaves the last alone. The second always leaves the first alone and groups the last two. Each law uses the same rule for every procedure. Each event costs one unit of deliberate work except when its exact ordered group, with boundaries aligned to a group of a mastered procedure, already occurs as a group there. In that case all its group's events cost zero. The group itself is an internal requirement of the law, absent from the action record. Both laws are additive across events and antitone in mastery. They agree on work at every cold event and at every event of an already mastered procedure. After mastering $P$, their predictions are:

| Groups used throughout | Work inside $Q$ | Work inside $R$ |
| --- | ---: | ---: |
| First two events and final singleton | 1 | 2 |
| Initial singleton and last two events | 2 | 1 |

Under the first law $AB$ transfers to $Q$ and $C$ transfers to $R$. Under the second law $A$ transfers to $Q$ and $BC$ transfers to $R$. The reversed comparisons require no differences in code, unused rows, step boundaries, cold event work, or automatic ordinary execution after own mastery. These are alternative work laws consistent with the observations specified here.

## What a work observation can establish

Suppose deliberate work at a fixed mastery state is a sum of nonnegative demands on specified requirements, with the same demand for a matching requirement across contexts. An observed sum of zero forces each of its summands to be zero. It then forces zero demand at matching requirements elsewhere. This gives no zero conclusion for an unmatched requirement from that observation alone: assigning it positive demand leaves the observed sum unchanged. A step boundary or a repeated action label identifies that transfer only if the evidence establishes the relevant requirement match.

With the same $Q$, inputs, and work measure, one can first ask how much deliberate work $Q$ takes before and after mastering $P$. Such a comparison can establish a saving without naming its decomposition. Attributing the saving to a particular part requires evidence about the work at that part or a justified law that identifies its requirements. A mathematical proof can establish reuse on the claimed scope from the semantics and work law. Finite observations alone establish reuse only in observed cases, unless an additional argument shows that these cases exhaust or determine the scope. Claiming independent access also requires a justified entry guarantee.
