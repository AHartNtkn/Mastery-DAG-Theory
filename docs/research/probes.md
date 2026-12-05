# Mathematical probes

Choose each probe for a decision it can settle. Before comparing methods, record the source, the native target, admissible support, the competitors, and the observation that would distinguish them.

## Alternative routes and conjunctive prerequisites

Take a finite rule system with three propositions `a`, `b`, and `t`. The rules are `a ⇒ t` and `b ⇒ t`. As a teaching model for this probe, mastering `A` lets the learner establish `a`, and mastering `B` lets them establish `b`. The learner already knows how to apply either rule. The target is to derive `t` without help. There are no other rules or sources of `a`, `b`, or `t`.

Reaching the target is possible from `{A}`, `{B}`, and `{A,B}`, and impossible from `∅`. Consider a DAG on exactly `A`, `B`, and a target node `T`, with `A` and `B` independently available and with unlocking defined by mastery of every predecessor. If `T` can unlock after mastering `A` alone, `B` cannot be a predecessor. If it can unlock after mastering `B` alone, `A` cannot be a predecessor. With neither predecessor, `T` unlocks from `∅`. Therefore no graph with this node set and unlocking rule represents the four cases exactly.

The set of skills used on every valid route is empty, so execution containment gives no edge into `T`. This is correct about what the routes share. The feasible starting sets are a different object. An unlocking rule with alternative sufficient sets `{{A}, {B}}` represents them directly. Any proposal using auxiliary DAG nodes should specify what those nodes mean and what mastery evidence they require.

**Change the source.** Replace both rules with `a ∧ b ⇒ t`. A graph with both edges now captures the target condition exactly. This variant tests whether the construction distinguishes an alternative from a conjunction when the node labels remain fixed.

## Two steps that always occur together

Work in the integers modulo 4. Begin with tasks of the form “given `x` and `y`, compute `−(x+y)`.” The worked solutions add and then negate. A definition that makes each distinct operation a skill proposes a split. A definition that sees only the final responses could model the composite as a single unit. Even testing every input pair determines only the composite response function. A learner who answers from a table of the sixteen pairs can match every score of a learner who adds and then negates.

Now change the target to include adding without negating and negating a supplied residue. Score the two performances separately, with access to worked examples and tables explicitly set. This gives a comparison that the original response data could not make. It still leaves a teaching decision open. To warrant two nodes, show what separate instruction, assessment, or reuse gains under the same resource budget. To warrant one, account for both native target performances and the cost of teaching them together.

## Proposed next probes

| Probe | What it should distinguish |
| --- | --- |
| A compact Euclidean construction or proof with multiple valid routes | Prerequisites inferred from a chosen solution and claims that survive across the stated class of admissible routes. State permitted givens, tools, and established propositions. Check the result in the original geometric terms. |
| Two small theories with a common operation | Reuse of the same operation and transfer of the judgment about when it applies. Change one theory's applicability condition while holding notation and execution fixed. |
