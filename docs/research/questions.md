# Research agenda

Given one or more mathematically specified theories, derive their skills and prerequisites, construct the graph they determine, and prove it is an optimal compression. The [charter](charter.md) defines the objective and the [completion standard](completion.md) states the proof obligations.

Each link below opens a self-contained question. Candidate definitions in the briefs are open to revision. Place answers in [research responses](responses/).

## Which distinctions must survive compression?

- [A1. Changes of presentation and their effect on skills](open/A1-source-equivalence.md)
- [A2. Distinctions needed to represent heuristics and their prerequisites](open/A2-required-distinctions.md)

## What definitions generate a faithful DAG?

- [B1. Skills and their equality](open/B1-skills.md)
- [B2. Prerequisites and the edge relation](open/B2-prerequisites.md)
- [B3. Recovery from the assembled graph](open/B3-graph-recovery.md)
- [B4. Joint representation of multiple theories](open/B4-combining-theories.md)

## Which faithful graph is optimal, and how can it be constructed?

- [C1. Comparison of formal optimality criteria](open/C1-optimality.md)
- [C2. Existence and construction of an optimum](open/C2-construction.md)

## Do the results solve the general problem?

- [Q1. Construction and proof on the claimed input class](open/Q1-general-construction.md)

## Order of work

The [first A1–A2 response](responses/A1-A2-resolution.md) addresses the [original A1](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e875cdf87bd1f48eb751f1b95d6925ed59dc04c3/docs/research/open/A1-source-equivalence.md) and [original A2](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e875cdf87bd1f48eb751f1b95d6925ed59dc04c3/docs/research/open/A2-required-distinctions.md). Once the required answers are fixed, §7 tests whether a graph preserves them. When two sources yield the same interpreted graph and the same query address, they must give the same answer. One differing answer rules out the encoding for that requirement. For a fixed set of operations and outputs, §§4–5 also characterize which expressions every adequate compositional encoding must distinguish. The construction there gives a quotient of expressions. Showing that its classes are skills or that they admit a faithful DAG remains a separate obligation.

The [second A1–A2 response](responses/A1-A2-revised-resolution.md) meets the revised briefs’ provision for a conditional decision. On explicit finite acyclic unary rule tables, preserving consequences admits redundant rule edits. Preserving the unit cost of declared steps can exclude those edits. For named premise queries, unrestricted vertex labels can carry the entire source for any partition. If a vertex must stand in for its member premise on every entailment query, only singleton blocks work on this class. The submission also distinguishes relationship maps on members from maps that descend to vertices. An independent check reproduces its reported finite counts.

**The handoff to B1 remains conditional.** The response groups atoms by their predecessor and successor sets, assigns a block a conjunctive completion goal, and orders blocks by necessary logical conditions. B1 compares rule types by their occurrences and operations by substitution. Neither the charter nor the response identifies mastering an operation with possessing an atomic premise. Consequently the vertex-only premise obstruction does not yet exclude merging operations. The permission to recover the whole source from labels likewise gives no reason to prefer a skill partition. Choosing a compression cost belongs to C1.

One consequence transfers directly. On these rule tables, take each declared edge as a rule type and admit every nonempty inference path as a derivation. A one-edge derivation separates its edge from every other type. B1’s occurrence partition therefore has one vertex per declared edge, and adding a fresh derived edge increases the count by one. This rules out that construction under derived-rule invariance and skill-preserving graph equality. The result depends on the vocabulary and admitted derivations. It does not decide that derived-rule invariance is required.

The [review of the third A1–A2 response](responses/A1-A2-heuristic-review.md) accepts the scoped invariance results for transparent definitions and the distinctions that determine method applicability. The residual-work countermodels prove that four proposed conditions leave composition costs undecided. The remaining A2 question concerns the grounds in the theory for a distinction in the work a heuristic requires. A1 can use the established invariances directly and investigate further changes as a proposed construction requires. Develop A2, B1, and B2 together. B1 must characterize a heuristic whose application can become automatic, B2 must say what work prior mastery makes easy, and A2 must justify which distinctions matter to those accounts. Use each provisional definition to test the others. Every theory-specific distinction must come from the theories themselves. When the theory requires a choice, establish its admissible alternatives and what depends on them.

Check B3 as soon as a proposed set of skills and prerequisites can be assembled. Use B4 to test whether the promised scope extends from single theories to collections. C1 can compare costs once B3 supplies a common feasible class. C2 and Q1 require that comparison and a construction covering the full promised scope. A failed recovery or an unjustified preference reopens the earliest question on which it depends.

The [B1 coverage response](responses/B1-skill-coverage.md) tests both candidate skill definitions against Math Academy’s published topics. It identifies choices about source data, candidate generation, and observation that must be resolved before either definition supplies the vertices.
