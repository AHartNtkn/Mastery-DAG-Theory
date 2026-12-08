# Research agenda

Given one or more mathematically specified theories, derive their skills and prerequisites, construct the graph they determine, and prove it is an optimal compression. The [charter](charter.md) defines the objective and the [completion standard](completion.md) states the proof obligations.

Each modeled concept needs an explicit mathematical definition before a question can use it to draw a conclusion. Several candidate definitions may remain in play. State which candidate each conclusion uses. If concepts must be defined together, give the joint definition before testing its consequences. Split, combine, or reorder questions as those dependencies become clearer. Use full GitHub URLs for files referenced in an open question so it can be read without a checkout. Place answers in [research responses](responses/).

## Which mathematical objects are being modeled?

- [A1. Mathematical grounds for identifying candidate heuristics](open/A1-source-equivalence.md) · [Relational A1 results](./open/relational/A1-source-equivalence.md)
- [A2. Routine work, composition, and transfer](open/A2-routine-work.md) · [Relational A2 · start here](./open/relational/A2-routine-work.md)
- [A3. Skills and skill equality](open/A3-skills.md) · [Relational A3](./open/relational/A3-skills.md)
- [A4. The prerequisite relation](open/A4-prerequisites.md) · [Relational A4](./open/relational/A4-prerequisites.md)

## How can mastery be represented?

- [B1. Mastery structures, attainable states, and the competency frontier](open/B1-mastery-structures.md) · [Relational B1](./open/relational/B1-mastery-structures.md)
- [B2. What must be preserved and which representations preserve it](open/B2-faithful-representation.md) · [Relational B2](./open/relational/B2-faithful-representation.md)
- [B3. Joint representation of multiple theories](open/B3-combining-theories.md) · [Relational B3](./open/relational/B3-combining-theories.md)

## Which faithful graph is optimal, and how can it be constructed?

- [C1. Comparison of formal optimality criteria](open/C1-optimality.md) · [Relational C1](./open/relational/C1-optimality.md)
- [C2. Existence and construction of an optimum](open/C2-construction.md) · [Relational C2](./open/relational/C2-construction.md)

## Do the results solve the general problem?

- [Q1. Construction and proof on the claimed input class](open/Q1-general-construction.md) · [Relational Q1](./open/relational/Q1-general-construction.md)

## Order of work

The [first A1–A2 response](responses/A1-A2-resolution.md) addresses the [original A1](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e875cdf87bd1f48eb751f1b95d6925ed59dc04c3/docs/research/open/A1-source-equivalence.md) and [original A2](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/e875cdf87bd1f48eb751f1b95d6925ed59dc04c3/docs/research/open/A2-required-distinctions.md). Once the required answers are fixed, §7 tests whether a graph preserves them. When two sources yield the same interpreted graph and the same query address, they must give the same answer. One differing answer rules out the encoding for that requirement. For a fixed set of operations and outputs, §§4–5 also characterize which expressions every adequate compositional encoding must distinguish. The construction there gives a quotient of expressions. Showing that its classes are skills or that they admit a faithful DAG remains a separate obligation.

The [second A1–A2 response](responses/A1-A2-revised-resolution.md) meets the revised briefs’ provision for a conditional decision. On explicit finite acyclic unary rule tables, preserving consequences admits redundant rule edits. Preserving the unit cost of declared steps can exclude those edits. For named premise queries, unrestricted vertex labels can carry the entire source for any partition. If a vertex must stand in for its member premise on every entailment query, only singleton blocks work on this class. The submission also distinguishes relationship maps on members from maps that descend to vertices. An independent check reproduces its reported finite counts.

**The earlier response leaves skill identity open.** The response groups atoms by their predecessor and successor sets, assigns a block a conjunctive completion goal, and orders blocks by necessary logical conditions. A3 compares rule types by their occurrences and operations by substitution. Neither the charter nor the response identifies mastering an operation with possessing an atomic premise. Consequently the vertex-only premise obstruction does not yet exclude merging operations. The permission to recover the whole source from labels likewise gives no reason to prefer a skill partition. Choosing a compression cost belongs to C1.

The [review of the response on derived uses and residual work](responses/A1-A2-residual-work-review.md) credits the finite coverage result to current A1 and the conditional results on coordination and preservation to A2, A3, A4, and B2. Deriving which uses can become routine remains open. The [review of the third A1–A2 response](responses/A1-A2-heuristic-review.md) records a factorization result for a given structure of methods and distinctions that determine method applicability. A1 remains open on how to identify candidate heuristics from the theories themselves. For A2, the residual-work countermodels prove that four proposed conditions leave composition costs undecided. The remaining question concerns the grounds in the theory for a distinction in the work a heuristic requires. Use A2’s accounts of routine work to define candidate skills in A3 and prerequisite relations in A4. Test how well A1’s proposals cover the heuristics that qualify under each definition of skill. Every theory-specific distinction must come from the theories themselves. When the theory requires a choice, establish its admissible alternatives and what depends on them.

Use B1 to assemble candidate mastery structures. B2 derives the distinctions they must preserve and tests recovery. B3 extends this comparison to collections of theories. C1 compares finite selections and prerequisite orders on the resulting feasible class. C2 and Q1 require that comparison and a construction covering the full promised scope. A failed recovery or an unjustified preference reopens the earliest question on which it depends.

The [B1 coverage response](responses/B1-skill-coverage.md) tests both candidate skill definitions against Math Academy’s published topics. It identifies choices about source data, candidate generation, and observation that must be resolved before either definition supplies the vertices.
