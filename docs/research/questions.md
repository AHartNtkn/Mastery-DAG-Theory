# Research agenda

Given one or more mathematically specified theories, derive their skills and prerequisites, construct the graph they determine, and prove it is an optimal compression. The [charter](charter.md) defines the objective and the [completion standard](completion.md) states the proof obligations.

Each link below opens a self-contained question. Candidate definitions in the briefs are open to revision. Place answers in [research responses](responses/).

## Which distinctions must survive compression?

- [A1. Source presentations and their equivalence](open/A1-source-equivalence.md)
- [A2. Derivation and justification of required distinctions](open/A2-required-distinctions.md)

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

**A1 and A2 remain open.** The response identifies candidate source equalities and proves that the premises considered allow incompatible preservation requirements. It gives no project-level reason for requiring theorem answers, proof structure, or another particular feature of a theory. Consequently two researchers could adopt different requirements, correctly apply the response, and reach opposite judgments about the same proposed loss of information. The next investigation must justify a requirement that settles such a disagreement, establish a decision that survives it, or show exactly which further premise is needed to resolve it. A proved need for a premise makes that premise the next research question.

Then pursue B1 and B2 together, checking B3 as soon as each pair of definitions can be assembled. Use B4 to test whether the promised scope extends from single theories to collections. C1 can compare costs once B3 supplies a common feasible class. C2 and Q1 require that comparison and a construction covering the full promised scope. A failed recovery or an unjustified preference reopens the earliest question on which it depends.

The [B1 coverage response](responses/B1-skill-coverage.md) tests both candidate skill definitions against Math Academy’s published topics. It identifies choices about source data, candidate generation, and observation that must be resolved before either definition supplies the vertices.
