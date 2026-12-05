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

Start with A1 and A2 together. Formulate two rival accounts of when input descriptions may be identified, derive their observable distinctions, and establish what determines the choice between them. Starting with B1 could yield a unique partition of a vocabulary whose relevance to the theory is still unknown. Starting with C1 could yield a least-cost graph before there is a test for whether it preserves anything required. A1 alone could fix equality of presentations without settling which coarser distinctions the graph may forget. Taking A1 and A2 together makes it possible to reject an inadequate preservation criterion before spending effort optimizing for it.

The first investigation should deliver either a derivation of the required distinctions from a precise source interface or a proof that two inequivalent accounts meet the proposed requirements. In the latter case, state the additional condition that would decide between those accounts and what can be proved without choosing. A proof conditional on an unexplained list of observations leaves this first question open.

Then pursue B1 and B2 together, checking B3 as soon as each pair of definitions can be assembled. Use B4 to test whether the promised scope extends from single theories to collections. C1 can compare costs once B3 supplies a common feasible class. C2 and Q1 require that comparison and a construction covering the full promised scope. A failed recovery or an unjustified preference reopens the earliest question on which it depends.
