# R1b. Cold-start discovery and complete subdomains

**Active gate · Layer 0, Step 2b** (building on tentative [R0](R0-non-cheating-theory-input.md) and [R1a](R1a-derived-skills-and-coupled-library-learning.md)).

## Inputs

- The [tentative R0 baseline](../responses/R0-non-cheating-theory-input.md), with $I=(T,R,Q)$ as the entire domain input.
- The [R1a skill and coupled library-learning framework](R1a-derived-skills-and-coupled-library-learning.md) and the [E6 literature dossier](../responses/E6-deriving-skills-from-theories-and-tasks.md).

## Core questions and constraints

1. **Cold-start derivation discovery.** Starting with an empty corpus and library, how does the constructor select seed instances from $Q$ and find valid [R0 §2](../responses/R0-non-cheating-theory-input.md#2-the-generated-one-step-interface) derivations that expose useful partial work? Use target-directed search that respects the public representation and avoids naive unary `1 + 1 + … + 1` proofs and brute-force enumeration of unrelated terms or traces. In a wake–sleep cycle, alternate search with R1a extraction and compression, using the learned skills to reach harder instances. Make seed selection, search policy, and budgets explicit constructor choices. Exclude supplied routes and verdict queries.
2. **Identifiable complete subdomains.** Which recognizable fragments of admissible R0 inputs support exact or complete skill synthesis without sampling? Start with convergent representation-level rewriting, such as reduced $F_2$ words, and finite decidable fragments. Identify hypotheses the constructor can recognize or verify, state how it derives and replays the skills, and test which hypotheses and techniques extend beyond their published domains. Distinguish all-instance target coverage from exact library optimization under the R1a objective. A decision procedure alone leaves the derivation and synthesis obligations open.

## Closing deliverable

Give a cold-start search and learning procedure for a stated class, with replayable seeds and a harder target reached using extracted skills. Compare against primitive-only search under the same budget. Report coverage, representation access, guard and choice work, and search limits. Give a sampling-free synthesis theorem and procedure for an identifiable fragment, with explicit scope, termination, and coverage guarantees and any claimed optimality proved separately.

## What the next milestones consume

[R2a](R2a-peer-reversible-moves.md), [R2b](R2b-mastery-dependent-search.md), [R2c](R2c-propositions-vs-skills.md), and [R3](R3-backend-audit-and-reintegration.md) consume the discovery procedure, replayable traces, and the conditions and guarantees for complete synthesis.

## Pass / fail gate

Pass only if the constructor discovers checked seeds from R0 alone, learned reuse extends demonstrated reach under the same budget, and an identifiable fragment has proved sampling-free synthesis guarantees. Fail on hidden bootstrap data, degenerate enumeration, or completeness inferred from sampled success or normalization alone.
