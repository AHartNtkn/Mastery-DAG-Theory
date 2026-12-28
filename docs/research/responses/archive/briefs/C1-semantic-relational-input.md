# C1. Non-cheating semantic relational input and size-bounded tasks

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 1.** Working [tentative C1 baseline](../construction/C1-semantic-relational-input.md) (Revision 2, audited by orchestrator) is in place to build [C2](C2-bounded-cognitive-machine-and-skills.md) on. Builds on the [relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) and supersedes the positive-logic framing of [R0](R0-non-cheating-theory-input.md).

## Inputs

- [Research charter](../../../charter.md) and [completion standard](../../../completion.md).
- [Relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) (§1, §3, §4, §5).
- [R0 non-cheating baseline](../construction/R0-non-cheating-theory-input.md) (for provenance and no-verdict-channel firewall invariants to preserve without positive-logic lock-in).

## Core question and constraints

How should a mathematical domain, its external representations, and its target tasks be specified **purely semantically (Truth)**—with no restriction to a crippled logic fragment, no forced one-way function encoding, and zero smuggled cognitive procedures, schedules, or skill decompositions?

Specify four cleanly separated components:

1. **Semantic domain and relations:** Mathematical carriers and relations $R \subseteq \prod_i D_i$ covering finite, countably infinite, and continuous/symbolic domains without restricting to positive/monotone logic.
2. **Public representations and denotations:** Observable external notations/media (numerals, expression trees, grids, geometric figures/symbolic terms, open graphs/diagrams) and their denotation maps into semantic objects—preserving the distinction between a written representation and its mathematical meaning.
3. **Size-bounded relational tasks with query modes:** Each task specifies a semantic relation, an explicit **size bound** $b$ (or symbolic realization class) that counts as full coverage of that bounded slice, and a **query mode** (which ports are given vs. requested, and task kind: unique answer, witness construction, exhaustive finite listing, decision/refutation, or equivalence-preserving simplification).
4. **Anti-cheating firewall:** Formal provenance rules and a proved **runtime no-verdict-channel property** (varying hidden acceptance predicates while holding prompt and local machine actions fixed yields identical observations), separating offline soundness certification from learner execution.

## Closing deliverable

A concise formal specification of the `C1` input signature, coverage semantics, and anti-cheating firewall, verified against all four litmus domains without artificial encodings:
- Multi-directional decimal arithmetic (`47+58=?`, `47+?=105`, `42-18=?`, `12×13=?`),
- Size-bounded primality (`primes ≤ 100` batch and `is 97 prime?` single query) and exhaustive divisors (`factors of n ≤ 100`),
- Euclidean geometry (Euclid I.1 construction and Euclid I.27 proof by contradiction),
- ZX-calculus diagram equivalence.

Include explicit rejection examples for a smuggled carry plan, a pre-annotated sieve grid, and a runtime verdict query.

## What the next milestone consumes

[C2](C2-bounded-cognitive-machine-and-skills.md) takes the `C1` semantic input, size-bounded task contracts, and no-verdict-channel firewall as the fixed truth layer against which bounded-resource cognitive skills are certified.

## Pass / fail gate

- **Pass:** All four litmus domains are specified cleanly without positive-logic workarounds or one-way function hacks, finite size-bounded slices count as explicit task coverage, and the firewall rejects smuggled procedures and runtime verdict leaks.
- **Fail:** Any litmus task requires an arbitrary logic-fragment restriction, an unnatural encoding to dodge negation/exhaustion, or permits a procedure, schedule, or hidden oracle bit to enter through a permitted input field.
