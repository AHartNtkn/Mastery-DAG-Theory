# C2. Bounded-resource cognitive machine (A, P, T, L) and admissible relational skills

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Tentative baseline · Truth-vs-Cognition Track, Step 2.** Working [tentative C2 baseline](../construction/C2-bounded-cognitive-machine-and-skills.md) (Revision 2, audited by orchestrator) is in place to build [C3](C3-finite-slice-skill-discovery.md)–[C5](C5-mode-aware-mastery-dag-and-scaling.md) on. Gated on [C1](C1-semantic-relational-input.md).

## Inputs

- Closed [C1](C1-semantic-relational-input.md) semantic relational input, query modes, size bounds, and no-verdict-channel firewall.
- [Relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) (§2, §3, §4).
- [Research charter](../../../charter.md) and [settled modeling boundaries](../../../results/modeling-boundaries.md).

## Core question and constraints

Given a `C1` semantic input, what is the domain-independent **bounded-resource cognitive machine**—with small **attention / working memory** $A$, larger but strictly finite **external paper / scratchpad space** $P$, explicit **step/access time** $T$, and finite **long-term library/table budget** $L$—and what makes a relational skill **sound** and **cognitively admissible** on it?

Specify and prove four core pieces:

1. **Two stores and a clock `(A, P, T, L)`:** Exact machine state and observable primitive operations on representations and paper cells (locate/navigate, read, compare, write/mark, erase, branch and track active assumptions, retrieve from $L$, call a mastered skill), explicitly charging every action including grid/workspace setup, failed matches, cue-directed retrieval, and recomputation after erasure.
2. **Unified mode-indexed soundness contract:** Unify both sound cognitive move classes without forcing formal-logic proof micro-steps:
   - *Epistemic narrowing:* sound refinement ($\gamma(s') \subseteq \gamma(s)$ with $\Omega \cap \gamma(s') = \Omega \cap \gamma(s)$), exhaustive case-partitioning, and sound refutation ($\Omega \cap \gamma(s) = \varnothing$),
   - *Equivalence-preserving representation simplification:* transforming a representation while preserving exact denotation (as in ZX diagram reduction and algebraic rewriting).
3. **Cognitive admissibility (anti-giant-relation guarantee):** Principled structural and `(A, P, T, L)` criteria preventing arbitrarily complex relations or giant lookup tables from being declared usable single skills, while legitimately permitting small memorized tables (such as $0\text{–}9$ digit facts in charged cue directions). Include the finite-storage expressiveness separation ($2^{L+1}$ descriptions vs. $2^{2^n}$ Boolean functions).
4. **Worked resource accounting on all four litmus domains:** Explicit `(A, P, T, L)` traces showing multi-directional decimal carry vs. digit recall, batch Sieve of Eratosthenes ($\le 100$) vs. single-query trial division (`97`) vs. divisor-pair scanning (`84`), Euclid I.1 and I.27 assumption-scope tracking on paper, and ZX local spider fusion / neighborhood inspection cost.

## Closing deliverable

A formal specification of the `(A, P, T, L)` cognitive machine, skill admissibility and soundness theorems, and worked resource-accounted examples across all four litmus domains, plus concrete rejections of an inadmissible giant lookup table and an unbounded-attention operator.

## What the next milestone consumes

[C3](C3-finite-slice-skill-discovery.md) and [C4](C4-symbolic-factorization-and-schedules.md) synthesize and certify executable `C2` skills; [C5](C5-mode-aware-mastery-dag-and-scaling.md) evaluates mastery and prerequisite value by charged `C2` replay.

## Pass / fail gate

- **Pass:** Every skill has a transparent, mechanically checkable `(A, P, T, L)` execution cost per query mode; giant lookup tables and unbounded-width relations are formally excluded; all four litmus domains execute naturally without reverting to formal proof micro-steps.
- **Fail:** An arbitrarily complex relation can pass as one primitive/skill, paper setup or navigation is uncharged, cue-direction asymmetry is erased, or narrowing/simplification/refutation cannot coexist cleanly in one machine.
