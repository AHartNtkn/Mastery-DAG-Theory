# C3. Skill discovery and library compression on finite size-bounded slices

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Stage-1 tentative baseline (C3a) · Truth-vs-Cognition Track, Step 3.** [C3a direct relational quotient discovery](../construction/C3-finite-slice-skill-discovery.md) is audited as Stage 1 (passing the 2-digit → 3-digit `Add` generalization falsifier and `Prime ≤ 100` budget shift, hitting an explicit horizon at $N=101$); non-regular compositional discovery is split into [C3b](C3b-compositional-skill-discovery.md). Gated on [C1](C1-semantic-relational-input.md) and [C2](C2-bounded-cognitive-machine-and-skills.md).

## Inputs

- Closed [C1](C1-semantic-relational-input.md) semantic input and [C2](C2-bounded-cognitive-machine-and-skills.md) `(A, P, T, L)` cognitive machine and skill admissibility contract.
- [Relational cognition reconnaissance](../construction/R0-relational-cognition-recon.md) (§3, §5A).

## Core question and constraints

Given a `C1` finite size-bounded relational domain and an **offline** finite-slice verifier (never accessible at learner runtime), how can an automated discovery procedure **synthesize, certify, and compress** an admissible `C2` skill library with zero hand-authored skills, procedures, or schedules?

Requirements:

1. **Offline synthesis, verification, and library compression:** Formulate a principled synthesis + library-learning procedure over bounded `C2` relational transducers/tables/narrowing schedules that verifies soundness offline on admitted bounded slices and extracts reusable shared skills across tasks and query modes.
2. **Resource-driven regime shifts:** Show both formally and via a runnable Python prototype that varying the size bound $b$, query mode (batch vs. single, forward vs. inverse), or `(A, P, T, L)` budgets automatically shifts the discovered optimal strategy among memorized small tables, paper spatial methods (such as a sieve), and compositional streaming schedules.
3. **Zero runtime leakage:** Every discovered skill library must execute strictly through the `C2` machine without querying the offline verifier, and survive the `C1` hidden-predicate audit.

## Closing deliverable

A formal discovery specification, soundness and termination/budget guarantees, and an executable Python prototype tested on:
- **Multi-mode decimal arithmetic generalization falsifier:** Discover a library on 2-digit addition and missing-addend prompts under frozen grammar and `(A, P, T, L)` limits; freeze the library and verify that its column-level skills generalize to **all 3-digit inputs** in both modes using strictly fewer stored bits than lookup and feasible charged replay.
- **Non-equational size-bounded Grade 4 benchmark:** Automatically discover a certified bounded-resource method for size-bounded primality (`primes ≤ N` or `is n prime?` for $n \le N$) or exhaustive divisors (`factors of n ≤ N`) directly from bare `C1` semantics.

## What the next milestone consumes

[C5](C5-mode-aware-mastery-dag-and-scaling.md) consumes the discovered `C2` skill libraries and their charged replay profiles to construct mode-aware mastery DAGs and re-open theory-derived [S1](S1-scale-and-realism-grade4.md).

## Pass / fail gate

- **Pass:** Passes the 2-digit → 3-digit multi-mode generalization falsifier with genuine reusable column skills (no accidental lookup overfitting), discovers a working certified bounded-resource skill on size-bounded primality or exhaustive factors, and demonstrates clear `(A, P, T, L)` regime shifts.
- **Fail:** Discovery degenerates into memorizing input-output pairs that fail 3-digit generalization, requires hand-seeded arithmetic/sieve templates, leaks offline verifier bits to runtime, or stalls into useless micro-fragments.
