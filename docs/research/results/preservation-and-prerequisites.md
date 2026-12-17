# Settled Results on Preservation, Prerequisites, and Mastery Frontiers

This note summarizes the settled structural results connecting skill sets, prerequisite orders, mastery states, and faithful representations.

## 1. Exact recovery (preservation) criterion for representations

- **Setting:** A class of inputs $T$, an encoding $G(T)$ (including all labels and input-specific dictionaries), and a required mathematical observation/query $q$ (possibly with independently supplied arguments or varying references).
- **Result:**
  - For an exact answer, a decoder $d_q$ satisfying $d_q(G(T)) = q(T)$ across all applicable inputs exists **if and only if** any two applicable inputs (with corresponding query addresses) that receive equal encodings have equal answers to $q$.
  - For a permissible-move obligation (where any answer in an admissible set $A_q(T)$ is acceptable), a single decoder exists iff every equivalence class of indistinguishable encodings has a nonempty intersection of admissible answer sets.
- **Scope note:** This characterizes *information-theoretic* recoverability; effective (computable / low-effort) recovery additionally requires an algorithm for $d_q$.
- **Sources:** [A1-A2-resolution.md](../responses/archive/A1-A2-resolution.md) (§7), [A1-A2-revised-resolution.md](../responses/archive/A1-A2-revised-resolution.md) (§§6–7).

## 2. Transitivity of compulsory-use prerequisites under nested realizations

- **Setting:** For each skill $b$, let $R_b$ be a nonempty family of admissible realizations of $b$, where each realization records the set of other skills it invokes. Define $a \prec b$ when $a$ occurs in every member of $R_b$.
- **Result:** If realizations are **nested**—whenever a realization of $b$ invokes $c$, its set of invoked skills contains the skills of some realization of $c$—then the compulsory-use relation $\prec$ is transitive.
- **Scope note:** Compulsory *execution* of a step inside a realization does not by itself prove that separate prior *mastery* of that step is required (a learner might execute it deliberately). Connecting compulsory use to prerequisite mastery requires the effort/readiness criterion.
- **Sources:** [A1-A2-heuristic-resolution.md](../responses/archive/A1-A2-heuristic-resolution.md) (§6, Proposition 7), [A1-A2-residual-work-review.md](../responses/archive/A1-A2-residual-work-review.md).

## 3. Equivalence between finite prerequisite DAGs and attainable mastery-state lattices

- **Setting:** A finite skill set $V$ with a strict partial order $\prec$ of compulsory prerequisites, starting from the empty mastered set $\varnothing$, advancing one skill at a time from the **competency frontier**
  $$F(M) = \{ s \in V \setminus M \mid \forall p \prec s,\; p \in M \},$$
  with no forgetting.
- **Result (standard finite poset / Birkhoff duality applied to mastery frontiers):**
  - The attainable mastered skill sets are **precisely the downward-closed subsets (order ideals)** of $(V, \prec)$.
  - Every attainable set is reachable in finitely many single-skill steps (along any linear extension of $\prec$ restricted to that set); the foundational skills are the minimal elements of $(V, \prec)$; the frontier is empty iff $M = V$.
  - Attainable sets are closed under union and intersection, forming a finite distributive lattice.
  - Conversely, $(V, \prec)$ is uniquely recovered up to isomorphism from the inclusion order on attainable sets via its join-irreducible elements (each nonempty attainable set that is not the union of two proper attainable subsets equals the principal down-set $\{s\} \cup \{p \mid p \prec s\}$ of a unique skill $s$).
  - Two DAGs on the same skill set $V$ yield the same attainable states and frontiers at every step **if and only if** they have the same transitive closure (reachability order); the **transitive reduction (Hasse / cover graph)** is the unique minimum-edge presentation of that prerequisite order.
- **Scope note:** This exact equivalence holds whenever the mastery state is fully determined by the set of mastered skills $M$ and prerequisites are strictly conjunctive (compulsory). If a state carries extra effort/synergy distinctions not determined by $M$, or if prerequisites are disjunctive, the state structure is strictly finer than a compulsory-predecessor DAG (see [modeling-boundaries.md](modeling-boundaries.md)).
