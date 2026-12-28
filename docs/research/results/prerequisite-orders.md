# Prerequisite orders and what can be mastered

- **Setting:** A finite skill set $V$ with a strict order $\prec$, where $a \prec b$ means that $a$ is mastered before $b$ is learned. The learner starts from the empty set and masters one skill at a time from the **frontier**
  $$F(M) = \{ s \in V \setminus M \mid \forall p \prec s,\; p \in M \},$$
  without forgetting.
- **Result** (Birkhoff duality for finite orders, [proved in Lean](../../../src/lean/SkillModel.lean)):
  - The attainable mastered skill sets are **precisely the downward-closed subsets (order ideals)** of $(V, \prec)$.
  - Every attainable set is reachable in finitely many single-skill steps (along any linear extension of $\prec$ restricted to that set); the foundational skills are the minimal elements of $(V, \prec)$; the frontier is empty iff $M = V$.
  - Attainable sets are closed under union and intersection, forming a finite distributive lattice.
  - Conversely, $(V, \prec)$ is uniquely recovered up to isomorphism from the inclusion order on attainable sets via its join-irreducible elements (each nonempty attainable set that is not the union of two proper attainable subsets equals the principal down-set $\{s\} \cup \{p \mid p \prec s\}$ of a unique skill $s$).
  - Two DAGs on the same skill set $V$ yield the same attainable states and frontiers at every step **if and only if** they have the same transitive closure (reachability order); the **transitive reduction (Hasse / cover graph)** is the unique minimum-edge presentation of that prerequisite order.
- **Scope:** Every prerequisite of a skill is mastered before the skill is learned. "Either of these two first" cannot be said in such a DAG. [One order per DAG](modeling-boundaries.md#3-compulsory-prerequisite-dags-cannot-represent-disjunctive-preparations-directly)
