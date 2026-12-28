# Established Modeling Boundaries and Impossibility Results

This note consolidates the negative and boundary results established during the initial A1–A2 and B1 investigations. Each result identifies something that a bare logical theory or a simple compulsory-prerequisite graph **cannot** determine on its own, so downstream constructions treat these as explicit parameters or structural constraints rather than open derivation burdens.

## 1. Bare theories do not uniquely determine target tasks or notation

- **Input/representation dependence.** A mathematical theory specifies axioms or equations on abstract objects, but does not by itself fix syntactic notation (e.g., interval notation vs. inequalities), quantity types and unit scales (e.g., length vs. area conversions when scales are omitted), or input-availability interfaces (e.g., dot product from components vs. magnitude-and-angle). Two models or presentations agreeing on the bare theory can require different answers on the same task unless those representational conventions are part of the explicit input.  
  *Sources:* [B1-skill-coverage.md](../responses/archive/B1-skill-coverage.md), [B1-math-academy-granularity.md](../responses/archive/B1-math-academy-granularity.md).
- **Encoding universality.** Choosing an arbitrary faithful encoding of even a single supplied Boolean premise can inject an arbitrary Boolean recognition problem into using that premise. Consequently, claims about what is easy or hard to recognize are meaningful only relative to a fixed presentation and access interface.  
  *Sources:* [A1-independent-grounding.md](../responses/archive/A1-independent-grounding.md) (§§5–6), [A1-candidate-uses-review.md](../responses/archive/A1-candidate-uses-review.md).
- **Implication for comparisons:** State the representation each DAG uses, because effort is meaningful only relative to it. The task itself does not fix one. Two DAGs for the same task may use different notations, and a change of notation can be what makes one of them easier to learn.

## 2. Correctness and symmetry do not determine automaticity or transfer

- **Composition/coordination cost is underdetermined by correctness.** On the same finite set of elementary methods, two work-cost functions can satisfy identical correctness and presentation-invariance axioms while disagreeing on whether composing two mastered steps is effortless (cost 0) or requires coordination effort (cost 1).  
  *Sources:* [A1-A2-heuristic-resolution.md](../responses/archive/A1-A2-heuristic-resolution.md) (§7), [A1-A2-heuristic-review.md](../responses/archive/A1-A2-heuristic-review.md), verified by [verify_heuristic_resolution.py](../responses/archive/verify_heuristic_resolution.py).
- **Transfer across symmetries is underdetermined by validity.** If a theory has a symmetry exchanging two premises $p$ and $q$ that each entail $r$, the symmetry proves validity of the exchanged inference, but does not mathematically force mastery of recognizing $p$ to transfer effortlessly to recognizing $q$.  
  *Sources:* [A1-A2-theory-derived-work.md](../responses/archive/A1-A2-theory-derived-work.md) (§7), [A1-A2-comparative-resolution.md](../responses/archive/A1-A2-comparative-resolution.md) (Part II), [A1-A2-comparative-review.md](../responses/archive/A1-A2-comparative-review.md).
- **Search coordination vs. constituent mastery.** Even when every individual check in a finite search is routine, a terminating strategy can still require coordinating an unbounded number of checks and tracking termination. A state representation recording only mastery of individual checks cannot distinguish two attainable states that agree on all checks but differ on whether coordinating them is routine.  
  *Sources:* [A1-A2-derived-uses-and-residual-work.md](../responses/archive/A1-A2-derived-uses-and-residual-work.md) (Theorem 7), [A1-A2-residual-work-review.md](../responses/archive/A1-A2-residual-work-review.md).
- **Implication for constructions:** The definition of routine work, composition effort, and transfer must be stated as an explicit, parameterized **effort model** rather than treated as a theorem derivable from pure logic.

## 3. Compulsory-prerequisite DAGs cannot represent disjunctive preparations directly

- **Incomparable minimal sufficient sets.** Fix a skill set $V$ and a target task with two incomparable inclusion-minimal sets of earlier skills $S_1, S_2 \subseteq V$ that each suffice to make the target ready. Any single list of compulsory predecessors $P \subseteq V$ has only one inclusion-minimal satisfying set (namely $P$ itself), so it cannot represent $\{S_1, S_2\}$ exactly without either:
  1. refining/splitting the target skill by method (one vertex per route),
  2. extracting a shared sub-skill common to both routes if one exists, or
  3. moving from a compulsory-predecessor DAG to a more general state/hypergraph structure.  
  *Sources:* [A1-A2-theory-derived-work.md](../responses/archive/A1-A2-theory-derived-work.md) (§8), [A1-A2-theory-derived-work-review.md](../responses/archive/A1-A2-theory-derived-work-review.md).

## 4. Extensional equality collapses distinct procedural skills

- **Intermediate-step separation.** Two procedures computing the exact same mathematical function can still make different intermediate values available and require different data to execute (e.g., left vs. right association $(ab)c$ vs. $a(bc)$ in a free semigroup; dot product via components vs. angle and magnitude; forward vs. backward vs. central difference quotients).  
  *Sources:* [A1-candidate-uses-review.md](../responses/archive/A1-candidate-uses-review.md), [B1-skill-coverage.md](../responses/archive/B1-skill-coverage.md), [B1-math-academy-granularity.md](../responses/archive/B1-math-academy-granularity.md).
- **Implication for constructions:** Skill identity must account for input interface and procedural structure/effort, not solely the final mathematical output.
