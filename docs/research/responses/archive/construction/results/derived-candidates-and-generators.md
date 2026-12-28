# Settled Constructions of Candidate Methods and Minimal Generators

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

This note collects the positive mathematical constructions already proved and verified in prior responses, stating the exact input class and scope of each result.

## 1. Minimal-premise rules and generating families (Finite definite Horn theories)

- **Input class:** A consequence operator / definite Horn theory on a finite set of atomic judgments.
- **Result:**
  - Every newly entailed single conclusion follows from at least one inclusion-minimal subset of premises. The set of all minimal-premise one-conclusion rules is uniquely determined by the theory and invariant under consequence-preserving bijections.
  - Every inclusion-minimal generating family of such rules generates the same closure. Omitting a minimal-premise rule from a generating family means that deriving its conclusion from exactly its premises requires first producing an intermediate judgment.
  - On finite acyclic unary theories without facts, the cover relation yields the unique minimal generating family. On general finite Horn theories, an automorphism-invariant choice of a single minimal generating family can fail to exist (so selection requires either keeping the family or making a symmetry-breaking choice).
- **Sources & verification:** [A1-A2-theory-derived-work.md](../../A1-A2-theory-derived-work.md) (§§2–5), [A1-A2-comparative-resolution.md](../../A1-A2-comparative-resolution.md) (Part I), [A1-A2-comparative-review.md](../../A1-A2-comparative-review.md); verified on 4,115 finite Horn presentations by [verify_theory_moves.py](../../verify_theory_moves.py) and [verify_move_rivals.py](../../verify_move_rivals.py).

## 2. Homomorphism-commuting operations (Finitary equational theories)

- **Input class:** One-sorted finitary equational theories (varieties of algebras).
- **Result:** The operations of positive arity defined on all nonempty models that commute with every homomorphism are **exactly the term operations** of the theory. Evaluation on the generators of the free algebra determines each operation across the whole variety. Similarly, universally solvable finite systems of output equations under finite equational assumptions admit uniform witness terms.
- **Scope note:** Equality of term operations is extensional—it identifies different evaluation trees (such as $(ab)c$ and $a(bc)$ in a semigroup) that expose different intermediate results.
- **Sources:** [A1-resolution-and-verifiers.zip](../../A1-resolution-and-verifiers.zip) (§§10–11), summarized in [A1-candidate-uses-review.md](../../A1-candidate-uses-review.md).

## 3. Exact recognition trees on supplied tuples (Finite universal relational theories)

- **Input class:** Finitely many universal first-order axioms over a finite relational signature with equality and no constants, with $n > 0$ supplied values and a known positive conjunction of facts.
- **Result:**
  - Enumerating equality partitions and relation tables on the $n$ positions that satisfy the axioms and starting facts produces all possible induced substructures (exact by universality).
  - For any quantifier-free request on the supplied values, a finite dynamic-programming recurrence constructs a decision tree minimizing the worst-case number of relation/equality reads (or proves no solution exists using only the supplied values).
  - When subsequent uses may draw implications from test outcomes at no extra read cost, tree $A$ can replace tree $B$ for all continuations iff every leaf partition of $A$ refines a leaf partition of $B$.
- **Sources:** [relational/A1-source-equivalence.md (commit `0b69b03`)](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/0b69b03/docs/research/open/relational/A1-source-equivalence.md), [pending/A1-analysis.md](../../A1-analysis.md) (lines 19–58).

## 4. Minimum generator set of a finite capability closure

- **Input class:** A finite collection of candidate procedures equipped with a closure operator describing the combined capabilities conferred by mastering any subset of procedures (assuming combining mastered sets corresponds to union followed by closure).
- **Result:** The unique inclusion-smallest generating family that preserves every attainable capability state consists of the **join-irreducible** non-initial closed states (states that cannot be obtained as the join of two strictly smaller closed states). Every generating family must contain all of them, and every closed state decomposes as a join of them.
- **Scope note:** This gives a canonical minimum generator count *once* the capability closure operator is defined; it does not by itself specify which procedures or closures represent human mastery, nor does an order graph on the generators alone preserve synergistic capabilities unlocked only by two generators together.
- **Sources & verification:** [A1-A2-comparative-resolution.md](../../A1-A2-comparative-resolution.md) (Part IV), [A1-A2-comparative-review.md](../../A1-A2-comparative-review.md); verified on 1,026 generator-family comparisons by [verify_routine_synthesis.py](../../verify_routine_synthesis.py).

## 5. Free factorization of elementary method graphs

- **Input class:** A finite acyclic directed multigraph whose vertices are task types and whose edges represent distinct primitive methods, with composition as path concatenation.
- **Result:** The indecomposable non-identity methods are precisely the single edges, and every composite method factors uniquely into them.
- **Scope note:** Conditional on the primitive-method graph already being supplied by the specification.
- **Sources:** [A1-A2-heuristic-resolution.md](../../A1-A2-heuristic-resolution.md) (§1), [A1-A2-heuristic-review.md](../../A1-A2-heuristic-review.md).
