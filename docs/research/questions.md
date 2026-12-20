# Research agenda

Given a mathematically specified theory (together with its explicit representational format, target tasks, and routine-work parameters), derive its skills and prerequisites, construct a finite mastery DAG, and prove it is an optimal compression on the stated class. The [charter](charter.md) defines the objective and the [completion standard](completion.md) states the proof obligations.

## Active vertical slice: Representational arithmetic (Grade 4 reference testbed)

M1–M3 are complete for finite representational move specifications with bounded exploration and finite task profiles. The [settled results](results/representational-move-slice.md) give an exact construction of an optimal admissible mastery DAG or a certificate of infeasibility. [M4](open/M4-extensions-and-generalization.md) will examine interacting theories, progressive difficulty within a schema, cross-representation preparation, and review credit.

Rather than resolving maximalist foundational questions in isolation, current work drives one complete vertical slice end-to-end—covering finite-signature representational arithmetic / algorithmic-rewrite theories, tested against a formal **Grade 4 arithmetic** specification—and generalizes only after a working, provably optimal DAG construction is in place.

- [M1. Formal specification of representational arithmetic theories and routine effort](open/M1-specification-and-effort-model.md) — **Complete** ([response](responses/M1-specification-and-effort-model.md))
- [M2. Skills, prerequisites, and faithful mastery DAGs](open/M2-skills-prerequisites-and-dag.md) — **Complete** ([response](responses/M2-skills-prerequisites-and-dag.md))
- [M3. Optimality criterion, construction algorithm, proof, and prototype](open/M3-optimality-and-construction.md) — **Complete** ([response](responses/M3-optimality-and-construction.md))
- [M4. Combining theories and generalizing beyond the first slice](open/M4-extensions-and-generalization.md) — **Active** *(starting with M4a: progressive difficulty within a schema, then M4b: diagrammatic & cross-representation preparation)*

## Settled results and prior work

Reusable theorems and established modeling boundaries from the completed M1–M3 vertical slice and earlier A1–A2, B1, and relational investigations are consolidated in `docs/research/results/`:

- [Settled results for the finite representational move slice (M1–M3)](results/representational-move-slice.md)
- [Established modeling boundaries and impossibility results](results/modeling-boundaries.md)
- [Settled constructions of candidate methods and minimal generators](results/derived-candidates-and-generators.md)
- [Settled results on preservation, prerequisites, and mastery frontiers](results/preservation-and-prerequisites.md)

Earlier full-length responses and verification scripts remain in [docs/research/responses/](responses/). The superseded A1–Q1 and relational question briefs are preserved in Git history (commit `0b69b03`).
