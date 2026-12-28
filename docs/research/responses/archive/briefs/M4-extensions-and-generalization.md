# M4. Combining theories and generalizing beyond the first slice

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Milestone goal:** *Deferred until [M1](M1-specification-and-effort-model.md)–[M3](M3-optimality-and-construction.md) establish a provably optimal general construction on the representational-rewrite class (validated against concrete probes).* Once that first general theorem is in hand, extend the theory in two directions: **combining multiple theories** and **broadening the mathematical scope** toward the project's general completion standard.

## What M4 will address (after M3 completes)

1. **Combining interacting theories.**
   - Apply the M1–M3 construction to collections of interacting sub-theories—starting directly with the sub-theories already present in elementary mathematics (e.g., whole-number place-value arithmetic + divisibility/factors + fractions + decimal notation, or arithmetic + measurement/geometry).
   - Determine when the optimal DAG of a combined specification can be obtained by gluing component DAGs along shared skills and when interaction creates genuinely new cross-theory skills or alters optimality.

2. **Generalizing the theory class.**
   - Test which hypotheses of the M3 theorem lift directly to richer mathematical domains:
     - **Elementary algebra / symbolic rewriting** (expressions with variables, factoring such as difference of squares, linear equations, functions);
     - **Higher procedural/analytic domains** (e.g., symbolic differentiation/integration heuristics, proof-search rules);
     - **Earlier abstract classes** (finite definite Horn theories and universal relational theories summarized in [derived-candidates-and-generators.md](../construction/results/derived-candidates-and-generators.md)).
   - Identify the exact structural properties of $(\mathcal{T}, \mathcal{R}, \mathcal{Q}, E_\theta)$ that separate tractable optimal DAG construction from undecidable or non-finite cases, and formulate the resulting general theorem and limits for the project's [completion standard](../../../completion.md).
