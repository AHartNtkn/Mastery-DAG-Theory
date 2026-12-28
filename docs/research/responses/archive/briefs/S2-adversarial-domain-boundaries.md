# S2. Adversarial domain boundaries: Non-arithmetic and incompatible subjects

> **Archived. Nothing here is open work.** This brief comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written.

**Paused gate.** [E5](../../E5-euclid-zx-and-adversarial-domains.md) exposed the `Production`/`Call` loophole. The foundational questions are now gated separately in [R0](R0-non-cheating-theory-input.md), [R1](R1-deriving-skills-from-theory.md), [R2a](R2a-peer-reversible-moves.md), [R2b](R2b-mastery-dependent-search.md), and [R2c](R2c-propositions-vs-skills.md). Run the full executable Euclid and ZX testbeds from R0 inputs once R0–R2 and [R3](R3-backend-audit-and-reintegration.md) close.

## Objective

Stress-test the R3 construction on subjects unlike elementary arithmetic and word rewriting. Seek domains that appear to admit a mastery DAG and identify exactly where the construction's guarantees apply or fail.

## Inputs

- R0–R3 semantics, proofs, and implementation, the [E5 dossier](../../E5-euclid-zx-and-adversarial-domains.md), and available evidence from [S1](S1-scale-and-realism-grade4.md).
- Focused domain dossiers (gathered by Sol before mathematical formalization) on:
  1. **Constructive Euclidean geometry (Euclid's *Elements*, Book I):** compass-and-straightedge constructions, auxiliary object invention (introducing new points/circles/lines not in the prompt), geometric incidence/betweenness, and lemma-chaining proofs.
  2. **ZX-calculus:** open-ended string-diagram / graph rewriting (spider fusion/unfusion, bialgebra, Hopf, color change, Euler decomposition)—reversible, non-confluent, peer-rank diagrammatic rewrites where subgraph pattern recognition and non-monotone intermediate diagram growth are central.
  3. **Targeted adversarial candidates** probing each explicit M5 hypothesis (e.g., unbounded existential invention, cyclic/non-hierarchical proof search, continuous/approximate estimation or $\varepsilon$-$\delta$ proofs, and non-syntactic model-choice / theorem-selection domains).

## Required deliverables

1. **Concrete encodings of two radically different domains (`scripts/verify_s2.py` + `docs/research/responses/S2-adversarial-domain-boundaries.md`):**
   - Run a compact **Euclid Book I** slice (e.g., I.1, I.2–I.3, I.9–I.10, and I.11–I.12) and a compact **ZX-calculus** slice (spider fusion/unfusion, color change, and Hopf/bialgebra) through R3. Supply only R0 domain inputs. Derive and validate the operational skills and mastery structure in each testbed.
   - Record which behaviors fit the proved scope and give explicit witnesses for any required behaviors outside it.
2. **Adversarial incompatibility analysis:**
   - Probe each consequential R3 hypothesis, including conditions on finite exploration, prompted reachability, profile sufficiency, cue matching, and auxiliary-object creation.
   - For each genuine failure mode, prove which R3 hypothesis or guarantee breaks and whether it represents:
     - **(a)** a fixable assumption in the reintegrated framework (requiring a theory revision before S3), or
     - **(b)** a fundamental scope boundary that must be stated explicitly in the project's completion account.

## Pass / fail gate

- **Pass:** Both executable slices pass from R0 inputs, and the adversarial audit either verifies the guarantees on each probe or proves the relevant scope limit. [S3](S3-approximability-and-realistic-tractability.md) also requires the theory-derived [S1](S1-scale-and-realism-grade4.md) pass.
- **Fail (stop & fix):** A core teachable mathematical domain breaks the framework in a way that exposes a genuine conceptual defect rather than a harmless boundary. Stop, escalate to the project lead, and address the defect before moving to S3.
