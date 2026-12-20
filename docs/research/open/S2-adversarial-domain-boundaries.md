# S2. Adversarial domain boundaries: Non-arithmetic and incompatible subjects

**Gated stress-test.** *Deferred until [S1](S1-scale-and-realism-grade4.md) passes.* Do **not** proceed to [S3](S3-approximability-and-realistic-tractability.md) if S2 uncovers an unresolved structural incompatibility in domains that clearly ought to admit a mastery DAG.

## Objective

Actively try to **break** the [Unified Completion Theorem](../results/unified-completion-theorem.md) (M1–M5) by testing it on mathematical subjects fundamentally unlike elementary arithmetic and word rewriting—and systematically searching for any subject matter that *clearly should* be teachable via a mastery DAG yet is structurally incompatible with our construction.

## Inputs

- Settled M1–M5 theory ([unified-completion-theorem.md](../results/unified-completion-theorem.md)) and lessons from [S1](S1-scale-and-realism-grade4.md).
- Focused domain dossiers (gathered by Sol before mathematical formalization) on:
  1. **Constructive Euclidean geometry (Euclid's *Elements*, Book I):** compass-and-straightedge constructions, auxiliary object invention (introducing new points/circles/lines not in the prompt), geometric incidence/betweenness, and lemma-chaining proofs.
  2. **ZX-calculus:** open-ended string-diagram / graph rewriting (spider fusion/unfusion, bialgebra, Hopf, color change, Euler decomposition)—reversible, non-confluent, peer-rank diagrammatic rewrites where subgraph pattern recognition and non-monotone intermediate diagram growth are central.
  3. **Targeted adversarial candidates** probing each explicit M5 hypothesis (e.g., unbounded existential invention, cyclic/non-hierarchical proof search, continuous/approximate estimation or $\varepsilon$-$\delta$ proofs, and non-syntactic model-choice / theorem-selection domains).

## Required deliverables

1. **Concrete encodings of two radically different domains (`scripts/verify_s2.py` + `docs/research/responses/S2-adversarial-domain-boundaries.md`):**
   - Attempt honest, non-hacked encodings of a compact **Euclid Book I** vertical slice (e.g., equilateral triangle Prop I.1, transfer segment I.2–I.3, angle/segment bisection I.9–I.10, perpendicular I.11–I.12) AND a compact **ZX-calculus** rewrite slice (spider fusion/unfusion, color change, Hopf/bialgebra simplification) in our unified M1–M5 engine.
   - Document *precisely* what works out of the box, what requires ugly workarounds, and what outright fails to express honestly.
2. **Adversarial incompatibility analysis:**
   - Explicitly hunt for a teachable mathematical subject that **genuinely should** have a mastery DAG yet breaks one or more structural hypotheses of M5 (e.g., strictly descending nested call ranks, finite fixed replay exploration independent of mastery, finite profile sufficiency, exact syntactic cue matching, or bounded auxiliary-object creation).
   - For each genuine failure mode found, prove mathematically *which* M5 hypothesis breaks and whether it represents:
     - **(a)** a fixable assumption in M1–M5 (requiring a theory revision before S3), or
     - **(b)** a fundamental scope boundary that must be stated explicitly in the project's completion account.

## Pass / fail gate

- **Pass:** Either Euclid Book I, ZX-calculus, and the adversarial hunt fit cleanly (or with clean, proved scope characterizations of what lies outside finite effective move theories) without invalidating the core mastery-DAG construction. Proceed to [S3](S3-approximability-and-realistic-tractability.md).
- **Fail (stop & fix):** A core teachable mathematical domain breaks the framework in a way that exposes a genuine conceptual defect rather than a harmless boundary. Stop, escalate to the project lead, and address the defect before moving to S3.
