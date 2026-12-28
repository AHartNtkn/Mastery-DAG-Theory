# Where effort was wasted before December 27, 2026

*Dated record. It describes what happened and sets no rules. The rules are in [AGENTS.md](../../../AGENTS.md) and the [charter](../charter.md).*

This summarizes a review of the project's earlier work, made from its commit history and from working conversations that were only partly available. The project lead confirmed that it is accurate.

**Examples outlived their question.** The A1 research asked how a theory suggests useful candidate skills. It went on to homomorphisms, isomorphism certificates, polynomial examples and witness searches while that question stayed unresolved. Its [analysis](archive/A1-analysis.md) took 58 commits. The problem had already been diagnosed in [fd37ecb](https://github.com/AHartNtkn/Mastery-DAG-Theory/commit/fd37ecb).

**The input supplied the answer.** The [M1–M5 construction](archive/construction/M5-unified-mastery-dag-theorem.md) was given procedures whose loops, branches and calls already encoded the skills and dependencies it was meant to derive. The [I5 benchmark](archive/construction/I5-unified-board-and-bidirectional-relations.md) split arithmetic into cases such as addition without carrying before asking for a decomposition.

**An evaluation rewarded failure.** The I9 measure was built and formalized before anyone established that it tracked correctness. Lower scores were better, and the worst procedure won.

| Procedure | Score | Correct inputs |
| --- | ---: | ---: |
| Original | 263 | 8 of 8 |
| Direct solution | 210 | 8 of 8 |
| Always write two ones | 160 | 2 of 8 |

The Lean version added 1,127 lines and was [reverted](https://github.com/AHartNtkn/Mastery-DAG-Theory/commit/5b1a55a).

**Numbers were optimized before the objective was sound.** The Grade 4 Lean experiment protected a peak effort of 58 at the expense of other costs, with no reason to favor that number. The [G7 run](archive/construction/G7-unified-apex-grade4-dag.md) reached a conditional gap of 0.050521% while the joint gap was 10.165477%, and produced 66 introductory stages, 29 of which covered a single sampled exercise.

**Existing concepts got separate mechanisms.** Lookup tables had their own machinery for acquisition, partition and combination. Much of it disappeared once recalling a fact was treated as ordinary skill mastery.

**Infrastructure had no requirement behind it.** The code accumulated versioned certificates, manifests, binary formats, hash-checked fixtures and a subprocess around a library call. [907ccfb](https://github.com/AHartNtkn/Mastery-DAG-Theory/commit/907ccfb) removed 47,000 lines.

**Semantics and computation were confused repeatedly.** Work kept returning to whether task definitions must be efficient, whether rival curricula must share a representation, and whether evaluating an answer is computation by the learner. The present account is [who performs the computation](../results/ink-mastery-and-comparison.md#who-performs-the-computation).

**Formalization came too early, or stopped too long.** Python code was treated as a specification for Lean while its justification was the thing in doubt. At other times independent formal work was suspended because a few definitions were unsettled.

**Research administration replaced research.** Questions were rewritten, the rewrites reviewed and the review instructions revised, while the underlying questions stayed unanswered.

The review found one pattern behind most of these. Someone found a distinction that could be formalized and treated it as a problem the project had to solve, without establishing that solving it would help evaluate a mastery DAG.
