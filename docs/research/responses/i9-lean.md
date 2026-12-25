# I9 in Lean

**Draft executable formalization of [I9 Rev 4](I9-generalizing-rules-and-compositional-paper-skills.md), §§2–4.** The model specifies computation independently of whether its prices predict human effort. Run `cd src/lean && lake build` from the repository root with Lean 4.14.0 to check the proofs and examples.

## What goes into a judgment?

[Task](../../../src/lean/Task.lean) relates inputs to acceptable answers. [Interface](../../../src/lean/I9/Interface.lean) turns a decidable task and a layout into a paper question. The layout supplies printed ink, frame dimensions and an answer reader. I9 charges for computation on the supplied paper. Giving away a result through the unpriced layout or answer reader remains possible if the task author allows it.

[verify](../../../src/lean/I9.lean) takes a problem and a candidate. The problem fixes external questions with multiplicity, limits and prices. The candidate supplies procedures, the vertices taught separately and direct prerequisites. A call invokes code. A teaching edge grants prior mastery. A procedure can be called without being taught separately.

1. [Static](../../../src/lean/I9/Static.lean) checks the entire library, including unused branches, for valid syntax, canonical tables and acyclic calls. It computes description length and collects stored facts.
2. [Machine](../../../src/lean/I9/Machine.lean) executes copies, literal writes, relational inference, branches, focus changes, calls and walks. It enforces ink, footprint and tick limits. Elapsed ticks and cold work have distinct tariffs. Querying a four-row ternary relation takes nine ticks and carries 19 eighths of procedural work plus eight eighths of fact support.
3. [Evidence](../../../src/lean/I9/Evidence.lean) repeats executions with specific operations disabled and observations changed. A supplier must demonstrate necessary work at recurring sites on contrasting inputs. The recipient needs marked work, with no recurrence requirement. A demonstrated sequence can cover a matching interval. Fact credit separately requires the same canonical table and row.
4. [Judgment](../../../src/lean/I9/Judgment.lean) discounts a charge once if any supplier is an ancestor. Entry remains cold. A lesson's load is its maximum exercise load. Withdrawing a direct prerequisite must raise this peak while keeping the program and all other ancestors fixed.

The score prices stored description, external ticks, peak footprint, taught lessons, direct prerequisites, repertoire breadth and excess load. Breadth counts distinct structural exercise strings and demonstrated facts per taught lesson. The exploratory rules on [decomposition and gaming](task-judgment.md) do not enter this score.

## What has been checked?

- `run_satisfies` proves that a successful ordinary run of a question built by `questionFor` yields a readable solution of the original task on that input. The answer reader sees only public ink in coordinate order.
- `scaledLoad_antitone` proves that enlarging the set of mastered suppliers cannot raise peak load on fixed exercise rows. It uses integer units with a common denominator of eight times the discount denominator. Adding a lesson can still raise total cost.

[Witness G](../../../src/lean/WitnessG.lean) computes adjacent XORs. GU operates on a row. GV copies the input down and calls GU. Lean recomputes the following results from the sheets and procedures.

| Demonstrations and order | GV peak | Default score |
| --- | ---: | ---: |
| Four GU sheets, two GV sheets, independent | 151/8 | 262 |
| Same sheets, GU before GV | 169/16 | 263 |
| Two GU sheets withheld, GU before GV | 197/16 | 207 |

In the last row the same procedure transfers but two facts lose credit. Dropping examples changes the execution bill, so the lower total cannot establish an improvement. At the witness prices on all six sheets, the forward edge changes the score from 2099/2 to 263. Reversing it fails withdrawal. Another check makes only GV compulsory and obtains GU exercises by replaying its calls.

These are finite comparisons with [Python](../../../scripts/verify_i9.py). They establish neither equivalence on all inputs nor universal correctness of the example programs. Lean numbers names and glyphs, represents sparse paper by lists and leaves charges ungrouped. It judges one candidate at a time. Synthesis and optimization over alternative programs are separate.
