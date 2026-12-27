# Standing controller for the signed Grade 4 worksheets

The signed presentation covers all 22 tasks in `Suite.lean` with their existing input domains and acceptance contracts. Each sheet adds a printed two-glyph operation sign. The learner reads both cells in a paid branch, walks three unit steps to the original worksheet cursor, and runs the selected procedure. The task's readout interprets the returned worksheet with the sign cells reserved for the header.

`Grade4.Standing.solves` in `InkStandingSuite.lean` proves that the same standing controller finishes and returns an accepted readout for every valid signed worksheet. `Grade4.Standing.prepares` includes both cold acquisition of that one written procedure and installation of its standing link. The capacity witness is the length of the organization memory's address list. `Grade4.Standing.feasible` combines the preparation and solution proofs for arbitrary prices and overlap laws at that capacity.

From the repository root, run `bash examples/grade4-arithmetic/build-ink.sh` with Lean on `PATH`. The script compiles `InkStandingSuite`, `InkStandingAddition`, and `InkStandingProduct` with their imports alongside the original worksheet checks.

## Addition on the aligned decimal worksheet

Four organizations use the same written addition sweep as their standing entry. The comparison covers the canonical aligned-decimal displays for pairs of natural numbers and uses one common address capacity and the same prices. Lean proves that each organization prepares at the charges below, including its standing link, and that every valid display gets an accepted addition result for any overlap law. The charges in the table are attained witnesses. [`prepares`, `solves`, and `feasible`](InkStandingAddition.lean)

| Organization | Preparation investment | Study peak |
| --- | ---: | ---: |
| Direct | 199 | 105 |
| Digit facts, then sweep | 203 | 103 |
| Column, then sweep | 214 | 103 |
| Digit facts, then column, then sweep | 218 | 103 |

The column organization passes a study-peak limit of 103 under every overlap law. Every preparation of the direct organization fails that limit. The direct organization passes an investment limit of 199, while every preparation of the column organization fails it. These opposing tests prove that neither dominates the other at this interface for any overlap law. At the zero overlap law, the actual execution charges agree on each input across all four organizations. The added column alone preserves the response profiles, both with and without the separate digit facts. Adding the digit facts weakly increases the price at a fixed read for any overlap law and adds a compatible rival at the first sum read on the zero worksheet. [Opposing limits and recognition results](InkStandingAddition.lean) · [Verified addition run](https://github.com/AHartNtkn/Mastery-DAG-Theory/actions/runs/52172470450)

## Elementary product recall

One standing operand recall selects the two-write procedure for \(7\times5\) or the procedure covering the other 99 ordered pairs of digits. Lean proves unique recall and the correct written product for all 100 pairs on the displayed worksheet with fresh result cells. Each of the two paid intervals has four physical ticks, three live slots, and one mark, for eight physical ticks and two marks in total. Assessment charges use the actual overlap profiles at both intervals. The organization prepares its three terms independently and installs the standing link. For \(7\times5\) with an occupied tens site, the recall still writes the units digit and the second write is blocked. [Product preparation, recall, and execution](InkStandingProduct.lean) · [Verified product run](https://github.com/AHartNtkn/Mastery-DAG-Theory/actions/runs/52172221207)
