# Standing controller for the signed Grade 4 worksheets

The signed presentation covers all 22 tasks in `Suite.lean` with their existing input domains and acceptance contracts. Each sheet adds a printed two-glyph operation sign. The learner reads both cells in a paid branch, walks three unit steps to the original worksheet cursor, and runs the selected procedure. The task's readout interprets the returned worksheet with the sign cells reserved for the header.

`Grade4.Standing.teaches` in `InkStandingSuite.lean` proves that the same standing controller finishes and returns an accepted readout for every valid signed worksheet. `Grade4.Standing.teaches_and_prepares` adds the cold acquisition of that one written procedure at arbitrary prices. The capacity witness is the length of the organization memory's address list.

From the repository root, run `bash examples/grade4-arithmetic/build-ink.sh` with Lean on `PATH`. The script compiles `InkStandingSuite`, `InkStandingAddition`, and `InkStandingProduct` with their imports alongside the original worksheet checks.

## Addition on the aligned decimal worksheet

Four organizations use the same written addition sweep to perform the task. The comparison covers the canonical aligned-decimal displays for pairs of natural numbers at unit prices, set out as [decimal numerals in a layout](InkAdditionWorksheet.lean). Lean proves that every valid display gets an accepted sum and that the efforts below are the least attainable. [`teaches` and `least`](InkStandingAddition.lean)

| Organization | Total effort | Greatest effort of one skill |
| --- | ---: | ---: |
| Direct | 197 | 197 |
| Digit facts, then sweep | 201 | 104 |
| Column, then sweep | 212 | 193 |
| Digit facts, then column, then sweep | 216 | 104 |

Learning the digit facts first costs four more in total and brings the hardest skill down from 197 to 104, so it trades off against direct study. It is better on both counts than learning the column first. Adding the column after the facts costs more and lowers nothing. Knowing the facts reduces the effort of the sweep from 197 to 97, and knowing the column reduces it to 19. Dropping either prerequisite while keeping both skills raises the total. The added column preserves the recognition profiles, both with and without the separate digit facts. Adding the digit facts adds a compatible rival at the first sum read on the zero worksheet, which can slow performance but does not enter the comparison of efforts. [Tradeoff, benefits and recognition results](InkStandingAddition.lean)

## Elementary product recall

One standing operand recall selects the two-write procedure for \(7\times5\) or the procedure covering the other 99 ordered pairs of digits. Lean proves unique recall and the correct written product for all 100 pairs on the displayed worksheet with fresh result cells. Each of the two paid intervals has four physical ticks, three live slots, and one mark, for eight physical ticks and two marks in total. Assessment charges use the actual overlap profiles at both intervals. The organization learns its three terms independently. For \(7\times5\) with an occupied tens site, the recall still writes the units digit and the second write is blocked. [Product preparation, recall, and execution](InkStandingProduct.lean) · [Verified product run](https://github.com/AHartNtkn/Mastery-DAG-Theory/actions/runs/52172221207)
