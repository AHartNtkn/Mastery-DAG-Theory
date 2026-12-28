# Standing controller for the signed Grade 4 worksheets

> **Do not add Ink programs or proofs here.** Ink departs from the approved model of a skill. [This model is being replaced](../../docs/research/results/ink-cognitive-control.md#this-model-is-being-replaced).

The signed presentation covers all 22 tasks in `Suite.lean` with their existing input domains and acceptance contracts. Each sheet adds a printed two-glyph operation sign. The learner reads both cells in a paid branch, walks three unit steps to the original worksheet cursor, and runs the selected procedure. The task's readout interprets the returned worksheet with the sign cells reserved for the header.

`Grade4.Standing.teaches` in `InkStandingSuite.lean` proves that the same standing controller finishes and returns an accepted readout for every valid signed worksheet. `Grade4.Standing.teaches_and_prepares` adds that this one written procedure can be learned from nothing.

From the repository root, run `bash examples/grade4-arithmetic/build-ink.sh` with Lean on `PATH`. The script compiles `InkStandingSuite`, `InkStandingAddition`, `InkTallyAddition` and `InkStandingProduct` with their imports alongside the original worksheet checks.

## Addition on the aligned decimal worksheet

Four organizations use the same written addition sweep to perform the task. The comparison covers the canonical aligned-decimal displays for pairs of natural numbers, set out as [decimal numerals in a layout](InkAdditionWorksheet.lean). Lean proves that every valid display gets an accepted sum and that the efforts below, counted in steps to learn, are the least attainable. [`teaches` and `least`](InkStandingAddition.lean)

| Organization | Total effort | Greatest effort of one skill |
| --- | ---: | ---: |
| Direct | 184 | 184 |
| Digit sums, then sweep | 185 | 101 |
| Column, then sweep | 185 | 183 |
| Digit sums, then column, then sweep | 186 | 101 |

Learning the digit sums first costs one step more in total and brings the hardest skill down from 184 to 101, so it trades off against direct study. It beats learning the column first, which costs the same in total and leaves a skill of 183. Adding the column after the digit sums costs one step more and eases nothing. Knowing the digit sums reduces the effort of the sweep from 184 to 84, and knowing the column reduces it to 2. Dropping either prerequisite while keeping both skills raises the total. All four plans carry out a sum of $d$-digit numbers in $18d+2$ steps. The added column preserves the recognition profiles, both with and without the separate digit sums. Adding the digit sums adds a compatible rival at the first sum read on the zero worksheet, which does not enter the comparison. [Tradeoff, benefits and recognition results](InkStandingAddition.lean)

## Tally marks against decimal

The same task can be set and answered in tally marks. One skill copies the marks of both numbers into one row. It takes 8 steps to learn and $6(a+b)+5$ steps to carry out, against 20 steps in decimal for any two one-digit numbers. Lean proves that it trades off against each of the four decimal plans, and that decimal saves any number of steps you like on all but finitely many sums. [Tally addition](InkTallyAddition.lean)

## Elementary product recall

One standing operand recall selects the two-write procedure for \(7\times5\) or the procedure covering the other 99 ordered pairs of digits. Lean proves unique recall and the correct written product for all 100 pairs on the displayed worksheet with fresh result cells. Each of the two paid intervals has four physical ticks, three live slots, and one mark, for eight physical ticks and two marks in total. Assessment charges use the actual overlap profiles at both intervals. The organization learns its three terms independently. For \(7\times5\) with an occupied tens site, the recall still writes the units digit and the second write is blocked. [Product preparation, recall, and execution](InkStandingProduct.lean) · [Verified product run](https://github.com/AHartNtkn/Mastery-DAG-Theory/actions/runs/52172221207)
