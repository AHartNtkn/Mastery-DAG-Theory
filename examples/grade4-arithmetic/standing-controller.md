# Standing controller for the signed Grade 4 worksheets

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

## Products of two digits

One skill recalls the products whose first digit is at most 4, and another recalls those whose first digit is at least 5. Each writes the units and the tens and takes 102 steps to learn. The product of any two digits takes 202 steps to learn from nothing. It can be learned in 104 with one half mastered and in six with both. Lean proves that each half is a beneficial prerequisite and that the DAG with both can be learned in 210 steps, with 102 for its hardest skill. Learning the product alone costs eight steps less in total and leaves a skill of 202, so the two plans trade off. The skill writes the correct product of each of the 100 digit pairs in eight steps, whatever else is mastered. [Halves, benefits and execution](InkStandingProduct.lean)
