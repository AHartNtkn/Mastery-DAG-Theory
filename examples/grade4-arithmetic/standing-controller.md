# Standing controller for the signed Grade 4 worksheets

The signed presentation covers all 22 tasks in `Suite.lean` with their existing input domains and acceptance contracts. Each sheet adds a printed two-glyph operation sign. The learner reads both cells in a paid branch, walks three unit steps to the original worksheet cursor, and runs the selected procedure. The task's readout interprets the returned worksheet with the sign cells reserved for the header.

`Grade4.Standing.solves` in `InkStandingSuite.lean` proves that the same standing controller finishes and returns an accepted readout for every valid signed worksheet. `Grade4.Standing.prepares` includes both cold acquisition of that one written procedure and installation of its standing link. The capacity witness is the length of the organization memory's address list. `Grade4.Standing.feasible` combines the preparation and solution proofs for arbitrary prices and overlap laws at that capacity.

From the repository root, run `bash examples/grade4-arithmetic/build-ink.sh` with Lean on `PATH`. The script compiles `InkStandingSuite` and its imports alongside the original worksheet checks.
