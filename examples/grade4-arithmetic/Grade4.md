# Grade 4 arithmetic in Lean

[Tasks.lean](Tasks.lean) specifies the 22 [frozen Grade 4 benchmark tasks](../../benchmarks/grade4_tasks.py) independently of their methods. [Methods.lean](Methods.lean) proves each named method correct on its full contract domain, using the column procedures in [Arithmetic.lean](Arithmetic.lean). [Examples.lean](Examples.lean) checks representative answers for every task, including `5/100 → 0.05`, `10/100 → 0.10`, and `8/6 → (1, 2, 6)`.

Expression inputs are supplied as parsed, ordered syntax trees. Their shape retains grouping, operand order, and precedence. Decimal values retain one or two fractional digits, including leading and trailing zeros in that field. Fractions retain their displayed numerator and denominator. Both GCD and LCM take positive integers, as the frozen benchmark's `verify_suite` explicitly requires.

The [method call DAG](DAG.md) records calls found in Lean definitions. The [method diagrams](diagrams/README.md) visualize those calls by task family. The Ink results below concern study and assessment of written arithmetic procedures on a board.

## Ink addition preparation

[InkDecimal.lean](InkDecimal.lean) proves that the same carrying sweep solves addition for every pair of natural numbers. It displays aligned decimal rows, starts with carry zero, and uses a partial readout that checks the output digits. The carrying column invokes the complete ordered digit lookup, and the sweep invokes the complete carrying column. Either can be mastered separately and recalled in the larger procedure at the same worksheet ports.

```mermaid
flowchart LR
    E["Empty mastery"]
    F["Ordered digit lookup"]
    C["Carrying column"]
    S["Addition sweep"]
    E --> S
    E --> C
    E --> F
    F --> C
    C --> S
```

The checked preparation witnesses charge 104 work at peak 103 for the ordered digit lookup, 93 work at peak 41 for the column after that lookup, and 19 work at peak 5 for the sweep after the column. These standalone `Code` study witnesses leave controller acquisition to a separate proof. [InkDecimal.lean](InkDecimal.lean)

[InkFactReuse.lean](InkFactReuse.lean) is a separate example with a glyph that holds the intermediate product 35. Its units column invokes the individually mastered lookup for 7 × 5 when multiplying any number from 7 through 97 ending in 7 by 5. Learning the fact costs 5 first. Preparing the worksheet procedure then costs 18, compared with a least achievable work of 19 from empty mastery. The same reuse rule handles the lookup, the carrying columns, and the full arithmetic procedures.

On the ordinary adjacent multiplication worksheet, the two-write skill for 7 × 5 writes 5 in the units site and 3 in the tens site, exactly as the full digit-product procedure does. Mastering that skill alone leaves every attainable preparation work and peak pair for the full procedure unchanged. On 0 × 0, the learned procedure cannot complete before either write or after both writes. Every equivalent realization has that same execution, so the preparation rule cannot reuse the learned procedure anywhere in the full procedure. [InkProductReuse.lean](InkProductReuse.lean)

### Proposed digit-product recall trial

Acquire two two-write terms at the same relative worksheet ports. Restrict both lookups of `sevenFive` to the ordered pair `7 × 5`, and restrict both lookups of the other term to the remaining 99 pairs. Use a standing recall that samples both operand sites. Across all 100 pairs with fresh units and tens cells, the prediction is one matching root per pair. Its first deposit carries the high-digit lookup as the continuation. The predicted submission takes eight physical ticks and makes two marks, with recognition work charged separately. Prefixing `sevenFive` with east then west should retain its internal associations while removing its direct recall case. An occupied tens cell should prevent submission. These are unproved predictions. Any study or assessment gain needs a separate comparison. [Product control](InkProductReuse.lean) · [Controller](../../src/lean/InkControl.lean) · [Paid execution](../../src/lean/InkExecution.lean)

### Proposed standing-entry addition trial

Use the same aligned decimal worksheet, written-sum readout, and standing sweep entry for all pairs of natural numbers. Compare four organizations under common address capacity and charges.

| Acquired terms | Prerequisites for the sweep |
| --- | --- |
| Sweep | None |
| Standalone ordered digit lookup and sweep | Digit lookup before sweep |
| Carrying column and sweep | Carrying column before sweep |
| Standalone ordered digit lookup, carrying column, and sweep | Digit lookup before carrying column before sweep |

Check the full-domain guarantee for each organization before comparing preparation work, study peak, and execution charges. The standing sweep uses directed instructions and has no open recalls. Test whether the standalone lookup adds a competing response that writes the intended digit but carries a different continuation. This can increase recognition work. The directed sweep still follows its fixed instructions. The standing-entry verdicts for this trial are open. [DAG model](../../src/lean/InkDAG.lean) · [Recognition law](../../src/lean/InkOverlap.lean)

## Comparing addition worksheet conventions

The same frozen addition task accepts a natural-number sum under both worksheet conventions. The canonical worksheet uses the shortest common width that fits the operands. The padded worksheet allows any common width that fits, including arbitrarily many additional zeros at the most significant end. Every operand pair has a worksheet under both conventions. One carrying sweep solves every valid worksheet and takes 18 ticks per column plus two ticks for the final test. [InkAdditionRepresentation.lean](InkAdditionRepresentation.lean)

Each added high zero column takes 18 more sweep ticks for the same semantic input under the fixed-padding construction. For example, the sweep takes 20 ticks on the canonical display of `0 + 0` and 38 ticks with one extra column. [Fixed-padding tick theorem](InkAdditionRepresentation.lean)

## Grade 4 worksheets and joint assessment

[Suite.lean](Suite.lean) gives all 22 frozen tasks typed mathematical inputs and answers. [Joint.lean](Joint.lean) checks that each provided worksheet procedure runs and submits an accepted answer for every valid worksheet of its task. Initial worksheet setup, including guide marks and padding, is supplied by the display. Runtime reads, writes, movements, and control are carried out by the procedures.

The individual correctness proofs select a procedure by task label. The same joint presentation cannot be served by one standing Ink controller. The two requests \(1/2+1/2\) and \(1/2-1/2\) start from the identical board and use the same reduced-fraction readout. That readout would have to assign the common submission both the value one and the value zero. Lean proves the obstruction for every standing memory, at all prices and recognition laws. [Shared fraction display](InkJointSharedDisplay.lean)

[Long division](InkDivideFrame.lean) brings down each dividend digit and tries subtraction until the carry reports the first failure. It writes the quotient and remainder in fresh bands and retains the divisor for improper-to-mixed conversion. [Euclidean GCD](InkGcdCorrect.lean) runs the same division program and copies each computed divisor and remainder into the next worksheet. It stops when the written remainder is zero. The steps that copy and align the next pair are part of the charged Ink execution.

[Fraction comparison](InkFractionCompare.lean) displays each fraction once. Its numerator runs along its own track, and its denominator runs along the left margin. The program copies the two denominator cues across at every band, accumulates both cross-products, and compares the resulting digits. The interleaved column takes four eastward steps in place of the ordinary column’s two, adding two units of study work. [The checked comparison path](InkFractionCompareStudy.lean) reuses that column twice. Its 317 units comprise 157 for paired production and 160 for decimal comparison. The comparison complements the right digit, adds the left digit, and compares the resulting sum with nine. The sum lookup is prepared at the comparison’s own worksheet ports. The comparison takes six more execution ticks per product column than the direct digit-order table, from two extra unary lookups. Its study peak is 105.

[Factor listing and primality](InkFactors.lean) share the worksheet trial. It divides by the current trial divisor, compares the written quotient with the divisor, and checks the written remainder. The search stops once the quotient is smaller than the divisor or the pair is a square. Primality starts at two and can also stop at the first nontrivial pair. Factor listing starts at one. Its readout reads small factors down the worksheet and their corresponding partners back up, with a square contributing one entry. [The factor-list proof](InkFactorsReadout.lean) verifies that this yields the ascending list required by the contract. [The study proof](InkFactorsStudy.lean) reuses the mastered division program when preparing the shared trial. Both search programs reuse that same mastered trial. The three study steps cost 2,046 investment at peak 105.

| Input | Trials | Division ticks | Comparison ticks | Remainder checks | Outcome marks | Decision and reload ticks | Outer search control | Total execution ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Factors of 36 | 6 | 12,442 | 1,548 | 324 | 24 | 7,902 | 20 | 22,260 |
| Is 29 prime? | 5 | 9,365 | 1,290 | 270 | 20 | 6,103 | 17 | 17,065 |
| Factors of 121 | 11 | 25,812 | 4,191 | 759 | 44 | 19,697 | 35 | 50,538 |

The execution counts include copying the original dividend back onto a fresh band, incrementing the trial divisor, and charging the checks that move or stop the search.

[Least common multiple](InkLcmCorrect.lean) keeps two written lists of multiples. The worksheet presents each given base beside its identical first list entry. At each comparison it advances the smaller entry by one copy of its base. Equal entries end the search. The proof gives exactly `lcm/a + lcm/b − 2` advances. The [study path](InkLcmStudy.lean) adds four mastered programs at 631 incremental investment and peak 105. It prepares the advancing column and comparison on their own worksheets, recalls the advancing column when studying how to extend a list, and recalls the comparison and list procedures in the full LCM search. The copied entries, return movements, and branch decisions incur their Ink charges. Direct study of the same worksheet has an achievable charge of 745 investment at peak 109. Each advance adds a full decimal band, so execution work grows with the advance count and the padded width.

The most advance-intensive of the 80 frozen LCM tests is 109 and 105. The reference evaluator returned 11,445 after 212 advances in 43.4 seconds on this checkout.

The fraction arithmetic proofs verify arbitrary-width worksheet execution through the reduction boundary. The add and subtract worksheets form two cross-products, combine their written digits, multiply the denominators, and copy both unreduced rows into the reducer. Fraction times whole uses ordinary multiplication and carries the original denominator forward. Digit transport, alignment, and padding are charged. [The shared reducer](InkReductionCorrect.lean) proves that the written outputs are in lowest terms and represent the original values. The fraction charges are larger because digit transport expands into ten separate branches in the written procedure, one per digit. Each branch includes its travel. Reusing the reducer lowers decimal conversion’s achievable preparation work from 8,567 to 7,323 and its peak from 16 to 14. The reuse rule still charges the reducer’s physical outline, so every written travel branch still contributes to preparation work.

[Expression evaluation](InkExprCorrect.lean) uses the given parsed syntax to display postfix tokens. The display spaces the tokens into separate workspaces and supplies the guide marks and zero padding. The workspace width is set by the sum of the displayed literal lengths plus one digit. Execution then transports the written operands into the established addition, subtraction, multiplication, or division worksheet. It calls those four mastered arithmetic procedures directly. The reference evaluator returned 5 for `2 + 3` in 5,790 Ink ticks and 4 for `(6 × 2) ÷ 3` in 19,970 ticks. These counts exclude open-cue retrieval. The study charge includes each operator branch and its digit transport.

## Build

Use Lean 4.35.0. The build compiles against the [Ink sources in this checkout](../../src/lean/). From this directory, run:

```sh
./build.sh
```

The script checks the methods and examples, regenerates `DAG.md`, and compiles the Ink proofs. Put `lean` on `PATH` or set `LEAN` to its executable path. To regenerate the SVGs, run `python3 render-dag.py` with Graphviz's `dot` on `PATH`.
