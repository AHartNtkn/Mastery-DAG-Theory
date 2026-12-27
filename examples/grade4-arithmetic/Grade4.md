# Grade 4 arithmetic in Lean

[Tasks.lean](Tasks.lean) specifies the 22 [frozen Grade 4 benchmark tasks](../../benchmarks/grade4_tasks.py) independently of their methods. [Methods.lean](Methods.lean) proves each named method correct on its full contract domain, using the column procedures in [Arithmetic.lean](Arithmetic.lean). [Examples.lean](Examples.lean) checks representative answers for every task, including `5/100 → 0.05`, `10/100 → 0.10`, and `8/6 → (1, 2, 6)`.

Expression inputs are supplied as parsed, ordered syntax trees. Their shape retains grouping, operand order, and precedence. Decimal values retain one or two fractional digits, including leading and trailing zeros in that field. Fractions retain their displayed numerator and denominator. Both GCD and LCM take positive integers, as the frozen benchmark's `verify_suite` explicitly requires.

The [method call DAG](DAG.md) records calls found in Lean definitions. The [method diagrams](diagrams/README.md) visualize those calls by task family. The Ink results below concern study and assessment of written arithmetic procedures on a board.

## Ink addition preparation

[InkDecimal.lean](InkDecimal.lean) proves that the same carrying sweep solves addition for every pair of natural numbers. It displays aligned decimal rows, starts with carry zero, and uses a partial readout that checks the output digits. [InkTriangle.lean](InkTriangle.lean) assembles the 100 ordered digit facts by swapping and joining the 55 unordered facts, including doubles. The standalone unordered lookup takes the smaller digit first. Swapping the two input columns occurs during assembly of the ordered lookup, which can be used inside a column or inside the sweep itself.

```mermaid
flowchart LR
    E["Empty mastery"]
    U["55 unordered facts"]
    F["100 ordered facts"]
    C["Carrying column"]
    S["Addition sweep"]
    E --> S
    E --> F
    E --> U
    U --> F
    U --> C
    U --> S
    F --> C
    C --> S
```

Each arrow shows successive program choices along a checked path. Each study step retains all earlier mastery. Programs may be attempted whenever their study charge is achievable in the current mastery state, and the diagram imposes no prerequisite gates. The prices for ticks, bindings, slots, focus, and rival retrieval are all one. Peak is the greatest study load reached along the path. Assessment time uses the same correct sweep and open cue on every row. The last column gives the extra time compared with the first row.

| Repertoire | Programs studied in order | Study work | Study peak | Extra assessment time |
|---|---|---:|---:|---:|
| Direct | Sweep | 197 | 105 | 0 |
| Ordered facts, column, sweep | Ordered facts → column → sweep | 216 | 103 | 2 |
| Unordered facts, ordered facts, column, sweep | Unordered facts → ordered facts → column → sweep | 177 | 58 | 3 |
| Unordered facts, ordered facts, column, sweep | Unordered facts → column → sweep | 173 | 58 | 2 |
| Unordered facts, ordered facts, column, sweep | Unordered facts → sweep | 158 | 58 | 1 |

The table reports achievable charges for these paths. The Ink study and assessment proofs cover addition and use the specific supplied repertoire, board layout, and prices.

[InkDominance.lean](InkDominance.lean) proves that two repertoires strictly dominate the sweep-only repertoire for addition under the fixed board interface and unit prices. The first offers all four programs. The second offers just the unordered facts and the sweep. Each preserves every pass available to the singleton. Any equivalent realization of the sweep studied from empty mastery has peak at least 105. The unordered-facts-then-sweep path passes a peak limit of 58 for every addition input and separates each of these repertoires from the singleton.

## Comparing addition worksheet conventions

The same frozen addition task accepts a natural-number sum under both worksheet conventions. The canonical worksheet uses the shortest common width that fits the operands. The padded worksheet allows any common width that fits, including arbitrarily many additional zeros at the most significant end. Every operand pair has a worksheet under both conventions. One carrying sweep solves every valid worksheet and takes 18 ticks per column plus two ticks for the final test. [InkAdditionRepresentation.lean](InkAdditionRepresentation.lean)

With the same sweep-only repertoire, the canonical convention strictly dominates the padded convention. Any successful padded prescription works on the canonical worksheets, since they are among the padded worksheets with the same semantic inputs and readout. A time limit of 18 ticks per canonical column plus two separates the two conventions. For `0 + 0`, the limit is 20 ticks, and a legal worksheet with one extra column costs at least 38 ticks. Both conventions offer exactly the same knowledge. The gain comes from assessing fewer legal worksheets per operand pair. A comparison that intends to isolate mastery gains must account for that difference in what learners are asked to handle.

A fixed-padding control gives each operand pair exactly one worksheet on each side. Adding a fixed number of high zero columns costs 18 assessment ticks per added column for the same mastered sweep. With one extra column, the canonical-width time limit passes under the canonical convention and fails under the fixed-padding convention for every licensed prescription. This separation measures the extra written work even when the number of legal worksheets per input is equal. [InkAdditionRepresentation.lean](InkAdditionRepresentation.lean)

## Joint Ink study and assessment

[Suite.lean](Suite.lean) gives all 22 frozen tasks typed mathematical inputs and answers. [Joint.lean](Joint.lean) checks one study sequence for all twenty-two task contracts using twenty Ink procedures. After the common study sequence, the assessor may choose any one task label and any valid worksheet for that task. The worksheets are exactly the boards produced by the existing display conventions. For a fixed task label, each valid board determines its mathematical input. The assessment rejects submissions whose written answers cannot be decoded. The strict-dominance theorems above concern addition alone. The separately verified methods in [Methods.lean](Methods.lean) witness that each contract has answers.

[Open the joint Ink study graph (SVG)](diagrams/ink-study.svg). The diagram tracks mastery and reuse. The separate [Methods call graph](DAG.md) records calls in the mathematical methods.

Initial worksheet setup, including printed padding and guide marks, is free in this Ink model. The execution charges cover runtime reads, writes, movements, and control.

The arrows show reuse in the checked study sequence. Independent steps can start without mastered programs. Each node gives its investment and study peak under unit prices.

```mermaid
flowchart LR
    A["Unordered addition facts · 59 / 58"] --> C["Carrying column · 95 / 41"]
    C --> S["Addition · 19 / 5"]
    C --> D["Subtraction · 35 / 14"]
    D --> Q["Whole-number comparison · 67 / 35"]
    D --> L["Long division and improper-to-mixed conversion · 403 / 20"]
    L --> G["Greatest common divisor · 505 / 18"]
    L --> E["Test a divisor and mark its pair · 438 / 25"]
    A --> E
    E --> FS["Factor listing · 755 / 29"]
    E --> PS["Primality · 755 / 29"]
    Q --> Z["Decimal comparison · 74 / 15"]
    S --> R["Rounding · 39 / 12"]
    A --> M["Multiplication column · 188 / 23"]
    U["Product units facts · 59 / 58"] --> M
    T["Product tens facts · 59 / 58"] --> M
    M --> P["Multiplication and mixed-to-improper conversion · 71 / 7"]
    A --> B["Interleaved multiplication column · 190 / 23"]
    U --> B
    T --> B
    B --> K["Fraction comparison · 219 / 23"]
    A --> K
    A --> LA["Add a base to a multiple · 111 / 41"]
    A --> LC["Compare the current multiples · 65 / 23"]
    LA --> LL["Advance one list · 36 / 5"]
    LL --> LM["Least common multiple · 223 / 18"]
    LC --> LM
    B --> FP["Paired cross-products · 157 / 14"]
    A --> FN["Add cross-products · 113 / 43"]
    A --> FD["Subtract cross-products · 126 / 43"]
    P --> FH["Denominator product and handoff · 3984 / 6"]
    G --> FR["Reduce fraction · 8528 / 16"]
    L --> FR
    FR --> DF["Decimal-to-fraction conversion · 7323 / 14"]
    FP --> FA["Fraction addition · 11007 / 7"]
    FP --> FB["Fraction subtraction · 11010 / 7"]
    FN --> FA
    FD --> FB
    FH --> FA
    FH --> FB
    FR --> FA
    FR --> FB
    FR --> FW["Fraction times whole · 9113 / 7"]
    P --> FW
    S --> X["Expression evaluation · 13204 / 12"]
    D --> X
    P --> X
    L --> X
    V["Place-value extraction · 29 / 25"]
    F["Fraction-to-decimal conversion · 14 / 3"]
```

The published sixteen-task sequence remains checked at 4,508 investment and peak 58 in [the LCM release](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/5462a1b3a11c0ced3d0d8a66328d47d36226cdde/examples/grade4-arithmetic/Joint.lean). The expanded sequence costs **69,073 investment** at **peak 58**. Every assessment visits its full procedure once. At the shared open cue, its time charge is its execution ticks plus thirty-three for the other mastered programs.

The verified preparation paths for [addition](InkTriangle.lean), [subtraction](InkSubtract.lean), [whole-number comparison](InkCompare.lean), [decimal comparison](InkCompareDecimal.lean), [rounding](InkRound.lean), and [multiplication](InkMultiplyStudy.lean) use the arrows above. [InkPlaces.lean](InkPlaces.lean) implements place-value extraction and fraction-to-decimal conversion. Multiplication starts with a zero accumulator. [Mixed-number conversion](InkMixed.lean) starts the same program with the given remainder and reads the unchanged denominator from the worksheet. Both readouts validate the written numerator or product. Mixed conversion starts on a prearranged multiplication worksheet. Recognizing ordinary mixed-number notation and setting up that worksheet are outside the verified execution. Work done by the display to set up a board is outside the Ink execution charge.

[Long division](InkDivideFrame.lean) brings down each dividend digit and tries subtraction until the carry reports the first failure. It writes the quotient and remainder in fresh bands and retains the divisor for improper-to-mixed conversion. [Euclidean GCD](InkGcdCorrect.lean) runs the same division program and copies each computed divisor and remainder into the next worksheet. It stops when the written remainder is zero. The steps that copy and align the next pair are part of the charged Ink execution.

[Fraction comparison](InkFractionCompare.lean) displays each fraction once. Its numerator runs along its own track, and its denominator runs along the left margin. The program copies the two denominator cues across at every band, accumulates both cross-products, and compares the resulting digits. The interleaved column takes four eastward steps in place of the ordinary column’s two, adding two units of study work. [The checked comparison path](InkFractionCompareStudy.lean) reuses that column twice. Its 219 units comprise 157 for paired production and 62 for decimal comparison. The comparison complements the right digit, uses the mastered addition facts, and compares the resulting sum with nine. It takes six more execution ticks per product column than the direct digit-order table, from two extra unary lookups. Its own study peak is 23.

[Factor listing and primality](InkFactors.lean) share the worksheet trial. It divides by the current trial divisor, compares the written quotient with the divisor, and checks the written remainder. The search stops once the quotient is smaller than the divisor or the pair is a square. Primality starts at two and can also stop at the first nontrivial pair. Factor listing starts at one. Its readout reads small factors down the worksheet and their corresponding partners back up, with a square contributing one entry. [The factor-list proof](InkFactorsReadout.lean) verifies that this yields the ascending list required by the contract. [The study proof](InkFactorsStudy.lean) derives the comparison sum from the unordered addition facts and witnesses all oriented rows using completed division trials. Both search programs reuse that same mastered trial. The three study steps cost 1,948 investment at peak 29. The proved path that reuses division directly with the full comparison sum table costs 1,924 for both searches at peak 107.

| Input | Trials | Division ticks | Comparison ticks | Remainder checks | Outcome marks | Decision and reload ticks | Outer search control | Total execution ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Factors of 36 | 6 | 12,442 | 1,548 | 324 | 24 | 7,902 | 20 | 22,260 |
| Is 29 prime? | 5 | 9,365 | 1,290 | 270 | 20 | 6,103 | 17 | 17,065 |
| Factors of 121 | 11 | 25,812 | 4,191 | 759 | 44 | 19,697 | 35 | 50,538 |

The execution counts include copying the original dividend back onto a fresh band, incrementing the trial divisor, and charging the checks that move or stop the search. The joint assessment adds the open-cue time charge to those counts.

[Least common multiple](InkLcmCorrect.lean) keeps two written lists of multiples. The worksheet presents each given base beside its identical first list entry. At each comparison it advances the smaller entry by one copy of its base. Equal entries end the search. The proof gives exactly `lcm/a + lcm/b − 2` advances. The [study path](InkLcmStudy.lean) adds four mastered programs at 435 incremental investment and peak 41 after the unordered addition facts are mastered. It reuses the unordered addition facts for the comparison and advancing column. The copied entries, return movements, and branch decisions incur their Ink charges. Direct study of the same worksheet has an achievable charge of 745 investment at peak 109. Each advance adds a full decimal band, so execution work grows with the advance count and the padded width.

The most advance-intensive of the 80 frozen LCM tests is 109 and 105. The reference evaluator returned 11,445 after 212 advances in 43.4 seconds on this checkout.

The fraction arithmetic proofs verify arbitrary-width worksheet execution through the reduction boundary. The add and subtract worksheets form two cross-products, combine their written digits, multiply the denominators, and copy both unreduced rows into the reducer. Fraction times whole uses ordinary multiplication and carries the original denominator forward. Digit transport, alignment, and padding are charged. [The shared reducer](InkReductionCorrect.lean) proves that the written outputs are in lowest terms and represent the original values. The fraction charges are larger because digit transport expands into ten separate branches in the written procedure, one per digit. Each branch includes its travel. Reusing the reducer lowers decimal conversion’s achievable preparation work from 8,567 to 7,323 and its peak from 16 to 14. The reuse rule still charges the reducer’s physical outline, so every written travel branch still contributes to preparation work.

[Expression evaluation](InkExprCorrect.lean) uses the given parsed syntax to display postfix tokens. The display spaces the tokens into separate workspaces and supplies the guide marks and zero padding. The workspace width is set by the sum of the displayed literal lengths plus one digit. Execution then transports the written operands into the established addition, subtraction, multiplication, or division worksheet. It calls those four mastered arithmetic procedures directly. The reference evaluator returned 5 for `2 + 3` in 5,790 Ink ticks and 4 for `(6 × 2) ÷ 3` in 19,970 ticks. These counts exclude open-cue retrieval. The study charge includes each operator branch and its digit transport.

## Build

Use Lean 4.35.0. The build compiles against the [Ink sources in this checkout](../../src/lean/). From this directory, run:

```sh
./build.sh
```

The script checks the methods and examples, regenerates `DAG.md`, and compiles the Ink proofs. Put `lean` on `PATH` or set `LEAN` to its executable path. To regenerate the SVGs, run `python3 render-dag.py` with Graphviz's `dot` on `PATH`.
