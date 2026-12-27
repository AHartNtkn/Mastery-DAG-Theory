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

## Joint Ink study and assessment

[Suite.lean](Suite.lean) gives all 22 frozen tasks typed contracts and rejects undecodable submissions. [Joint.lean](Joint.lean) checks one study sequence for sixteen full-domain tasks using fourteen Ink procedures. These are the programs selected and executed by the joint assessment. The separately verified methods in [Methods.lean](Methods.lean) witness that each contract has answers.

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
    V["Place-value extraction · 29 / 25"]
    F["Fraction-to-decimal conversion · 14 / 3"]
```

The full sequence costs **4,508 investment** at **peak 58**. Every assessment visits its full procedure once. At the shared open cue, its time charge is its execution ticks plus twenty-three for the other mastered programs.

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

## Build

Use Lean 4.35.0. The build compiles against the [Ink sources in this checkout](../../src/lean/). From this directory, run:

```sh
./build.sh
```

The script checks the methods and examples, regenerates `DAG.md`, and compiles the Ink proofs. Put `lean` on `PATH` or set `LEAN` to its executable path. To regenerate the SVGs, run `python3 render-dag.py` with Graphviz's `dot` on `PATH`.
