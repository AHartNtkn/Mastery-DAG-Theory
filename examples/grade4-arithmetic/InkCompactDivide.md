# Division without copying failed trials

> **Do not add Ink programs or proofs here.** Ink departs from the approved model of a skill. [This model is being replaced](../../docs/research/results/ink-cognitive-control.md#this-model-is-being-replaced).

Draft diagnostic. This alternative lowers the cost of the current long-division worksheet by leaving the remainder, divisor, unread dividend, and quotient in place when a subtraction fails. It still computes each trial subtraction and copies all tracks on bring-down and success. The public division display and readout are shared with the original program.

The Lean study proves cold preparation of 495 units at peak load 109. The original outline has a cold preparation charge of 593 units at the same peak. Both pairs give achievable preparation bounds. Minimum preparation and assessment after mastery are outside this diagnostic. All 300 frozen training cases and 130 frozen test cases returned the expected quotient and remainder in both runs. Each case used fewer marks, ticks, cursor steps, and raw-row work. Raw-row work charges physical ticks plus the direct binding cost of assembling unfamiliar tables from their rows, plus one unit for each guard or probe. The measured raw-row live load stayed at 109.

| Cases | Marks, original → compact | Physical ticks | Cursor steps | Raw-row work |
| --- | ---: | ---: | ---: | ---: |
| Frozen training | 42,265 → 38,455 | 298,009 → 266,569 | 67,707 → 57,357 | 1,361,374 → 1,287,934 |
| Frozen test | 66,435 → 61,744 | 433,363 → 397,963 | 87,024 → 76,667 | 2,148,718 → 2,062,222 |
| Public display of 95 ÷ 187 | 84 → 64 | 624 → 478 | 148 → 102 | 2,596 → 2,234 |
| Separate five-column display of 00095 ÷ 00187 | 285 → 210 | 2,109 → 1,539 | 465 → 310 | 8,551 → 7,161 |

The experiment isolates the cost of copying after failure. The compact program still writes 210 marks for the padded division whose quotient is zero, so the remaining subtraction and bring-down work accounts for most of the worksheet. Full-domain correctness and reuse by other division callers have only been established for the original program.

## Reproduce

Run from the repository root with Lean 4.35 and Python on the path. The study reads both complete frozen splits from the benchmark module and reports the two separate diagnostic cases. It fails if either program declines, exhausts fuel, or produces the wrong result.

```sh
examples/grade4-arithmetic/build-ink.sh
example_dir=examples/grade4-arithmetic
export LEAN_PATH="$example_dir/.ink-build"
lean -o "$LEAN_PATH/InkCompactDivide.olean" "$example_dir/InkCompactDivide.lean"
python - <<'PY' | lean --run "$example_dir/InkCompactDivideStudy.lean"
from benchmarks.grade4_tasks import _build_divmod

task = _build_divmod()
for split in ("train", "test"):
    for example in getattr(task, split):
        print(split, *example.inputs, sep=",")
PY
```
