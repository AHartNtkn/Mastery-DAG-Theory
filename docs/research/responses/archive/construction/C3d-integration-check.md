> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Verification Note — C3d production integration · Baseline 569be6d**

The integration replays the audited division search and execution in the
unified `mastery_dag.c123` package.
[C3d Revision 1](C3d-division-and-inverse-product.md)

## Discovery and routing

C3a is refit from the 10,000 forward Add triples with both inverse ports
projected. The four selected forward and inverse tables contain 400 cells.
The carry and borrow identities certify their use with high blank padding.
Division discovery sees the frozen tables and 267 public word tuples. The
benchmark and requested inputs in the training box are reserved across all
four task families, including rows whose driver starts with a reserved prefix
at the same divisor.

| Search | Trials | Fits |
| --- | ---: | ---: |
| Stopping action and driver | 88 | 1 |
| Advancing action and seed | 440 | 2 |
| Traversal and two insertions | 2,116 | 6 |

The first action applies `I(d, s)` until the first failure. Its success count
fits `F(t, 1)` from seed `0`, with an equivalent cue transpose. The first
printed fold appends the arriving digit to the remainder and a blank to the
quotient before processing each subsequent prefix. On `100/3` it returns
`(33, 1)`. The reverse fits return `(3, 1)`.

The public-field joins recover `(1,0) → (2)` for ExactDiv and MultComp on
85 rows each and `(0,1) → (2,3,1)` for ImproperToMixed on 225 rows. The exact
tags share one entry body. Mixed allocates a fresh denominator copy.

## Production C2 replay

Both six-mode images are encoded and decoded by `c2.Image` and executed by
`c2.Machine`. Production uses big-endian canonical framing and copies a null
from the idle register for the final chain reversal. Revision 1's prototype
uses little-endian framing and a null literal there. The instruction counts,
size charges, and sampled meter results match.

| Image | Instructions | Descriptors | Index entries | Payload pairs | Bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Single | 172 | 4 | 400 | 20 | 12,352 |
| Prefix | 176 | 4 | 400 | 20 | 12,480 |

Both images pass all 18 Grade 4 benchmark prompts under the skill meter.
The table gives ticks and allocated cells for representative DivRem replays.

| Prompt | Single | Prefix |
| --- | ---: | ---: |
| `999/7` | 8,416 / 11 | 541 / 11 |
| `999/1` | 10,000 / 10 (timeout) | 1,431 / 11 |
| `9999999/1` | 10,000 / 17 (timeout) | 4,979 / 23 |

Single finishes `169/1` in 9,979 ticks and needs 10,047 ticks for `170/1`,
which times out at the 10,000-tick skill limit. With only the global meter,
`340/1` finishes in 19,946 ticks and `341/1` times out at 20,000. Both large
single-image timeouts also reproduce Revision 1's global tick and paper charges.

## Controls and C5

Digit reversal conjugates the 400 cells and moves the blank and seed to 9
and the advance literal to 8. All 1,194 prompt outcomes and costs per image
agree across encodings. This corpus checks the cutoff endpoints directly.
The independent meter formula agrees on 2,808 division-family replays with
the skill clock applied. Revision 1's prefix bound is 5,536 ticks and 36 cells.
The six firewall cases agree tickwise under opposite offline verdicts and
reproduce Revision 1's global stop outcomes, costs, and paper counts.

The common skill-feasible workload has 267 Add, 225 Sub, 277 DivRem,
92 ExactDiv, and 230 ImproperToMixed prompts. The 16,384-bit budget fits
either atom individually. Faithful C5 selects prefix with objective and bound
**398,329**. The single-only solve returns **522,217**. The eight strict pairs
have four covers, **Add, Sub → DivRem → ExactDiv, ImproperToMixed**.
At `12/3`, each division entry invokes the pair body once. The body calls
the Add action four times and the Sub action ten or eleven times.

## Validation

`verify_c3d.py`, `verify_c3c.py`, and `verify_c4.py` passed. The C3d run took
about 2.3 seconds wall time. All three used `/usr/bin/python3` with
`PYTHONDONTWRITEBYTECODE=1` and `PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src`.
