> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Verification Note — C3c production integration · Baseline 340e467**

The production compiler consumes solved observations offline and emits canonical
C2 binary images. The verifier decodes those bytes and replays public C1
incidence through `c2.Machine`. Acceptance and workload eligibility are checked
offline. [Audited C3c Revision 1](C3c-structured-and-unary-discovery.md)

Production C2 uses its own canonical byte encoding. Counts, behavior and
resource charges are the comparison with the audited experimental images.

## Scans and representation

| Scan | Train + held | Bits | Peak cells / ticks |
| --- | ---: | ---: | ---: |
| Order | 10,000 + 6 | 6,528 | 15 / 198 |
| Round | 100 + 9 | 2,064 | 15 / 171 |
| Metres | 10 + 4 | 1,632 | 16 / 139 |
| Hours | 80 + 6 | 3,808 | 16 / 193 |
| Printed ×10 | 10 + 4 | 1,792 | 9 / 93 |
| Printed ×100 | 10 + 4 | 1,984 | 10 / 99 |

All six scans matched their stored transition identities and passed held-out
replay. Round selected a separate first-event table and two recurrent states.
Both printed shortcuts checked the full constant factor word and rejected
other factors. Additional binary probes exercised printed traversal with a
two-event flush and unary terminal classification.

The short-block codec round-tripped all 110 one- and two-symbol blocks at
their original widths. All Expand, Fraction → Decimal and Decimal → Fraction
prompts passed via the 20-slot window routine and fitted literal routing.
Their train/held splits were 86/4, 106/4 and 106/4.

## Arithmetic and recursion

The record fits recovered the two-call Regroup and Improper programs and
the one-call Sum and Times programs. MixedExpr and Contract independently
recovered the same Add/Mul binding. Contract replay covered all 90 standard
expansions and Regroup covered all 90 legal count pairs in their finite slices.
Both tree images evaluated the two deeper probes outside the benchmark syntax,
yielding 5,895 and 1,044. The legal sum of two seven-digit products used 116
cells and 19,022 ticks under the global meter and hit the 10,000-tick skill limit.

Standalone Mul and Times each occupy 1,440 fewer bits than in Revision 1.
They include the in-place Add action and its tables, so their linked bodies
need no standalone Add entry routine. Their replay tick and paper costs match.

## Linked C5 solve

The shared word-copy routine lets the eight-skill image fit exactly 256 low
slots, with counts `(C, D, K, V) = (251, 5, 410, 20)` and 15,072 bits.
The eight workloads reproduced the baseline tick totals of 1,245, 642, 3,246,
5,092, 15,410, 741, 1,907 and 1,877 in dispatch order. Peaks were 38 cells and
1,866 ticks per prompt. Mul made 57 calls to the in-place Add action on its
own workload.

Faithful C5 returned **OPTIMAL** with objective and bound **60,338**. The order
has depth three, ten strict pairs and seven covers.

- Add → Mul, Regroup, Sum
- Sub → Regroup
- Mul → MixedExpr, Times, Improper

MixedExpr and Improper also call Add directly. Those two pairs are transitive
in the order. The result is for this fixed, replayed catalogue.

## Controls and regressions

The digit reversal moved the blank to 9 and the operator-tag swap reversed the
fitted MixedExpr binding. All 86 renamed Hours and ten renamed MixedExpr runs
passed. The six firewall pairs agreed tickwise and on final paper, outputs and
costs. They covered two valid prompts, an absent field, an out-of-alphabet
cue, an unknown tag and paper exhaustion.

`verify_c3c.py` completed in about 2.4 seconds wall time. The unchanged
`verify_c4.py` and `verify_c3b_c5.py` passed. All three used `/usr/bin/python3`
with `PYTHONDONTWRITEBYTECODE=1` and `PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src`.
