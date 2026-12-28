> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Verification Note — C3e production integration · Baseline 54fb049**

The production [C3e module](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/c3e.py) reproduces the discoveries,
answers, image sizes, replay costs and C5 optima reported in [C3e Revision 1](C3e-lists-sieves-and-extremal-divisibility.md).
All executable costs come from the production C2 interpreter running decoded images.

## Discovery

- GCF fits one of 960 candidates on all 36 rows of `[1,6]²`. It returns the first word
  when the second is the blank singleton and otherwise updates to the second word and remainder.
- LCM fits 35 rows at depth three, retaining 1, 8, 94 and 1,758 plans by depth with 16 hits.
  Its first route computes GCF, divides the first field exactly and multiplies by the second field.
- Reduce fits 42 rows at depth three, retaining 1, 7, 79 and 1,453 plans with four hits.
  It divides each field by the shared GCF, including when the numerator is zero.
- Div and Batch each keep one path out of 400. It visits the input down to one.
  Each tests 82 predicates. Div selects a zero remainder and Batch Filter selects RR yes.
- Batch Mark selects strides and seeds 2, 3, 5 and 7 out of 5,621 pure candidates,
  then covers point 1. The independently fitted synthetic control uses seed 1,
  stride 3 and point 8 and produces every expected list through 60.

## Binary replay

| Standalone image | Instructions | Bits | Workload rows | Peak ticks / cells |
| --- | ---: | ---: | ---: | ---: |
| Arithmetic | 222 | 14,144 | 278 | 2,645 / 49 |
| Div | 61 | 5,728 | 100 | 6,948 / 31 |
| Batch Filter | 53 | 3,744 | 101 | 1,229 / 72 |
| Batch Mark | 87 | 3,136 | 101 | 4,378 / 174 |

The arithmetic peaks in the table cover the priced workload. Eight additional Reduce
stress rows passed. The Fibonacci input `610/987` took 4,592 ticks and 147 cells.
The held-out reductions `0/8` and `42/56` returned `0/1` and `3/4`.
Div(100) used 25 cells, and both batch images returned exactly the 25 primes through 100.

The production wire format is big-endian. For linked images, a marker in spare
operand bits of the first unconditional exit frames the low-slot descriptor region.
The encoder relocates PC targets and checks descriptor addresses. Decode round-trips
the canonical bytes and rejects a branch into the descriptor region.
Compact images retain their canonical bytes. C3a mask `001` retains SHA-256
`45627b9f60285cc7b42363b43f7375c1b5c4005a291d0a5d33d9921f17523de2`.

Both linked images passed 479 prompts per encoding, with unchanged per-skill tick
totals under the digit renaming `d → 9−d`. Six firewall pairs per image and encoding
matched full replays, including the malformed GCF and unknown-tag probes.
Trace collection is limited to these firewall checks.

## Linked C5 comparison

| Linked atom | Instructions | Bits | Peak ticks / cells | Optimal caps | Objective |
| --- | ---: | ---: | ---: | --- | ---: |
| Filter | 342 | 19,872 | 6,952 / 72 | Default and P=72 | 938,765 |
| Mark | 376 | 19,264 | 6,952 / 174 | L=19,264 | 1,258,641 |

C5 returned **OPTIMAL** with matching bounds at all three caps. The largest charged
skill footprint was 14,336 bits. Each solution has 21 strict pairs and 11 covers.
Add and Sub precede DivRem, which precedes GCF and ExactDiv. Both GCF and ExactDiv
precede both LCM and Reduce. The remaining covers are Add → Mul, Mul → LCM and
Sub → Div. These optima apply to the measured workloads and linked alternatives.

## Reproduce

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src /usr/bin/python3 scripts/verify_c3e.py
```

The standalone C3e verifier completes in about four seconds. The existing C123,
C3b/C5, C3c, C3d and C4 verifiers also passed with the same interpreter and environment.
