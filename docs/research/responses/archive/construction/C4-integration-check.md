**Verification Note — C4 production integration · Baseline bf0087f**

# C4 production integration

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

The production module implements the finite searches and lowering in
[C4 Revision 1](C4-symbolic-factorization-and-schedules.md). Discovery is offline.
The emitted controllers run through the C2 canonical binary decoder and
zero-ALU interpreter. The C5 catalogue prices successful linked submissions.

## Reproduction

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/verify_c4.py
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/verify_c3b_c5.py
```

The C4 verifier passed in **0.48 s** wall time with system Python 3.10.12 and
OR-Tools 9.8.3296. The C3b/C5 regression passed in **10.44 s**. The package imports
OR-Tools when C5 solves.

## Discovery and standalone replay

- Decimal power sums and digit folds each retain one of 20 codecs, then reject
  1,800 of 2,000 extensions by gcd divisibility. The two searches agree on both
  residual rows and all 400 directional cells. The ten §2 prompts match the
  stated answers and charges, including both long examples.
- I.1 certifies four of 34 terms by exact rational identities. I.27 certifies
  four of 32 normals by polynomial separation and 116 of 157 region lists by
  coverage. The bare `no` and every singleton half-plane attempt fail. The
  three geometry controllers replay with consistently renamed point labels.
- ZX compares 129 singles and 3,137 sequential pairs by exact tensor entries.
  It finds 1,715 matching pairs and 1,949 target hits. Green–green, red–red
  and Hadamard–Hadamard are the three total blocks. The scalar and Boolean
  controls distinguish exact equality. All 65 supported rewrites pass, with
  reciprocal wires and correct port owners. The red control stops unresolved.

| Standalone image | Bits | Paper | Ticks |
| --- | ---: | ---: | ---: |
| Decimal | 8,576 | as in §2 | as in §2 |
| I.1 | 672 | 7 | 20 |
| I.27 plane | 1,024 | 8 | 31 |
| I.27 split | 1,760 | 15 | 54 |
| ZX | 4,192 | as in §4 | as in §4 |

## Linking and C5

Production C2 places descriptors after the full code section and addresses them
in eight bits. The §5 split layout needs 254 code slots and five descriptors,
exceeding the 256-slot limit. The split linker directs the four guarded blocks
to one shared `FAIL` instruction. This fits without changing dispatch or replay
charges. The plane image fits with the original code count.

| Linked policy | Slots `(C,D,K,V)` | Bits | Sep ticks | C5 objective |
| --- | --- | ---: | ---: | ---: |
| Plane | `(231,5,416,24)` | 14,592 | 34 | 38,693 |
| Split | `(251,5,416,24)` | 15,232 | 57 | 38,739 |

Both images cover the 77 listed successful contexts. Linked dispatch adds two
ticks for I.1, three for Sep and four for decimal and ZX. Forward, inverse,
I.1 and ZX cost 719, 742, 22 and 17,827 ticks across their respective workloads.
The two complete images are incompatible storage atoms. Each policy has five
rehearsals with empty support. Each deployment requires its corresponding
transfer. CP-SAT selects the plane atom at the 16,384-bit cap and reports an
empty prerequisite order. Forcing split reproduces its priced objective. A
budget one bit below the plane image is infeasible.

These schedules cover the listed workloads. Geometry certificates apply over
the stated ordered Euclidean fields. The ZX controller applies to the guarded
leading patch of well-formed C1 graphs.
