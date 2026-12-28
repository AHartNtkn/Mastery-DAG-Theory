> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**S1 Stress-Test on Unified C1-C5 Stack (C3a-C3e + C4 + C5) · Baseline 48fb204**

**PARTIAL.** The unmodified production stack supplies a correct zero-ALU C2 route for **31 of 31 declared benchmark families across all seven units** and C5 returns optimal 25-skill DAGs on the retained modular catalogue. This clears the sampled arithmetic integration test. The [S1 pass gate](../briefs/S1-scale-and-realism-grade4.md) requires full symbolic Grade 4 coverage, independently checked admissibility, and structural realism. The probe still omits substantial parts of that scope, declares rehearsal groupings and stage interfaces, and needs several executable images. A valid max-width expression also exceeds C2's per-skill clock. S1 stays open.

## Discovery and replay

The driver gives production fitters bounded solved rows from C1 and passes only raw inscriptions to the C2 interpreter. It selects compatible interfaces per family. C3a attempts two-word residual fitting on applicable numeric cuts and direct decision fitting on the prime cuts. C3b admits products and Boolean primes. C3c fits scans, format routing, expression bindings, and record composition. C3d fits stopping pairs, prefix traversal, and division result routing. C3e fits common-divisor reduction, composition, and ordered lists. The applicable C4 symbolic search is the affine decimal projection for Add and missing addend, including angle addition through Add. C4's Euclid and ZX inputs are outside the Grade 4 family signatures. The driver emits each family's stage admission and the C3a fit failures.

Each returned image is decoded from its canonical bytes. Replay checks the stop, probe hits, and the submitted C1 answer. C3e list grading also checks strict ascending order. There are **278 seed and 80 designated held entries** across the 31 families, counting the 0–100 prime prefix in both prime families. Thirty families have a designated held split. `prime100` is exhaustive over its declared domain and has no designated held cases. The split names come from C1. Some designated held cases enter a production fit cut. In particular, the Hours scan's training cut includes 36, while 12 is unseen. Decimal multiplication and the column arithmetic use separate bounded rectangles that can overlap benchmark cases. This is sample-level certification with the corresponding production fit checks and full-domain checks where explicitly stated.

### One verified controller per family

Costs are exact split peaks in `(A, P, T, L)` order. `L` is the canonical image size in bits, including linked routines. The full ledger below includes every admitted variant.

| Unit | Family | Seed / held replays | Controller | Seed APTL | Held APTL |
| ---: | --- | ---: | --- | --- | --- |
| 1 | `mixed_expression` | 2 / 1 | `C3c/arithmetic` | (20, 14, 356, 15,072) | (20, 20, 572, 15,072) |
| 1 | `multiplicative_comparison` | 3 / 2 | `C3d/prefix` | (20, 7, 327, 12,480) | (20, 14, 366, 12,480) |
| 2 | `standard_to_expanded` | 2 / 2 | `C3c/Expand` | (20, 6, 38, 1,440) | (20, 6, 38, 1,440) |
| 2 | `expanded_to_standard` | 2 / 2 | `C3c/Contract` | (20, 15, 242, 8,640) | (20, 15, 242, 8,640) |
| 2 | `regroup` | 2 / 2 | `C3c/arithmetic` | (20, 14, 171, 15,072) | (20, 14, 173, 15,072) |
| 2 | `compare` | 5 / 3 | `C3c/Order` | (20, 5, 70, 6,528) | (20, 15, 198, 6,528) |
| 2 | `round10` | 4 / 3 | `C3c/Round` | (20, 5, 72, 2,176) | (20, 15, 179, 2,176) |
| 3 | `add` | 6 / 4 | `C3a/001` | (20, 7, 94, 8,704) | (20, 21, 245, 8,704) |
| 3 | `missing_addend` | 3 / 2 | `C3a/001` | (20, 9, 127, 8,704) | (20, 16, 209, 8,704) |
| 3 | `subtract` | 3 / 2 | `C3a/001` | (20, 7, 106, 8,704) | (20, 16, 209, 8,704) |
| 4 | `times10` | 2 / 2 | `C3b/interned` | (20, 5, 89, 4,496) | (20, 9, 143, 4,496) |
| 4 | `times100` | 2 / 2 | `C3b/interned` | (20, 6, 101, 4,496) | (20, 10, 155, 4,496) |
| 4 | `multiply` | 5 / 4 | `C3b/interned` | (20, 5, 257, 4,496) | (20, 9, 692, 4,496) |
| 4 | `prime100` | 101 / — | `C3a/prime100/0/RR` | (20, 1, 10, 2,144) | — |
| 4 | `prime120` | 101 / 20 | `C3b/inverse` | (20, 1, 495, 8,576) | (20, 1, 597, 8,576) |
| 4 | `primes_up_to` | 2 / 1 | `C3e/Filter` | (20, 27, 406, 3,744) | (20, 72, 1,229, 3,744) |
| 4 | `divisors` | 3 / 2 | `C3e/divisors` | (20, 14, 1,371, 5,728) | (20, 25, 6,948, 5,728) |
| 4 | `gcf` | 3 / 2 | `C3e/arithmetic` | (20, 24, 596, 14,144) | (20, 34, 796, 14,144) |
| 4 | `lcm` | 3 / 2 | `C3e/arithmetic` | (20, 23, 904, 14,144) | (20, 42, 2,645, 14,144) |
| 5 | `exact_divide` | 3 / 2 | `C3d/prefix` | (20, 7, 326, 12,480) | (20, 14, 550, 12,480) |
| 5 | `divide_remainder` | 3 / 2 | `C3d/prefix` | (20, 8, 328, 12,480) | (20, 12, 395, 12,480) |
| 6 | `fraction_add` | 2 / 1 | `C3c/arithmetic` | (20, 6, 90, 15,072) | (20, 7, 91, 15,072) |
| 6 | `fraction_times_whole` | 2 / 2 | `C3c/arithmetic` | (20, 4, 120, 15,072) | (20, 5, 163, 15,072) |
| 6 | `mixed_to_improper` | 1 / 1 | `C3c/arithmetic` | (20, 8, 237, 15,072) | (20, 11, 367, 15,072) |
| 6 | `improper_to_mixed` | 1 / 2 | `C3d/prefix` | (20, 6, 126, 12,480) | (20, 9, 296, 12,480) |
| 6 | `reduce_fraction` | 2 / 2 | `C3e/arithmetic` | (20, 42, 1,333, 14,144) | (20, 49, 1,409, 14,144) |
| 6 | `fraction_to_decimal` | 2 / 2 | `C3c/ToDecimal` | (20, 3, 29, 1,824) | (20, 4, 34, 1,824) |
| 6 | `decimal_to_fraction` | 2 / 2 | `C3c/ToFraction` | (20, 4, 31, 1,856) | (20, 6, 41, 1,856) |
| 7 | `m_to_cm` | 2 / 2 | `C3c/Metres` | (20, 4, 37, 1,632) | (20, 8, 71, 1,632) |
| 7 | `hr_to_min` | 2 / 2 | `C3c/Hours` | (20, 4, 50, 3,808) | (20, 6, 71, 3,808) |
| 7 | `angle_add` | 2 / 2 | `C3a/001` | (20, 7, 95, 8,704) | (20, 10, 128, 8,704) |

All six direct C3a decision layouts pass at 100. Each passes only 7 of the 20 extension cases at 120. Refitting C3a on the complete 120 slice fails because 10 and 101 have the same two-symbol prefix and different decision values. Both C3b variants pass all 20 extension cases from the frozen 100 fit. C3d Single and Prefix both pass the benchmark division splits. On the common supplemental DivRem input `99 ÷ 3`, Single takes 1,637 ticks, C3d Prefix 376 and C3e's prefix core 355. C3e Filter and Sieve both enumerate every bound from 0 through 100 correctly. The divisor controller passes every input from 1 through 100.

For the valid C1 expression `9,999,999 × 9,999,999 + 9,999,999 × 9,999,999`, the 15,072-bit C3c controller times out at 10,000 ticks after allocating 67 cells. At the global clock of 20,000, it succeeds at **19,050 ticks and 116 cells**. The wide witness is separate from the sample catalogue.

Two other boundary probes also sit outside the priced workload. On the valid `9,999,999 ÷ 1`, C3d Single times out at `(20, 17, 10000, 12352)`. C3d Prefix succeeds at `(20, 23, 4979, 12480)`, and C3e's prefix core succeeds at `(20, 23, 4566, 14144)`. Both C3b prime controllers incorrectly accept 121 as prime outside the N=120 slice. Inverse costs `(20, 1, 625, 8576)`, and Scan costs `(20, 1, 3908, 7584)`.

<details>
<summary>All 107 family and image replay records</summary>

A cell gives accepted/count and the exact APTL tuple. Extra workloads are the remaining full list domains and the common supplemental division case. The script also emits failure witnesses and total tick prices.

| Family | Image | Seed | Held | Extra |
| --- | --- | --- | --- | --- |
| `mixed_expression` | `C3c/arithmetic` | 2/2 (20, 14, 356, 15,072) | 1/1 (20, 20, 572, 15,072) | — |
| `multiplicative_comparison` | `C3d/prefix` | 3/3 (20, 7, 327, 12,480) | 2/2 (20, 14, 366, 12,480) | — |
| `multiplicative_comparison` | `C3d/single` | 3/3 (20, 6, 290, 12,352) | 2/2 (20, 13, 7,420, 12,352) | — |
| `standard_to_expanded` | `C3c/Expand` | 2/2 (20, 6, 38, 1,440) | 2/2 (20, 6, 38, 1,440) | — |
| `expanded_to_standard` | `C3c/Contract` | 2/2 (20, 15, 242, 8,640) | 2/2 (20, 15, 242, 8,640) | — |
| `regroup` | `C3c/arithmetic` | 2/2 (20, 14, 171, 15,072) | 2/2 (20, 14, 173, 15,072) | — |
| `compare` | `C3c/Order` | 5/5 (20, 5, 70, 6,528) | 3/3 (20, 15, 198, 6,528) | — |
| `round10` | `C3c/Round` | 4/4 (20, 5, 72, 2,176) | 3/3 (20, 15, 179, 2,176) | — |
| `add` | `C3a/001` | 6/6 (20, 7, 94, 8,704) | 4/4 (20, 21, 245, 8,704) | — |
| `add` | `C3c/arithmetic` | 6/6 (20, 7, 103, 15,072) | 4/4 (20, 21, 258, 15,072) | — |
| `add` | `C3d/prefix` | 6/6 (20, 7, 95, 12,480) | 4/4 (20, 20, 230, 12,480) | — |
| `add` | `C3d/single` | 6/6 (20, 7, 95, 12,352) | 4/4 (20, 20, 230, 12,352) | — |
| `add` | `C3e/arithmetic` | 6/6 (20, 7, 105, 14,144) | 4/4 (20, 20, 236, 14,144) | — |
| `add` | `C3e/linked-Filter` | 6/6 (20, 7, 109, 19,872) | 4/4 (20, 20, 240, 19,872) | — |
| `add` | `C3e/linked-Sieve` | 6/6 (20, 7, 109, 19,264) | 4/4 (20, 20, 240, 19,264) | — |
| `add` | `C4/decimal` | 6/6 (20, 7, 93, 8,576) | 4/4 (20, 21, 244, 8,576) | — |
| `missing_addend` | `C3a/001` | 3/3 (20, 9, 127, 8,704) | 2/2 (20, 16, 209, 8,704) | — |
| `missing_addend` | `C4/decimal` | 3/3 (20, 9, 126, 8,576) | 2/2 (20, 16, 208, 8,576) | — |
| `subtract` | `C3a/001` | 3/3 (20, 7, 106, 8,704) | 2/2 (20, 16, 209, 8,704) | — |
| `subtract` | `C3c/arithmetic` | 3/3 (20, 7, 108, 15,072) | 2/2 (20, 16, 212, 15,072) | — |
| `subtract` | `C3d/prefix` | 3/3 (20, 6, 88, 12,480) | 2/2 (20, 15, 203, 12,480) | — |
| `subtract` | `C3d/single` | 3/3 (20, 6, 88, 12,352) | 2/2 (20, 15, 203, 12,352) | — |
| `subtract` | `C3e/arithmetic` | 3/3 (20, 6, 95, 14,144) | 2/2 (20, 15, 195, 14,144) | — |
| `subtract` | `C3e/linked-Filter` | 3/3 (20, 6, 99, 19,872) | 2/2 (20, 15, 199, 19,872) | — |
| `subtract` | `C3e/linked-Sieve` | 3/3 (20, 6, 99, 19,264) | 2/2 (20, 15, 199, 19,264) | — |
| `times10` | `C3b/interned` | 2/2 (20, 5, 89, 4,496) | 2/2 (20, 9, 143, 4,496) | — |
| `times10` | `C3b/iterated` | 2/2 (20, 5, 111, 3,376) | 2/2 (20, 9, 291, 3,376) | — |
| `times10` | `C3b/prepared` | 2/2 (20, 5, 89, 5,664) | 2/2 (20, 9, 143, 5,664) | — |
| `times10` | `C3c/Shift10` | 2/2 (20, 5, 59, 1,792) | 2/2 (20, 9, 93, 1,792) | — |
| `times10` | `C3c/arithmetic` | 2/2 (20, 5, 95, 15,072) | 2/2 (20, 9, 149, 15,072) | — |
| `times10` | `C3e/arithmetic` | 2/2 (20, 5, 102, 14,144) | 2/2 (20, 9, 158, 14,144) | — |
| `times10` | `C3e/linked-Filter` | 2/2 (20, 5, 106, 19,872) | 2/2 (20, 9, 162, 19,872) | — |
| `times10` | `C3e/linked-Sieve` | 2/2 (20, 5, 106, 19,264) | 2/2 (20, 9, 162, 19,264) | — |
| `times100` | `C3b/interned` | 2/2 (20, 6, 101, 4,496) | 2/2 (20, 10, 155, 4,496) | — |
| `times100` | `C3b/iterated` | 2/2 (20, 6, 123, 3,376) | 2/2 (20, 10, 303, 3,376) | — |
| `times100` | `C3b/prepared` | 2/2 (20, 6, 101, 5,664) | 2/2 (20, 10, 155, 5,664) | — |
| `times100` | `C3c/Shift100` | 2/2 (20, 6, 65, 1,984) | 2/2 (20, 10, 99, 1,984) | — |
| `times100` | `C3c/arithmetic` | 2/2 (20, 6, 107, 15,072) | 2/2 (20, 10, 161, 15,072) | — |
| `times100` | `C3e/arithmetic` | 2/2 (20, 6, 114, 14,144) | 2/2 (20, 10, 170, 14,144) | — |
| `times100` | `C3e/linked-Filter` | 2/2 (20, 6, 118, 19,872) | 2/2 (20, 10, 174, 19,872) | — |
| `times100` | `C3e/linked-Sieve` | 2/2 (20, 6, 118, 19,264) | 2/2 (20, 10, 174, 19,264) | — |
| `multiply` | `C3b/interned` | 5/5 (20, 5, 257, 4,496) | 4/4 (20, 9, 692, 4,496) | — |
| `multiply` | `C3b/iterated` | 5/5 (20, 5, 454, 3,376) | 4/4 (20, 9, 2,160, 3,376) | — |
| `multiply` | `C3b/prepared` | 5/5 (20, 5, 261, 5,664) | 4/4 (20, 9, 724, 5,664) | — |
| `multiply` | `C3c/arithmetic` | 5/5 (20, 5, 267, 15,072) | 4/4 (20, 9, 730, 15,072) | — |
| `multiply` | `C3e/arithmetic` | 5/5 (20, 5, 275, 14,144) | 4/4 (20, 9, 763, 14,144) | — |
| `multiply` | `C3e/linked-Filter` | 5/5 (20, 5, 279, 19,872) | 4/4 (20, 9, 767, 19,872) | — |
| `multiply` | `C3e/linked-Sieve` | 5/5 (20, 5, 279, 19,264) | 4/4 (20, 9, 767, 19,264) | — |
| `prime100` | `C3a/prime100/0/RR` | 101/101 (20, 1, 10, 2,144) | — | — |
| `prime100` | `C3a/prime100/1/RQ` | 101/101 (20, 1, 11, 1,744) | — | — |
| `prime100` | `C3a/prime100/2/RE` | 101/101 (20, 1, 12, 1,616) | — | — |
| `prime100` | `C3a/prime100/3/QR` | 101/101 (20, 1, 11, 1,984) | — | — |
| `prime100` | `C3a/prime100/4/QQ` | 101/101 (20, 1, 12, 1,728) | — | — |
| `prime100` | `C3a/prime100/5/QE` | 101/101 (20, 1, 13, 1,680) | — | — |
| `prime100` | `C3b/inverse` | 101/101 (20, 1, 495, 8,576) | — | — |
| `prime100` | `C3b/scan` | 101/101 (20, 1, 3,135, 7,584) | — | — |
| `prime120` | `C3a/prime100/0/RR` | 101/101 (20, 1, 10, 2,144) | 7/20 (20, 1, 10, 2,144) | — |
| `prime120` | `C3a/prime100/1/RQ` | 101/101 (20, 1, 11, 1,744) | 7/20 (20, 1, 11, 1,744) | — |
| `prime120` | `C3a/prime100/2/RE` | 101/101 (20, 1, 12, 1,616) | 7/20 (20, 1, 12, 1,616) | — |
| `prime120` | `C3a/prime100/3/QR` | 101/101 (20, 1, 11, 1,984) | 7/20 (20, 1, 11, 1,984) | — |
| `prime120` | `C3a/prime100/4/QQ` | 101/101 (20, 1, 12, 1,728) | 7/20 (20, 1, 12, 1,728) | — |
| `prime120` | `C3a/prime100/5/QE` | 101/101 (20, 1, 13, 1,680) | 7/20 (20, 1, 13, 1,680) | — |
| `prime120` | `C3b/inverse` | 101/101 (20, 1, 495, 8,576) | 20/20 (20, 1, 597, 8,576) | — |
| `prime120` | `C3b/scan` | 101/101 (20, 1, 3,135, 7,584) | 20/20 (20, 1, 3,839, 7,584) | — |
| `primes_up_to` | `C3e/Filter` | 2/2 (20, 27, 406, 3,744) | 1/1 (20, 72, 1,229, 3,744) | 98/98 (20, 72, 1,210, 3,744) |
| `primes_up_to` | `C3e/Sieve` | 2/2 (20, 59, 1,372, 3,136) | 1/1 (20, 174, 4,378, 3,136) | 98/98 (20, 173, 4,319, 3,136) |
| `primes_up_to` | `C3e/linked-Filter` | 2/2 (20, 27, 409, 19,872) | 1/1 (20, 72, 1,232, 19,872) | 98/98 (20, 72, 1,213, 19,872) |
| `primes_up_to` | `C3e/linked-Sieve` | 2/2 (20, 59, 1,375, 19,264) | 1/1 (20, 174, 4,381, 19,264) | 98/98 (20, 173, 4,322, 19,264) |
| `divisors` | `C3e/divisors` | 3/3 (20, 14, 1,371, 5,728) | 2/2 (20, 25, 6,948, 5,728) | 95/95 (20, 31, 6,611, 5,728) |
| `divisors` | `C3e/linked-Filter` | 3/3 (20, 14, 1,375, 19,872) | 2/2 (20, 25, 6,952, 19,872) | 95/95 (20, 31, 6,615, 19,872) |
| `divisors` | `C3e/linked-Sieve` | 3/3 (20, 14, 1,375, 19,264) | 2/2 (20, 25, 6,952, 19,264) | 95/95 (20, 31, 6,615, 19,264) |
| `gcf` | `C3e/arithmetic` | 3/3 (20, 24, 596, 14,144) | 2/2 (20, 34, 796, 14,144) | — |
| `gcf` | `C3e/linked-Filter` | 3/3 (20, 24, 600, 19,872) | 2/2 (20, 34, 800, 19,872) | — |
| `gcf` | `C3e/linked-Sieve` | 3/3 (20, 24, 600, 19,264) | 2/2 (20, 34, 800, 19,264) | — |
| `lcm` | `C3e/arithmetic` | 3/3 (20, 23, 904, 14,144) | 2/2 (20, 42, 2,645, 14,144) | — |
| `lcm` | `C3e/linked-Filter` | 3/3 (20, 23, 908, 19,872) | 2/2 (20, 42, 2,649, 19,872) | — |
| `lcm` | `C3e/linked-Sieve` | 3/3 (20, 23, 908, 19,264) | 2/2 (20, 42, 2,649, 19,264) | — |
| `exact_divide` | `C3d/prefix` | 3/3 (20, 7, 326, 12,480) | 2/2 (20, 14, 550, 12,480) | — |
| `exact_divide` | `C3d/single` | 3/3 (20, 7, 668, 12,352) | 2/2 (20, 12, 1,053, 12,352) | — |
| `exact_divide` | `C3e/arithmetic` | 3/3 (20, 7, 310, 14,144) | 2/2 (20, 14, 516, 14,144) | — |
| `exact_divide` | `C3e/linked-Filter` | 3/3 (20, 7, 314, 19,872) | 2/2 (20, 14, 520, 19,872) | — |
| `exact_divide` | `C3e/linked-Sieve` | 3/3 (20, 7, 314, 19,264) | 2/2 (20, 14, 520, 19,264) | — |
| `divide_remainder` | `C3d/prefix` | 3/3 (20, 8, 328, 12,480) | 2/2 (20, 12, 395, 12,480) | 1/1 (20, 8, 376, 12,480) |
| `divide_remainder` | `C3d/single` | 3/3 (20, 7, 291, 12,352) | 2/2 (20, 11, 877, 12,352) | 1/1 (20, 8, 1,637, 12,352) |
| `divide_remainder` | `C3e/arithmetic` | 3/3 (20, 8, 312, 14,144) | 2/2 (20, 12, 375, 14,144) | 1/1 (20, 8, 355, 14,144) |
| `divide_remainder` | `C3e/linked-Filter` | 3/3 (20, 8, 316, 19,872) | 2/2 (20, 12, 379, 19,872) | 1/1 (20, 8, 359, 19,872) |
| `divide_remainder` | `C3e/linked-Sieve` | 3/3 (20, 8, 316, 19,264) | 2/2 (20, 12, 379, 19,264) | 1/1 (20, 8, 359, 19,264) |
| `fraction_add` | `C3c/arithmetic` | 2/2 (20, 6, 90, 15,072) | 1/1 (20, 7, 91, 15,072) | — |
| `fraction_times_whole` | `C3c/arithmetic` | 2/2 (20, 4, 120, 15,072) | 2/2 (20, 5, 163, 15,072) | — |
| `mixed_to_improper` | `C3c/arithmetic` | 1/1 (20, 8, 237, 15,072) | 1/1 (20, 11, 367, 15,072) | — |
| `improper_to_mixed` | `C3d/prefix` | 1/1 (20, 6, 126, 12,480) | 2/2 (20, 9, 296, 12,480) | — |
| `improper_to_mixed` | `C3d/single` | 1/1 (20, 6, 125, 12,352) | 2/2 (20, 8, 259, 12,352) | — |
| `reduce_fraction` | `C3e/arithmetic` | 2/2 (20, 42, 1,333, 14,144) | 2/2 (20, 49, 1,409, 14,144) | — |
| `reduce_fraction` | `C3e/linked-Filter` | 2/2 (20, 42, 1,337, 19,872) | 2/2 (20, 49, 1,413, 19,872) | — |
| `reduce_fraction` | `C3e/linked-Sieve` | 2/2 (20, 42, 1,337, 19,264) | 2/2 (20, 49, 1,413, 19,264) | — |
| `fraction_to_decimal` | `C3c/ToDecimal` | 2/2 (20, 3, 29, 1,824) | 2/2 (20, 4, 34, 1,824) | — |
| `decimal_to_fraction` | `C3c/ToFraction` | 2/2 (20, 4, 31, 1,856) | 2/2 (20, 6, 41, 1,856) | — |
| `m_to_cm` | `C3c/Metres` | 2/2 (20, 4, 37, 1,632) | 2/2 (20, 8, 71, 1,632) | — |
| `hr_to_min` | `C3c/Hours` | 2/2 (20, 4, 50, 3,808) | 2/2 (20, 6, 71, 3,808) | — |
| `angle_add` | `C3a/001` | 2/2 (20, 7, 95, 8,704) | 2/2 (20, 10, 128, 8,704) | — |
| `angle_add` | `C3c/arithmetic` | 2/2 (20, 7, 103, 15,072) | 2/2 (20, 10, 136, 15,072) | — |
| `angle_add` | `C3d/prefix` | 2/2 (20, 6, 78, 12,480) | 2/2 (20, 9, 110, 12,480) | — |
| `angle_add` | `C3d/single` | 2/2 (20, 6, 78, 12,352) | 2/2 (20, 9, 110, 12,352) | — |
| `angle_add` | `C3e/arithmetic` | 2/2 (20, 6, 88, 14,144) | 2/2 (20, 9, 119, 14,144) | — |
| `angle_add` | `C3e/linked-Filter` | 2/2 (20, 6, 92, 19,872) | 2/2 (20, 9, 123, 19,872) | — |
| `angle_add` | `C3e/linked-Sieve` | 2/2 (20, 6, 92, 19,264) | 2/2 (20, 9, 123, 19,264) | — |
| `angle_add` | `C4/decimal` | 2/2 (20, 7, 94, 8,576) | 2/2 (20, 10, 127, 8,576) | — |

</details>

## Unified C5 curriculum catalogue

The probe places candidates for all seven units in one C5 optimization per regime. The 27 candidate heads and 31 benchmark families share one implementation and resource ledger. A solve uses 30 terminal workloads, with a single declared Prime bound. Angle addition deploys Add, missing addend deploys the inverse arithmetic head Sub, and multiplicative comparison deploys ExactDiv. These groupings, the preparation library and the stage routing are modeling choices. Execution traces and production fit contracts supply the schedule support sets. C5 decides which candidate heads and implementations to retain and computes the strict order and its covers. Each accepted row pays the sum of its replay ticks. This includes the common supplemental division case and the full divisor and batch-prime domains. The objective adds selected head count, strict-pair count, and selected rehearsal and deployment prices with unit weights.

Within an executable module, helper calls reuse the same physical code. In the modular storage ledger, identical table shapes and contents share descriptor/index atoms and identical payload pairs share 16-bit atoms. Controller bodies are distinct. The C3d Single and Prefix variants also share their 34-instruction helper tail after normalizing internal branch addresses and checking the referenced tables. The charge for each standalone module reconciles with canonical C2 bytes. Cross-module sharing models a relocatable store. Loading the separately verified canonical images can replicate those bytes, and native C2 bank switching lies outside this storage model. The two C3e linked assemblies are also replayed. The catalogue uses their standalone components, which execute the same family routes with less dispatcher work.

The alternatives include the actual C3b Prepared, Interned and Iterated product controllers, the C3c shared-Add fold and printed shift controllers, both C3d division controllers and the C3e prefix core, all six C3a direct prime layouts, both C3b orbit implementations, and the C3e Filter and Paper-Marking Sieve. Neither printed shift becomes a vertex under these prices. Generic multiplication covers those terminals. At `P=72`, Filter fits and Sieve's 174-cell route is excluded. The N=120 storage cap of 63,000 selects Sieve and the C3c multiplication routine that shares its Add action with the linked arithmetic. At N=120 with the default budget, Filter and Interned win. C3a RR wins at N=100 and C3b Inverse wins at N=120, exposing the inverse-action prerequisite.

Both C5 order modes run on each regime. The independent checks recompute reachability, the cover relation, strict help, terminal minimization, the tick objective and atom charge. Faithful checks also recompute which skills can be reached when each predecessor is withheld. On the actual Add, Sub and DivRem slice with the two linked C3d variants, the production exhaustive order oracle agrees with CP-SAT in both modes at 10,000 and 1,000 ticks. It returns C3d Prefix, `J=6421`, and exactly `Add -> DivRem` and `Sub -> DivRem`. The 1,000-tick filter rules out Single. With the full catalogue and the cap applied only to DivRem, C3e's prefix core still wins. With a global 1,000-tick cap, Div, Batch, LCM and Reduce have no deployment row. The global 32,768-bit library control is infeasible in both modes. These are C5 checks on C1–C5 evidence. The full R0/R3 admissibility gate in the S1 brief remains open.

### Exact solver results

Times are CP-SAT model compilation and solve seconds from one run. `r/d` counts rehearsal and deployment rows. Depth counts vertices on the longest path. Each optimum equals the reported CP-SAT lower bound.

| Regime | N | L/P/T caps | r/d | Mode | Status | Graph | Peak P / T | Total L | J | Compile / solve (s) |
| --- | ---: | --- | ---: | --- | --- | --- | ---: | ---: | ---: | ---: |
| default N100 | 100 | 100,000 / 192 / 10,000 | 53/73 | Compulsory | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.018182 / 0.005491 |
| default N100 | 100 | 100,000 / 192 / 10,000 | 53/73 | Faithful | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.081558 / 0.013560 |
| paper 72 | 100 | 100,000 / 72 / 10,000 | 52/72 | Compulsory | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.028103 / 0.004793 |
| paper 72 | 100 | 100,000 / 72 / 10,000 | 52/72 | Faithful | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.079236 / 0.011416 |
| storage N120 | 120 | 63,000 / 192 / 10,000 | 47/67 | Compulsory | OPTIMAL | B | 174 / 6,948 | 62,672 | 1,195,650 | 0.016140 / 0.009426 |
| storage N120 | 120 | 63,000 / 192 / 10,000 | 47/67 | Faithful | OPTIMAL | B | 174 / 6,948 | 62,672 | 1,195,650 | 0.075749 / 0.015016 |
| clock 1000 | 100 | 100,000 / 192 / 1,000 | 44/63 | Compulsory | INFEASIBLE | — | — | — | — | 0.014716 / 0.001211 |
| clock 1000 | 100 | 100,000 / 192 / 1,000 | 44/63 | Faithful | INFEASIBLE | — | — | — | — | 0.066543 / 0.002989 |
| native L | 100 | 32,768 / 192 / 10,000 | 53/73 | Compulsory | INFEASIBLE | — | — | — | — | 0.020467 / 0.002960 |
| native L | 100 | 32,768 / 192 / 10,000 | 53/73 | Faithful | INFEASIBLE | — | — | — | — | 0.081284 / 0.006045 |
| division clock 1000 | 100 | 100,000 / 192 / 10,000 (DivRem 1,000) | 52/72 | Compulsory | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.016693 / 0.004817 |
| division clock 1000 | 100 | 100,000 / 192 / 10,000 (DivRem 1,000) | 52/72 | Faithful | OPTIMAL | A | 72 / 6,948 | 72,272 | 825,451 | 0.079078 / 0.013340 |
| default N120 | 120 | 100,000 / 192 / 10,000 | 47/67 | Compulsory | OPTIMAL | C | 72 / 6,948 | 73,552 | 875,352 | 0.016627 / 0.005186 |
| default N120 | 120 | 100,000 / 192 / 10,000 | 47/67 | Faithful | OPTIMAL | C | 72 / 6,948 | 73,552 | 875,352 | 0.077414 / 0.010553 |

### Complete returned mastery DAGs

The two modes return identical vertices and covers within each regime. Graph labels identify identical results in the table.

#### Graph A

|V| = 25, |E| = 21, depth 4, 10 weak components, 33 strict pairs.

```text
V = {Add, Batch, Contract, Div, DivRem, ExactDiv, Expand, GCF, Hours, Improper, ImproperToMixed, LCM, Metres, MixedExpr, Mul, Order, Prime, Reduce, Regroup, Round, Sub, Sum, Times, ToDecimal, ToFraction}
E = {
  Add -> Contract
  Add -> DivRem
  Add -> Improper
  Add -> MixedExpr
  Add -> Regroup
  Add -> Sum
  DivRem -> ExactDiv
  DivRem -> GCF
  DivRem -> ImproperToMixed
  ExactDiv -> LCM
  ExactDiv -> Reduce
  GCF -> LCM
  GCF -> Reduce
  Mul -> Contract
  Mul -> Improper
  Mul -> LCM
  Mul -> MixedExpr
  Mul -> Times
  Sub -> Div
  Sub -> DivRem
  Sub -> Regroup
}
Weak components = {
  {Add, Contract, Div, DivRem, ExactDiv, GCF, Improper, ImproperToMixed, LCM, MixedExpr, Mul, Reduce, Regroup, Sub, Sum, Times}
  {Batch}
  {Expand}
  {Hours}
  {Metres}
  {Order}
  {Prime}
  {Round}
  {ToDecimal}
  {ToFraction}
}
```

#### Graph B

|V| = 25, |E| = 20, depth 4, 9 weak components, 36 strict pairs.

```text
V = {Add, Batch, Contract, Div, DivRem, ExactDiv, Expand, GCF, Hours, Improper, ImproperToMixed, LCM, Metres, MixedExpr, Mul, Order, Prime, Reduce, Regroup, Round, Sub, Sum, Times, ToDecimal, ToFraction}
E = {
  Add -> DivRem
  Add -> Mul
  Add -> Regroup
  Add -> Sum
  DivRem -> ExactDiv
  DivRem -> GCF
  DivRem -> ImproperToMixed
  ExactDiv -> LCM
  ExactDiv -> Reduce
  GCF -> LCM
  GCF -> Reduce
  Mul -> Contract
  Mul -> Improper
  Mul -> LCM
  Mul -> MixedExpr
  Mul -> Times
  Sub -> Div
  Sub -> DivRem
  Sub -> Prime
  Sub -> Regroup
}
Weak components = {
  {Add, Contract, Div, DivRem, ExactDiv, GCF, Improper, ImproperToMixed, LCM, MixedExpr, Mul, Prime, Reduce, Regroup, Sub, Sum, Times}
  {Batch}
  {Expand}
  {Hours}
  {Metres}
  {Order}
  {Round}
  {ToDecimal}
  {ToFraction}
}
```

#### Graph C

|V| = 25, |E| = 22, depth 4, 9 weak components, 34 strict pairs.

```text
V = {Add, Batch, Contract, Div, DivRem, ExactDiv, Expand, GCF, Hours, Improper, ImproperToMixed, LCM, Metres, MixedExpr, Mul, Order, Prime, Reduce, Regroup, Round, Sub, Sum, Times, ToDecimal, ToFraction}
E = {
  Add -> Contract
  Add -> DivRem
  Add -> Improper
  Add -> MixedExpr
  Add -> Regroup
  Add -> Sum
  DivRem -> ExactDiv
  DivRem -> GCF
  DivRem -> ImproperToMixed
  ExactDiv -> LCM
  ExactDiv -> Reduce
  GCF -> LCM
  GCF -> Reduce
  Mul -> Contract
  Mul -> Improper
  Mul -> LCM
  Mul -> MixedExpr
  Mul -> Times
  Sub -> Div
  Sub -> DivRem
  Sub -> Prime
  Sub -> Regroup
}
Weak components = {
  {Add, Contract, Div, DivRem, ExactDiv, GCF, Improper, ImproperToMixed, LCM, MixedExpr, Mul, Prime, Reduce, Regroup, Sub, Sum, Times}
  {Batch}
  {Expand}
  {Hours}
  {Metres}
  {Order}
  {Round}
  {ToDecimal}
  {ToFraction}
}
```

### Can these modules link into one image?

The production packer rejects the concatenated controller bodies in every feasible regime with `code and descriptors exceed ten-bit addresses`. The tally below relocates branch addresses, merges identical tables and interns payloads. It excludes an entry dispatcher. The archive column also credits the common C3d helper tail where both variants are installed. Even with that credit and no dispatcher, the resulting bodies and descriptors exceed the 1,024-slot ceiling and the bit total exceeds 32,768. The “separate C2 bytes” column sums the canonical modules before cross-image sharing. This tests the selected production bodies within the measured catalogue. A newly optimized program could have a different footprint.

| Regime | Modules | Instructions | Descriptors | Index halfwords | Payload halfwords | Code + descriptor slots | Merged bits before dispatch | Archive bits | Separate image bits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| default N100 | 18 | 1,613 | 25 | 1,244 | 65 | 1,638 | 73,360 | 72,272 | 112,304 |
| paper 72 | 18 | 1,613 | 25 | 1,244 | 65 | 1,638 | 73,360 | 72,272 | 112,304 |
| storage N120 | 15 | 1,399 | 21 | 1,014 | 63 | 1,420 | 62,672 | 62,672 | 95,616 |
| division clock 1000 | 18 | 1,613 | 25 | 1,244 | 65 | 1,638 | 73,360 | 72,272 | 112,304 |
| default N120 | 18 | 1,653 | 25 | 1,244 | 65 | 1,678 | 74,640 | 73,552 | 118,736 |

## E3 structural realism

The denominators below partition the 102 symbolic readings of E3's 140 published titles. The other readings are 11 contextual, verbal or underspecified cases and 27 visual cases. Pattern production counts when the rule is supplied. Estimation counts when the policy is declared. Controlled number names count as a symbolic representation. The published order can be compared qualitatively. E3 gives no prerequisite edges, task distributions or exercise traces from which to infer edge agreement or compare depths. [E3 inventory](../../E3-grade4-math-academy-syllabus.md)

| Unit | Bare families verified / encoded | E3 symbolic / all | Measured overlap and progression | Remaining symbolic gaps and limits |
| --- | ---: | ---: | --- | --- |
| 1. Operations & Algebraic Thinking | 2/2 | 4/9 | Mixed expression evaluation calls Add and Mul. Exact multiplicative comparison consumes a division implementation and deploys ExactDiv. The arithmetic dependencies cross the E3 unit boundary. | Mixed expressions involving division (`1.1.2`) and production of a pattern from a supplied rule (`1.2.4`). The comparison family returns an integer factor. Reading a multiplication equality as a comparison with named roles (`1.2.1`) is broader. |
| 2. The Number System | 5/5 | 15/15 | Expand and Contract translate two-digit notation. The observed Regroup calls Add and Sub. Order handles mixed widths and equality. Round handles the nearest ten including carry across 9s. | Explicit digit/place-value queries through seven digits, controlled number-name translation both ways (`2.3.1–4`), expansion/contraction beyond two places, alternate and chained regrouping (`2.3.5–9`), positional comparison explanations (`2.4.1–3`), and rounding at variable places with stated tie policy (`2.4.4–6`). |
| 3. Addition & Subtraction | 3/3 | 13/13 | Shared forward and inverse decimal transitions reuse carry/borrow across observed widths. One Add head also serves angle addition. Missing addend is a deployment of inverse arithmetic. Add and Sub feed both DivRem and Regroup. | Three-addend workloads, sum/difference estimation (`3.5.6–7`, `3.6.6`), and separately sampled width/difficulty profiles for the full two-addend and borrowing progression (`3.5.1–5`, `3.6.1–5`). |
| 4. Multiplication | 9/9 | 17/20 | Generic multiplication and printed ×10/×100 alternatives replay. Div, Prime, Batch, GCF and LCM connect the number-relationship tasks to arithmetic. The N=120 inverse route adds Sub → Prime. The list skill Div uses Sub. LCM requires Mul, GCF and ExactDiv. | Factor–product and factor–multiple relation prompts and separate multiple enumeration (`4.7.1`, `4.7.4`, `4.7.6`), extension of factor/prime domains, ×1,000 as a separate shortcut, rewriting and multiplying trailing-zero numerals as distinct strategies (`4.8.1–4`), repeated-addition/subtraction witnesses (`4.8.5–6`), product estimation (`4.8.7`), and explicit place-value work products for the 2×1, multi×1 and 2×2 progressions (`4.9.3–4`, `4.9.6`). |
| 5. Division | 2/2 | 11/16 | ExactDiv and DivRem cover quotient and remainder answers. DivRem uses Add and Sub and supplies ExactDiv and ImproperToMixed. Prefix traversal and single-step repeated subtraction are measured alternatives. | Remainder-only and division-role interpretation (`5.10.3–4`), division by powers of ten as a shortcut, multiplication-based and positional strategy witnesses, quotient estimation (`5.10.7–10`), and written partial-quotient work and its width/remainder progression (`5.11.4–6`). Final answers cover parts of `5.10.1` and `5.10.5`. |
| 6. Fractions & Decimals | 7/7 | 29/45 | Sum uses Add, Times uses Mul, Improper uses both, and ImproperToMixed uses DivRem. Reduce consumes GCF and ExactDiv. Format routes handle tenths and hundredths conversions for values below one. | Unit/general fraction names and quotient readings (`6.12.3–5`), improper recognition and division-result readings as distinct tasks (`6.13.1`, `6.13.4`), arbitrary equivalent forms and smallest common denominators (`6.14.2–3`), fraction comparison including unit and half benchmarks and common denominators (`6.15.1–3`, `6.15.5`), same-denominator subtraction and decomposition (`6.16.3`, `6.16.7`), mixed-number sums and differences including the improper-fraction method (`6.17.1–3`), simplified fraction products (`6.18.5`), broader power-of-ten denominator work, decimal order, mixed-number conversions both ways, and decimal sums (`6.19.1`, `6.19.3`, `6.19.5`, `6.19.7–8`). Unlike-denominator arithmetic is also unencoded. E3's named addition/subtraction exercises here use common denominators. |
| 7. Measurement & Data | 3/3 | 13/22 | Unary metre-to-centimetre and hour-to-minute scans work. Angle addition is an Add deployment. | Unit vocabularies and declared scales, remaining metric and customary length conversions, mass/volume conversions, other duration conversions (`7.20.1–9`), angle classification including zero/straight/full and acute/obtuse/reflex, and symbolic angle-relation problems (`7.22.5–6`, `7.22.9`). There is no Grade 4 symbolic geometry family for line/ray/segment distinctions, circle-angle relations, figure properties or parallel/perpendicular relations. |

The longest returned chains have four vertices. In every feasible graph Add/Sub → DivRem → GCF/ExactDiv → LCM/Reduce comes from executable calls. DivRem → ImproperToMixed and Add/Sub → Regroup are covers. With the shared-Add multiplication route, Add → Mul → MixedExpr/Times/Improper/LCM is visible in the covers. With Interned Mul, the Mul head can be rehearsed independently and the expression and record controllers retain their own Add requirements where they call it. Sub → Div persists. Sub → Prime appears at N=120, where the inverse action used by the chosen orbit controller is the evidence for that edge. E3's order alone gives no evidence that a student must follow those same edges.

Some compression is justified by reuse. Two-, three-, five- and seven-digit addition can run the same column transition law until paper or time becomes limiting. A two-digit versus a seven-digit topic boundary can still be useful pedagogically. Analogous reuse appears in borrowed subtraction, fixed operands for product, and additive angle measures. DivRem's Single and Prefix alternatives and Prime's RR and Inverse alternatives show that changing a resource threshold or input slice can change the selected strategy and strict order. In these solves the strategies remain alternatives under a head. Automatic progressive width tiers, a complete inventory of augmenting heuristics, and direct derivation of the curriculum partition from C1 remain unverified. The 25-to-102 ratio therefore mixes defensible reuse with missing tasks.

The major gaps in the table are missing benchmark tasks or missing representations for method-specific work. They cannot be credited as compression. Explicit story and comparison-statement modeling, remainder interpretation in context, open-ended pattern identification without a rule hypothesis, and the five fraction story topics are outside the comparison. Area models, number lines, line plots, angle and circle diagrams, protractors, figure sorting, visually mediated line relations, and rectangle models are deferred to F1. Unit names, conversion meanings, rounding conventions and controlled-language grammar are explicit modeling choices. Numeric conversions with declared units and symbolic angle reasoning still belong in the S1 scope.

Every feasible run returned 25 vertices against the brief’s roughly 100-topic structural target. That number is a diagnostic rather than an exact count requirement. The unresolved scope, strategy and calibration gaps prevent a full pass even though the tested catalogue compiles and solves in well under a second per mode.

## Reproduction

From the repository root, run

```bash
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/probe_s1_c123.py
```

The timed solver table is from a **6.94-second** run with OR-Tools 9.8.3296. The final probe, including the additional boundary witnesses, took **7.76 seconds elapsed** and reproduced the substantive solver results. JSON Lines include image hashes and sizes, stage fit diagnostics, split results and exact costs, all selected rehearsals and deployments, graph topology, C2 packing rejections, and independent solver checks.
