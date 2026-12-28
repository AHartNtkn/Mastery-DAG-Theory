> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Verification Audit — C1 + C2 + C3a production implementation · Baseline 9b29e73**

The frozen width-2 Add winner answered all **2,001,000** width-3 prompts correctly, using the same 8,704-bit image in all three modes. Every width-3 run passed an independent check of its emitted transitions, paper allocation, and tick count. Prime reproduced all six layouts, the storage-budget shifts, and the prefix collision at 101.

## Reproduction

Run these commands from the repository root with Python 3.11 or later.

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=42 python scripts/verify_c123.py > /tmp/c123-42.json
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=17 python scripts/verify_c123.py > /tmp/c123-17.json
cmp /tmp/c123-42.json /tmp/c123-17.json
```

The two reports were byte-identical. The complete runs took 115.967 s at seed 42 and 116.044 s at seed 17 on Python 3.11.0rc1. The verifier writes the deterministic results to stdout and wall-clock timings to stderr. It exercises the actual interpreter on every counted execution. It also tests call and return with separate continuation registers, read-before-write probes, misses and holes, odd index padding, pair interning, immutable prompts, invalid image operands, and exact tick and allocation limits. Small finite relations exercise support-sensitive quotienting, the printed-order chain compiler, depths zero and one, and all nine axis combinations.

The implementation keeps semantic acquisition and grading offline. C1 renders a fixed tag and disjoint successor words, with one occurrence per character. The root slots reflect printed order. The mode promises control enumeration, and submitted words must meet the declared spelling and semantic relation. C3a fits only the resulting finite rows. C2 receives the loaded image, raw incidence structure, and caps. Its charged replay exposes the image, calibration, raw prompt, mode and bound, optional transfer contracts, instruction states, probes, paper edits, unresolved exits, and resource use.

The global caps were 20 attended words, 192 allocated cells, 20,000 ticks, and 32,768 bits. Every fitted skill was charged the full image and enclosing run against 20 words, 192 cells, 10,000 ticks, and 16,384 bits. Each storage sweep cap intersected both bit ceilings.

## Add discovery and transfer

Offline shortlex acquisition made 1,000,000 forward tests and 171,700 tests in each inverse mode. The 20,100 solved prompts gave 10,000 distinct ternary rows. Of 20 codecs, only reverse order with blank 0 round-tripped all fields. The four cuts had prefix counts `(1, 100, 10000, 10000)` and class counts `(1, 2, 2, 1)`. The three edge counts were `(100, 200, 2)`. One state failed the cut bound. Three of the four two-state labellings conflicted.

All eight masks passed exhaustive training replay and local certificate checks. Ranking by total ticks and then bits, with generation order for ties, selected `001`. This shares the two inverse tables with physical cues in known-addend, total order.

| Mask | `(C, D, K, Vc)` | Bits | Training ticks | Peak ticks |
| --- | --- | ---: | ---: | ---: |
| 000 | (61, 6, 600, 20) | 12,064 | 1,892,792 | 109 |
| **001** | **(58, 4, 400, 20)** | **8,704** | **1,877,652** | **106** |
| 010 | (58, 4, 400, 20) | 8,704 | 1,877,652 | 107 |
| 011 | (64, 6, 600, 20) | 12,160 | 1,902,792 | 109 |
| 100 | (64, 6, 600, 20) | 12,160 | 1,902,792 | 109 |
| 101 | (58, 4, 400, 20) | 8,704 | 1,877,652 | 107 |
| 110 | (58, 4, 400, 20) | 8,704 | 1,877,652 | 106 |
| 111 | (61, 6, 600, 20) | 12,064 | 1,892,792 | 109 |

The canonical binary image is 1,088 bytes. Its SHA-256 is `45627b9f60285cc7b42363b43f7375c1b5c4005a291d0a5d33d9921f17523de2`. It contains big-endian instructions and descriptors, even-padded index arrays, and an interned pair pool. The last code slot is marked within the five opcode/mode bits. The first descriptor's index base gives the end of the descriptor region. The loader derives section sizes from the binary, validates storage and references, and round-trips the exact bytes. The transfer tests used the loaded production image.

| Given width cap | Mode | Correct / tested | Peak paper | Peak ticks | Total ticks | State 0 / state 1 probes |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 2 | `x+y=?` | 10,000 / 10,000 | 7 | 95 | 898,282 | 20,450 / 9,450 |
| 2 | `x+?=z` | 5,050 / 5,050 | 7 | 106 | 489,685 | 13,070 / 2,025 |
| 2 | `z-y=?` | 5,050 / 5,050 | 7 | 106 | 489,685 | 13,070 / 2,025 |
| 3 | `x+y=?` | 1,000,000 / 1,000,000 | 10 | 128 | 122,096,332 | 2,545,400 / 1,444,500 |
| 3 | `x+?=z` | 500,500 / 500,500 | 10 | 145 | 64,999,435 | 1,551,395 / 445,500 |
| 3 | `z-y=?` | 500,500 / 500,500 | 10 | 145 | 64,999,435 | 1,551,395 / 445,500 |

Total width-3 cost was 252,095,202 ticks. All 400 physical positions were exercised with zero misses. Each inverse mode exercised 45 of its 100 state-1 positions at width two and all 100 at width three. Attention was 20 words throughout.

For each run, the verifier checked the ordered probes against the offline column equations on actual physical cues and incoming states. With given lengths `m,n` and `k=max(m,n)`, it checked `P=m+n+k+1` and `T=e+5+10(m+n)+12(k+1)+j+J`. Here `e` is 5 for forward and 6 for inverse, `j` counts every inverse iteration or forward iteration entering in state 1, and `J` is six per stripped head plus two for a nonblank head or four for a lone blank. The check includes the terminal all-blank event. The independent table certificate checked the forward equation `a+b+q=u+10r` and inverse equation `b-a-q=u-10r` for every stored cell after routing. The equations preserve the true low part of the answer at each transfer. The final state check and canonical trimming discharge the obligation under the C1 promise.

Refitting the symbol-renamed workload `d ↦ 9−d` recovered reverse order with blank 9. All 600 directional cells were the exact conjugates of their original cells, with identical state names. The renamed winner passed the complete renamed width-2 replay.

## Prime decisions and bit budgets

Depths zero and one failed at 100. The sufficient depth-two observation yielded 100 keys because 10 and 100 agree. The two-character block had six row classes and five column classes. The only constant class was the column class `{0,2,4,5,6,8}` with answer no. Each image submitted 25 yes and 76 no across 101 prompts, with 20 attended words, one peak paper cell, and zero misses.

| Layout | `(C, D, K, Vc)` | Bits | Peak ticks | Total ticks |
| --- | --- | ---: | ---: | ---: |
| RR | (14, 2, 100, 2) | 2,144 | 10 | 1,000 |
| RQ | (15, 3, 66, 7) | 1,744 | 11 | 1,091 |
| RE | (16, 3, 56, 7) | 1,616 | 12 | 1,127 |
| QR | (15, 3, 80, 8) | 1,984 | 11 | 1,091 |
| QQ | (16, 4, 60, 8) | 1,728 | 12 | 1,182 |
| QE | (17, 4, 54, 9) | 1,680 | 13 | 1,163 |

The budget sweep selected RR at 32,768, RQ at 1,800, RE at 1,650, and no image at 1,600. The exact thresholds are 2,144 for RR, 1,744 for RQ, and 1,616 for RE. RR made 91 binary probes. RE discharged 55 of those cases from the learned constant class and made 36 probes at 36 distinct residual positions. Sweeping every bound from 0 through 101 found the first prefix sufficiency failure at 101. The keys for 10 and 101 both truncate to `(1,0)` and require opposite answers. The generator returned no image at 101.

## Firewall

Both runs of each pair received the same raw graph and image. The altered offline policy flipped eligibility and acceptance and used a different expected spelling. Both policies evaluated after their respective executions. Complete traces compared PC and next PC, all 16 registers, allocation count, probe observations, and edits at each tick. Each comparison also covered final paper, submitted root, output, exit reason, and costs.

| Workload | Eligible pairs per seed | Malformed or out-of-slice pairs per seed | Total per seed |
| --- | ---: | ---: | ---: |
| Width-2 Add | 20,100 | 21 | 20,121 |
| Width-3 Add | 2,010 | 21 | 2,031 |
| Prime, all six layouts | 606 | 42 | 648 |
| Total | 22,716 | 84 | 22,800 |

The width-3 firewall sampled every 997th enumerated prompt starting at ordinal zero independently in each mode. It exercised 1,004 forward and 503 prompts in each inverse mode. The malformed fixtures include missing fields, unknown tags, noncanonical spelling, out-of-bound givens, and structurally valid raw graphs with a shared or cyclic field. Every pair matched. Width-3 semantic and resource replay covered the full slice.

| Hash seed | Width-2 Add | Width-3 Add sample | Prime | Firewall total |
| --- | ---: | ---: | ---: | ---: |
| 42 | 5.059 s | 1.171 s | 0.049 s | 6.280 s |
| 17 | 5.100 s | 1.173 s | 0.050 s | 6.323 s |

## Comparison with the C3a draft

The production replay reproduced the draft's numerical results for Add discovery, frozen transfer and per-run costs, and Prime layout sizing, timing, budget regimes, and horizon. The draft reports SHA-256 `88675e9119e97c0253a2c7b5795df49d00790594b64abc502bde39b21aefb55e` for its JSON serialization. The repository defines no draft JSON byte layout or serialized artifact for reproducing that digest. The production digest above identifies the packed binary image and is the same under both hash seeds. The width-3 firewall coverage differs from the draft's 2,001,021 pairs because this audit uses the specified deterministic sample.
