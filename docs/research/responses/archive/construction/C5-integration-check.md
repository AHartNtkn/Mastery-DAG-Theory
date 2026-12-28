**Verification Note — C3b + C5 production integration · Baseline b0c4ba3**

# C3b and C5 production verification

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

The arithmetic path starts with the frozen C3a `001` layout, discovers the
C3b controllers, and prices the C5 schedules by running canonical C2 binaries.
The schedule optimizer uses CP-SAT. C1 grades after each run, with the same raw
prompt and blank starting paper for each implementation.

## Reproduction

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  /usr/bin/python3 scripts/verify_c3b_c5.py
```

System Python 3.10.12 and OR-Tools 9.8.3296 ran CP-SAT with one worker, seed zero,
and linearization level 2. The complete command took **10.43 s** wall time.

## C3b discovery and replay

- Mul found 76 edges from 440 action vectors. Two of 84 folds fit after 18,092
  row comparisons. The first reads the second field in printed order with seed
  0, right insertion of 0, and the fitted repeated-add paths.
- The prepared, iterated and interned images each replay the full 10,000-input
  width-two rectangle. The script reuses that sweep for the C5 schedule prices.
  Another 108 cases per image exercise width-three transfer and boundary inputs.
  Refit under `d → 9-d`, the same cases preserve both the renamed output and charges.
- Prime rejected 104 cyclic maps out of 404 and built 30,300 orbit atoms. The
  negative cover uses equality at 0 and 1 and the four inverse orbits for 2, 3, 5 and 7.
  The prepared inverse and forward scan both discharge all 121 prompts through 120.
  Both return yes at 121, where C1 expects no.
- Ten firewall trials per image compare complete traces under flipped offline
  verdicts, including malformed and out-of-slice prompts.

| C3b image | Bits | Workload covered | Peak ticks | Total ticks |
| --- | ---: | --- | ---: | ---: |
| Mul prepared | 5,664 | width two | 987 | 4,736,161 |
| Mul iterated | 3,376 | width two | 2,447 | 8,473,906 |
| Mul interned | 4,496 | width two | 953 | 4,661,762 |
| Prime inverse | 8,576 | 0–120 | 597 | 25,950 |
| Prime scan | 7,584 | 0–120 | 3,839 | 142,967 |

## C5 certification

The strict-order oracle independently enumerates small orders and inventories.
It checks both order modes at 5, 6 and 7 skills, including the tied fork and
chain, the fork-only optimum, and infeasibility. Two budget settings exercise
rational overload, incompatible atoms and shared mandatory storage.

The arithmetic checks prove the same minimum in both order modes for each listed
regime. Selected controllers are linked and re-encoded as a joint C2 image.
The script checks its bit charge and samples dispatch through forward Add,
both inverses, Mul, and Prime.

| Prime bound | Bit cap | Tick cap | Deployment | Mul / Prime | Covers | Objective |
| ---: | ---: | ---: | --- | --- | --- | ---: |
| 100 | 12,432 | 10,000 | Full | Prepared / RE | S→M | 13,410,889 |
| 100 | 16,384 | 10,000 | Full | Interned / RR | ∅ | 13,261,836 |
| 120 | 13,000 | 990 | Full | Prepared / inverse | S→M, D→Q | 13,460,616 |
| 120 | 16,384 | 10,000 | Forward only | Prepared / scan | S→M, S→Q | 11,675,309 |
| 120 | 16,384 | 990 | Forward only | Interned / inverse | D→Q | 12,302,147 |

| Skills | Order | Proven objective | CP-SAT solve time |
| ---: | --- | ---: | ---: |
| 50 | Compulsory | 7,105 | 0.065 s |
| 50 | Faithful | 8,362 | 0.021 s |
| 100 | Compulsory | 14,148 | 0.023 s |
| 100 | Faithful | 16,770 | 0.075 s |

## Scope of this verification

The measured search counts, binary charges, replay costs, and optimal objectives
above agree with the corresponding draft figures. Mul acquisition computes the
canonical C1 answer once per prompt. The draft's 24,512,500 tests count candidate
spellings searched in shortlex order. The production width-three sweep covers
the sampled transfer cases. Arithmetic prices come from the C2 instruction loop,
and joint storage is checked against encoded images. The scale times describe
this run on the structured catalogues.
