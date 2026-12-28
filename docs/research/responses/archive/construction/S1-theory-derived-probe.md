> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft S1 Theory-Derived Reality Check · Baseline 188dc5f**

**S1 fails this reality check.** Cold Wake independently proved 38 of 61 prompts. Seven mathematically admissible prompts were rejected by the current entry point and 16 timed out. Sleep produced real fragments and nesting edges, but on 14 held-out runs the learned arm had five wall-budget losses and zero gains. The only certified R3 winner with any skill was a singleton. The probe supplies no evidence of a curriculum-scale arithmetic DAG.

## Experimental scope and admission

The benchmark uses the natural-number equational basis and open decimal spelling from R0 §4. Every raw prompt is closed and has no givens. There are no digit-operation facts, carry laws, product tables, curricula, or derived proofs in the presentations. Expression trees give the public parse of the written expression. Multiplication binds more tightly than addition in the examples. [R0 declarations and admission](R0-non-cheating-theory-input.md)

Two-place conversion deliberately targets one width band. The expanded constructor denotes `a*10+b`, with digit coefficients and positive `a`. Regrouping asks for new counts with the tens count decreased by one and the total value preserved. The three comparison laws assert the meanings of `less`, `equal`, and `greater` through equality or a positive difference. Removing one of these laws permits dropping that label's tuples in the intended model. Each independence model for the base semiring expands by interpreting comparison as full.

Fraction fields give numerators and positive denominators. The sum and product requests retain the denominator. Natural subtraction and exact division require a solution to the inverse equation. A proper fractional part or Euclidean remainder requires a strict bound, expressed as a successor gap. Mixed-to-improper requires that bound on input. Improper-to-mixed and remainder division require it of the result. Reduction requires cross-product equality and a Bézout equation with two auxiliary integer witnesses. An equivalent unreduced pair fails that last test. The signed-fraction basis and its independence argument are those of R0 §4.

Decimal conversion covers fractions below one with written denominator 10 or 100 and fixed-point spellings of one or two places. Both spellings denote counts of hundredths and have the same image. Translation between these spellings is a smaller task than general fraction-to-decimal arithmetic. Unit conversions use exact declared scales with centimetres and minutes as the value coordinates. Angle prompts add degree counts. [Benchmark declarations](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4e259e61e1f628b701e826f179c541b26d/scripts/reference_grade4/grade4_r0.py)

Every closed natural term reduces equationally to a sum of ones and has a canonical decimal spelling. Two-place expansions are bijective in their width band. A positive tens count has a predecessor and whole-number comparison has exactly one intended tag. The inverse requests admit precisely solvable pairs, while Euclidean division supplies a proper remainder and gcd reduction supplies the Bézout witnesses. These facts establish answer existence independently of the scanner reaching one.

## Cold Wake

All 61 prompts went through the production Wake entry with an empty library. 38 checked, 7 were refused at construction, 16 timed out, 0 exhausted the tick cap, and 0 stalled. All checked slices passed a second fresh-store R0 §2 replay. A dash in replay means no certificate was available. Raw counts are primitive actions and trigger counts are the partial rows scanned, including scans that produce no paid proposal.

| Family | Prompt | Split | Stop | Ticks | Raw | Partial triggers | Slice | Wall s | Replay | Answer or observed blocker |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| mixed expression | `2 + 3*4` | seed | timeout | 11,800 | 101 | 59 | — | 15.250 | — | Spelling chart · [profile](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/chart.py#L21) |
| mixed expression | `3*5 + 2` | seed | timeout | 11,800 | 101 | 59 | — | 15.251 | — | Spelling chart · [arguments](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/chart.py#L49) |
| mixed expression | `2*6 + 3*4` | held | timeout | 12,572 | 124 | 63 | — | 15.250 | — | Spelling chart · [offer](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/chart.py#L32) |
| standard to expanded | `34 to expanded` | seed | checked | 1,520 | 86 | 59 | 32 | 0.055 | pass | 3*10+4 |
| standard to expanded | `21 to expanded` | seed | checked | 1,520 | 86 | 58 | 32 | 0.081 | pass | 2*10+1 |
| standard to expanded | `90 to expanded` | held | checked | 1,501 | 85 | 59 | 32 | 0.078 | pass | 9*10+0 |
| expanded to standard | `3*10+4 to standard` | seed | checked | 1,521 | 86 | 59 | 32 | 0.081 | pass | 34 |
| expanded to standard | `2*10+1 to standard` | seed | checked | 1,521 | 86 | 58 | 32 | 0.083 | pass | 21 |
| expanded to standard | `9*10+0 to standard` | held | checked | 1,518 | 86 | 59 | 32 | 0.061 | pass | 90 |
| one-ten regrouping | `3 tens 4 ones, regroup one ten` | seed | timeout | 154,937 | 9,189 | 379,588 | — | 15.002 | — | Trigger joins or rekeying · [_trigger_key](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L341) |
| one-ten regrouping | `2 tens 1 one, regroup one ten` | seed | checked | 84,495 | 4,919 | 221,980 | 150 | 9.941 | pass | 1 ten + 11 ones |
| one-ten regrouping | `5 tens 9 ones, regroup one ten` | held | timeout | 85,190 | 4,926 | 373,504 | — | 15.004 | — | Spelling chart · [offer](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/chart.py#L32) |
| whole-number comparison | `19 ? 20` | seed | checked | 98,504 | 5,838 | 182,216 | 298 | 7.870 | pass | less |
| whole-number comparison | `34 ? 43` | seed | timeout | 106,567 | 6,334 | 353,048 | — | 15.003 | — | Rule firing or e-graph rebuild · [fire](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L433) |
| whole-number comparison | `21 ? 21` | seed | timeout | 230,370 | 13,982 | 330,217 | — | 15.003 | — | Equality trigger excludes 21 (see below) · [rows](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L389) |
| whole-number comparison | `9 ? 7` | seed | checked | 4,284 | 249 | 647 | 63 | 0.088 | pass | greater |
| whole-number comparison | `99 ? 100` | held | checked | 110,267 | 6,524 | 264,538 | 235 | 10.338 | pass | less |
| addition | `7+8` | seed | checked | 5,078 | 288 | 2,444 | 98 | 0.185 | pass | 15 |
| addition | `19+1` | seed | checked | 3,325 | 186 | 717 | 53 | 0.170 | pass | 20 |
| addition | `29+1` | seed | checked | 3,331 | 185 | 726 | 49 | 0.188 | pass | 30 |
| addition | `39+1` | seed | checked | 3,331 | 185 | 727 | 49 | 0.185 | pass | 40 |
| addition | `23+14` | seed | checked | 128,287 | 7,548 | 351,943 | 454 | 11.992 | pass | 37 |
| addition | `47+58` | seed | timeout | 40,365 | 2,377 | 488,736 | — | 15.255 | — | Trigger joins or rekeying · [rows](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L409) |
| addition | `199+1` | held | checked | 135,485 | 7,989 | 366,393 | 262 | 13.581 | pass | 200 |
| addition | `127+85` | held | timeout | 72,241 | 4,239 | 631,061 | — | 15.118 | — | Trigger joins or rekeying · [_trigger_key](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L342) |
| multiplication | `23*10` | seed | checked | 1,955 | 113 | 74 | 57 | 0.067 | pass | 230 |
| multiplication | `4*100` | seed | checked | 72,889 | 4,249 | 181,668 | 136 | 7.585 | pass | 400 |
| multiplication | `3*4` | seed | checked | 48,957 | 2,824 | 119,014 | 149 | 5.085 | pass | 12 |
| multiplication | `6*7` | seed | timeout | 199,207 | 12,033 | 231,004 | — | 15.009 | — | Trigger joins or rekeying · [_trigger_key](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L342) |
| multiplication | `12*3` | seed | timeout | 188,943 | 11,317 | 297,829 | — | 15.001 | — | Rule firing or e-graph rebuild · [intern](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/egraph.py#L43) |
| multiplication | `23*4` | seed | timeout | 116,734 | 6,873 | 326,461 | — | 15.016 | — | Trigger joins or rekeying · [rows](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L408) |
| multiplication | `12*13` | seed | timeout | 140,268 | 8,289 | 438,147 | — | 15.003 | — | Trigger joins or rekeying · [match](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/egraph.py#L272) |
| multiplication | `24*17` | held | timeout | 123,156 | 7,204 | 442,112 | — | 15.005 | — | Trigger joins or rekeying · [present](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/egraph.py#L312) |
| subtraction | `15-7` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | required theory tests |
| subtraction | `42-18` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | required theory tests |
| exact division | `12/3` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | required theory tests |
| division with remainder | `14/3 with remainder` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | existential goal witnesses |
| same-denominator sum | `2/5 + 1/5` | seed | checked | 826 | 49 | 0 | 48 | 0.049 | pass | 3/5 |
| same-denominator sum | `3/7 + 2/7` | seed | checked | 1,678 | 95 | 55 | 45 | 0.077 | pass | 5/7 |
| same-denominator sum | `7/15 + 8/15` | held | checked | 4,118 | 229 | 713 | 114 | 0.200 | pass | 15/15 |
| fraction times whole | `2/5 * 3` | seed | checked | 4,007 | 212 | 2,434 | 63 | 0.346 | pass | 6/5 |
| fraction times whole | `1/7 * 2` | seed | checked | 1,677 | 95 | 54 | 46 | 0.100 | pass | 2/7 |
| fraction times whole | `3/7 * 4` | held | checked | 50,644 | 2,887 | 119,014 | 165 | 5.602 | pass | 12/7 |
| mixed to improper | `1 2/5 to improper` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | required theory tests |
| improper to mixed | `7/5 to mixed` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | existential goal witnesses |
| fraction reduction | `6/8 to lowest terms` | seed | rejected | 0 | 0 | 0 | — | <0.001 | — | existential goal witnesses |
| fraction to decimal | `3/10 to decimal` | seed | checked | 492 | 28 | 0 | 28 | 0.049 | pass | 0.3 |
| fraction to decimal | `7/10 to decimal` | seed | checked | 492 | 28 | 0 | 28 | 0.048 | pass | 0.7 |
| fraction to decimal | `37/100 to decimal` | held | checked | 641 | 37 | 0 | 37 | 0.028 | pass | 0.37 |
| decimal to fraction | `0.3 to fraction` | seed | checked | 492 | 28 | 0 | 28 | 0.028 | pass | 3/10 |
| decimal to fraction | `0.7 to fraction` | seed | checked | 492 | 28 | 0 | 28 | 0.023 | pass | 7/10 |
| decimal to fraction | `0.37 to fraction` | held | checked | 641 | 37 | 0 | 37 | 0.036 | pass | 37/100 |
| m to cm | `1 m to cm` | seed | checked | 1,777 | 102 | 60 | 54 | 0.081 | pass | 100 cm |
| m to cm | `3 m to cm` | seed | checked | 70,494 | 4,091 | 181,781 | 131 | 6.553 | pass | 300 cm |
| m to cm | `12 m to cm` | held | checked | 92,565 | 5,381 | 246,805 | 219 | 9.430 | pass | 1200 cm |
| hr to min | `1 hr to min` | seed | checked | 1,666 | 95 | 60 | 42 | 0.072 | pass | 60 min |
| hr to min | `2 hr to min` | seed | checked | 73,022 | 4,249 | 180,316 | 193 | 7.326 | pass | 120 min |
| hr to min | `12 hr to min` | held | checked | 97,299 | 5,671 | 241,270 | 283 | 11.929 | pass | 720 min |
| angle addition | `35° + 55°` | seed | timeout | 97,350 | 5,731 | 485,219 | — | 15.003 | — | Trigger joins or rekeying · [_trigger_key](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L342) |
| angle addition | `20° + 30°` | seed | checked | 3,469 | 193 | 749 | 57 | 0.176 | pass | 50° |
| angle addition | `125° + 55°` | held | timeout | 69,087 | 4,076 | 630,570 | — | 15.001 | — | Trigger joins or rekeying · [rows](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py#L409) |

### Failure mechanisms

- **Contract refusals.** `15-7` and `42-18` have natural solutions, and `12/3` is exact. Wake rejects the admission tests for all three, and for proper mixed input `1 2/5`, at `Wake.__init__`. The same guard rejects the existential goals for `14/3` with remainder, `7/5` in mixed notation, and `6/8` reduced to lowest terms. No pricing change or longer run can exercise those contracts through the current entry point. The independent replay checker enforces the same scope. [Wake guard](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py) · [Fresh-store replay](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/replay.py)
- **A proved comparison blind spot.** In `21 ? 21` the only law concluding the `equal` tag is premise-free and its universal is unbound. Wake's non-equational trigger pool for that case consists of scoped names and closed terms taken from constructor bodies. The benchmark has no names and its natural closed constructor terms denote only 0 through 10. The raw 21 spellings introduce pointers and definitions but do not add their class to that pool. The two strict heads produce different tags. Thus this implementation cannot generate the required equality-tag fact on the prompt even if the wall cutoff is removed. The `34 ? 43` timeout is distinct. It uses a strict head and timed out during the general search. [Trigger pool and row generation](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/wake.py)
- **Mixed expressions spend time generating spellings for the wrong output type.** The wall interrupts on all three occurred inside the output chart while the graph had only 82–92 terms. The chart iterates every constructor, including the recursively binary input-expression type, and profiles/joins those recipes even when the requested output is a numeral. The search had scanned at most 63 partial triggers when it stopped. The wall timer does not establish whether the ensuing semiring proof search would succeed with a cheaper chart. [Chart compilation](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/chart.py)
- **Broader arithmetic runs spend the wall budget inside search over the semiring.** The table gives the sampled subsystem at each cutoff. Matching, rebuilds, trigger rekeying and unsuccessful chart joins cost real time while only proposals, admitted chart rows and raw actions are debited. Equational triggering also rejects a proposed side that increases variable occurrence counts unless that side is already present. Thus distributivity does not freely introduce a fresh sum of products. These are concrete restrictions on rediscovery of arithmetic techniques. For a timed-out numerical prompt outside the equality-tag blind spot, the stopping phase and observed work are evidence of the bottleneck. They do not identify the unique missing proof step or show the contract is unsolvable.

## Sleep, learned skills and Wake 2

Sleep sees only fresh-replayed seed slices, pooled by identical R0 presentation. Failed seeds and every held-out prompt are excluded. Skills retain their local Sleep IDs. The table lists primitive actions in order, including the primitive expansion of nested uses. Nested entries give zero-based action offsets and callee IDs. The JSONL driver output includes the ports, imports, slots, probes and literal action arguments. `J` is the R1a training cost in ticks.

| Corpus | Checked seeds | Sleep stop | Seconds | Raw → learned J | Dictionary size | Prerequisite edges |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| Mixed expressions | 0 | unavailable | — | — | — | — |
| Two-place conversions | 4 | completed | 0.166 | 2,048 → 2,016 | 1 | ∅ |
| One-ten regrouping | 1 | completed | 1.504 | 2,400 → 2,384 | 1 | ∅ |
| Comparison | 2 | completed | 43.901 | 5,776 → 5,474 | 4 | s0 → s2, s1 → s2 |
| Whole-number arithmetic | 8 | timeout | 60.278 | 16,720 → 14,904 | 9 | s1 → s2, s3 → s5, s1 → s7, s1 → s8 |
| Fraction arithmetic | 4 | completed | 1.690 | 3,232 → 2,714 | 3 | s0 → s1, s0 → s2 |
| Fraction reduction | 0 | unavailable | — | — | — | — |
| Fixed-point conversions | 4 | completed | 0.341 | 1,792 → 1,780 | 2 | s0 → s1 |
| Metres to centimetres | 2 | completed | 1.955 | 2,960 → 2,944 | 1 | ∅ |
| Hours to minutes | 2 | completed | 5.605 | 3,760 → 3,734 | 1 | ∅ |
| Angle addition | 1 | completed | 0.095 | 912 → 848 | 1 | ∅ |

| Corpus and skill | Ports and slots p | Imports and probes g | Imports | Ordered primitive actions | Nested uses |
| --- | ---: | ---: | ---: | --- | --- |
| Two-place conversions s0 | 3 | 4 | 3 | follow, define, cong, multiply commutativity, trans, cong, trans | — |
| One-ten regrouping s0 | 2 | 1 | 1 | add associativity, cong, trans | — |
| Comparison s0 | 2 | 1 | 1 | add associativity, cong, trans | — |
| Comparison s1 | 4 | 1 | 1 | distribution, sym, trans | — |
| Comparison s2 | 0 | 0 | 0 | multiply identity, sym, add associativity, cong, trans, cong, trans, distribution, sym, trans, add associativity, cong, trans, add associativity, cong, trans, add associativity, trans | 2:s0, 7:s1, 10:s0, 13:s0 |
| Comparison s3 | 2 | 1 | 0 | read, define, sym | — |
| Whole-number arithmetic s0 | 0 | 0 | 0 | add associativity, add associativity, add associativity, multiply identity, sym, cong, trans, cong, trans, distribution, sym, trans, cong, trans, cong, trans, add associativity, trans, sym, trans, sym, trans, sym, trans, multiply identity, sym, trans, cong, trans, cong, trans, trans, trans, cong, trans, distribution, sym, trans | — |
| Whole-number arithmetic s1 | 3 | 2 | 1 | read, define, trans | — |
| Whole-number arithmetic s2 | 4 | 7 | 1 | add identity, sym, read, follow, define, trans, read, define, trans, cong, read, follow, define, read, define, trans, cong, trans, add associativity, multiply identity, sym, cong, trans, distribution, sym, trans, trans, cong, trans | 6:s1, 13:s1 |
| Whole-number arithmetic s3 | 5 | 2 | 2 | cong, trans, distribution, sym, trans | — |
| Whole-number arithmetic s4 | 3 | 3 | 3 | cong, sym, cong, trans, cong, trans, add associativity, trans, cong, trans, add associativity, sym, trans | — |
| Whole-number arithmetic s5 | 1 | 0 | 0 | add associativity, multiply identity, sym, cong, trans, cong, trans, distribution, sym, trans, trans, trans, cong, sym, multiply identity, sym, trans, cong, trans, cong, sym | 5:s3 |
| Whole-number arithmetic s6 | 3 | 1 | 1 | add associativity, cong, trans, add associativity, trans | — |
| Whole-number arithmetic s7 | 1 | 5 | 0 | read, follow, read, follow, define, define, trans, read, define, trans | 7:s1 |
| Whole-number arithmetic s8 | 4 | 4 | 3 | define, trans, read, define, trans | 2:s1 |
| Fraction arithmetic s0 | 3 | 2 | 1 | read, define, trans | — |
| Fraction arithmetic s1 | 1 | 3 | 0 | read, follow, define, read, define, trans, form, form, read, follow, read, define, sym, trans, define, sym, trans | 3:s0 |
| Fraction arithmetic s2 | 2 | 5 | 0 | read, follow, define, read, define, trans, form, form, read, follow, read, define, sym, trans, define, sym, trans, read, follow, define | 3:s0 |
| Fixed-point conversions s0 | 3 | 2 | 1 | read, define, trans | — |
| Fixed-point conversions s1 | 1 | 3 | 0 | read, follow, define, read, define, trans | 3:s0 |
| Metres to centimetres s0 | 2 | 1 | 1 | add associativity, cong, trans | — |
| Hours to minutes s0 | 4 | 1 | 1 | add associativity, sym, trans | — |
| Angle addition s0 | 3 | 4 | 1 | read, follow, define, trans, read, define, trans, add identity, trans | — |

Wake 2 runs the unmodified committed dispatcher with the learned library, including the already-verified incumbent from whole-number Sleep's wall cutoff. A wall loss means cold checked and learned timed out at the common wall budget. Pure tick conclusions extend only through the observed deterministic prefixes. The range column gives the budgets where the arms have unequal verified reach and records cases with a censored upper range.

| Held-out prompt | Cold stop / ticks | Learned stop / ticks | Learned calls | Wall reach | Unequal tick reach or censoring |
| --- | --- | --- | ---: | --- | --- |
| `90 to expanded` | checked / 1,501 | checked / 1,501 | 0 | tie | — |
| `9*10+0 to standard` | checked / 1,518 | checked / 640 | 1 | tie | 640–1,517 learned only |
| `5 tens 9 ones, regroup one ten` | timeout / 85,190 | timeout / 15,515 | 88 | tie | 15,515–1,048,576 unresolved |
| `99 ? 100` | checked / 110,267 | timeout / 12,767 | 93 | loss | 12,767–1,048,576 unresolved |
| `199+1` | checked / 135,485 | timeout / 5,845 | 54 | loss | 5,845–1,048,576 unresolved |
| `127+85` | timeout / 72,241 | timeout / 7,086 | 61 | tie | 7,086–1,048,576 unresolved |
| `24*17` | timeout / 123,156 | timeout / 7,321 | 68 | tie | 7,321–1,048,576 unresolved |
| `7/15 + 8/15` | checked / 4,118 | timeout / 48,614 | 243 | loss | 4,118–48,613 cold only, 48,614–1,048,576 unresolved |
| `3/7 * 4` | checked / 50,644 | timeout / 55,539 | 289 | loss | 50,644–55,538 cold only, 55,539–1,048,576 unresolved |
| `37/100 to decimal` | checked / 641 | checked / 870 | 0 | tie | 641–869 cold only |
| `0.37 to fraction` | checked / 641 | checked / 870 | 0 | tie | 641–869 cold only |
| `12 m to cm` | checked / 92,565 | timeout / 13,477 | 72 | loss | 13,477–1,048,576 unresolved |
| `12 hr to min` | checked / 97,299 | checked / 108,798 | 2 | tie | 97,299–108,797 cold only |
| `125° + 55°` | timeout / 69,087 | timeout / 48,719 | — | tie | 48,719–1,048,576 unresolved |

The learned arm had **five wall-budget losses and no gain**. Expansion to standard notation gained reach at lower tick budgets. Both decimal conversions and the hours-to-minutes holdout paid more ticks with the library, even though both arms checked. The fraction holdouts had over 240 learned calls each and timed out despite cold success. Their changes in reach accompany an actual change in search, beyond charging a fixed retrieval surcharge.

The zero-port, zero-slot, zero-guard fragments are particularly telling. Comparison s2 is an 18-action arithmetic fragment nested over s0 and s1. The arithmetic incumbent's s0 is a 37-action fragment with no parameters. These are mechanically recurrent closed graph fragments. They cannot supply parameterized comparison or multiplication procedures. Likewise the fixed-denominator fraction arithmetic successes test the declared numerator task, and the fixed-point conversions test spelling changes. The successful test strata therefore provide limited evidence about broader arithmetic mastery.

## R3 exact construction on the checked subset

The exact runs use the production conditional checked-plan entry point with the discovered, replayed corpus. Profiles are grouped by request, with equal mass on independently replayed seed cases. Each has a `2^20` tick bound, the preparation threshold is `2^20`, and all objective weights are one. Held-out cases remain separate. A completed row means production branch-and-bound returned an optimum and its certificate verified against regenerated prices. Skills and edges are reported in Sleep coordinates.

| Corpus | Dictionary size | Planned terminal / preparation rows | Exact R3 outcome | Compile / solve / fresh verify s | Winning skills · covers | Objective |
| --- | ---: | ---: | --- | --- | --- | ---: |
| Two-place conversions | 1 | 8 / 1 | optimal | 0.337/<0.001/0.397 | s0 · ∅ | 2289 |
| One-ten regrouping | 1 | 2 / 1 | 60 s timeout | — | — | — |
| Comparison | 4 | 32 / 108 | 60 s timeout | — | — | — |
| Whole-number arithmetic | 9 | 4,096 / 59,049 | Sleep incomplete | — | — | — |
| Fraction arithmetic | 3 | 32 / 27 | 60 s timeout | — | — | — |
| Fixed-point conversions | 2 | 16 / 6 | optimal | 0.372/<0.001/0.376 | ∅ · ∅ | 984 |
| Metres to centimetres | 1 | 4 / 1 | 60 s timeout | — | — | — |
| Hours to minutes | 1 | 4 / 1 | optimal | 13.515/<0.001/13.532 | ∅ · ∅ | 37344 |
| Angle addition | 1 | 2 / 1 | optimal | 0.276/<0.001/0.316 | ∅ · ∅ | 3469 |

The largest completed Grade 4 Sleep dictionary had four skills. The reported arithmetic incumbent had nine skills when Sleep timed out. A repeat stopped with eight, so nine is a measured incumbent size, not a fixed dictionary size. Neither reached the table-size wall measured below. Grade 4 hit a different R3 limit first. A targeted 25-second regrouping replay stopped inside the only seed evaluation for the learned repertoire. The empty repertoire had already checked, but the second evaluation had logged 84 learned calls, spent 13,555 ticks and was still building a spelling chart. Exactly one of two terminal evaluations and zero of one preparation rows had completed. Fraction R3 stopped at nine of 32 evaluations, after 736 library calls in the active case. Length R3 stopped at three of four, after 153 calls in the active case. The comparison worker hit its backstop before returning R3 phase data. The timed jobs stopped before exact optimization received a complete price table wherever the compilation phase was observed.

Among the four certified optima, only the two-place conversion kept a skill. Its definition is a seven-action fragment for translating an expanded form into the standard numeral, witnessed at two distinct seeds. The other three optima selected the empty repertoire under the stated objective. The learned prerequisites that did occur were internal nesting edges in Sleep dictionaries. No returned R3 winner had a cover edge.

### Measuring the R3 compiler wall

For a dictionary of size `h`, production evaluates every repertoire and every case. With `c` cases that is exactly `c × 2^h` terminal evaluations. The preparation table has exactly `h × 3^(h−1)` rows for `h > 0`. Choose the head, then each other skill is either outside the repertoire, selected but unmastered, or selected and mastered. These rows are compiled before exact optimization. Pricing can dominate long before the preparation table gets large. [Production table compiler](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/src/mastery_dag/r01/reintegrated.py)

The table-size control is a separate non-Grade-4 run. Production cold discovery and Sleep learn one skill per independent involution sort. R3 then compiles with one reflexive terminal case, so terminal search is deliberately cheap and the preparation-table cost is visible. The limits apply per compilation after discovery, including a 1,024 MiB address-space limit. RSS measures resident memory and differs from that limit.

| Actual control size | Terminal evaluations required | Preparation rows required | 15 s trial | 30 s trial |
| ---: | ---: | ---: | --- | --- |
| 11 | 2,048 | 649,539 | Compiled in 8.676 s, 214.4 MiB RSS | Compiled in 8.662 s, 214.3 MiB RSS |
| 12 | 4,096 | 2,125,764 | Timeout after 1,123,673 cuts, 368.4 MiB RSS | Compiled in 26.893 s, 685.7 MiB RSS |
| 13 | 8,192 | 6,908,733 | Timeout after 1,128,753 cuts, 370.4 MiB RSS | Timeout after 1,824,032 cuts, 626.6 MiB RSS |

The first measured wall was at **\(\lvert H\rvert=12\)** with 15 seconds and **\(\lvert H\rvert=13\)** with 30 seconds. These are budget-specific compiler control results.

## Reproduction

The Grade 4 run used CPython 3.11.0rc1, the production \(2^{20}\) tick cap, 15-second cooperative Wake deadlines, a worker interruption shortly after the deadline when the engine was still inside an unchecked loop, 60 seconds for Sleep, and 60 seconds for each R3 job. The cold sweep used up to four concurrent workers on an Intel Core i7-1260P host. Later presentation groups were also run independently from the same exported cold certificates to collect the post-Sleep measurements. Elapsed times and the last paid prefix of timed-out workloads are machine- and load-dependent. The driver prints counters, sampled stacks, exact action lists for the learned definitions, replays and R3 winners in JSONL. Optional traces include kernel vertices and ledgers. An external interruption can occur between events of a primitive action, so the driver keeps paid and committed counts distinct where necessary.

```bash
PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 \
PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
python scripts/probe_s1_r01.py --jobs 4 --interrupt-on-overrun \
  --trace-dir /tmp/s1-traces > /tmp/s1-probe.jsonl
```

```bash
for deadline in 15 30; do
  PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 \
  PYTHONPATH=/tmp/mastery-dag-cpsat-deps:src \
  python scripts/probe_s1_r01.py --stage r3-scale \
    --scale-size 11 --scale-size 12 --scale-size 13 --r3-seconds "$deadline"
done
```

## E3 coverage and expressibility

The audit classifies one representative reading of each [E3 title](../../E3-grade4-math-academy-syllabus.md). E3 supplies titles, without exercise contracts, so some assignments depend on whether the prompt is symbolic, verbal, or diagrammatic. The driver checks all 140 IDs and the seven unit counts against the local inventory.

| Class | Meaning |
| --- | --- |
| I | The representative symbolic request fits structural formats and conjunctive atomic goals. This is interface scope; empirical coverage is reported in the Wake rows. |
| II | The direct symbolic contract is expressible in R0 and needs input requirements, auxiliary goal witnesses, or format value tests outside current Wake, replay, and the R3 front end. Restricted variants may fit class I. |
| III | The direct contract calls for nonexistence or completeness rather than an exhibited positive witness. This is a statement about the direct formulation in R0's fragment. |
| IV | The topic requires verbal or contextual interpretation, or requires a convention to infer an intended rule from examples. |
| V | The topic's representative task uses a diagram, plot, number line, or visual instrument deferred to F1. |

Four estimation topics are class II with a declared estimation policy, such as the chosen rounding scale and acceptance rule. Controlled number names and declared unit meanings are public notation. General language interpretation remains class IV. A least-common-multiple or greatest-common-factor result can use positive Bézout and divisibility certificates. The direct demands to establish primality as absence of a nontrivial factorization or to certify an exhaustive factor inventory are class III. This coding leaves alternate positive certificates and explicitly bounded exercises open.

| E3 unit | I | II | III | IV | V | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1. Operations & Algebraic Thinking | 3 | 1 | 0 | 5 | 0 | 9 |
| 2. The Number System | 10 | 5 | 0 | 0 | 0 | 15 |
| 3. Addition & Subtraction | 7 | 6 | 0 | 0 | 0 | 13 |
| 4. Multiplication | 10 | 5 | 2 | 0 | 3 | 20 |
| 5. Division | 2 | 9 | 0 | 1 | 4 | 16 |
| 6. Fractions & Decimals | 16 | 13 | 0 | 5 | 11 | 45 |
| 7. Measurement & Data | 12 | 1 | 0 | 0 | 9 | 22 |
| **Total** | 60 | 40 | 2 | 11 | 27 | 140 |

### 1. Operations & Algebraic Thinking

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `1.1.1` | Evaluate expressions combining addition and multiplication | I | Public expression syntax and a value equality. |
| `1.1.2` | Evaluate expressions combining multiplication and division | II | Exact natural division needs a divisibility domain test; broader quotient semantics need a declared representation. |
| `1.1.3` | Solve multistep story problems with arithmetic | IV | Choose the arithmetic from a verbal scenario. |
| `1.1.4` | Further multistep stories using the four arithmetic operations | IV | Choose and compose operations from a verbal scenario. |
| `1.2.1` | Read multiplication equations as multiplicative comparisons | I | A supplied equation supports a controlled symbolic multiplicative comparison. |
| `1.2.2` | Turn comparison statements into equations | IV | Interpret comparison statements before writing equations. |
| `1.2.3` | Solve stories involving additive and multiplicative comparisons | IV | Select the comparison and its quantities from a story. |
| `1.2.4` | Produce patterns | I | Extend a pattern when the symbolic rule is supplied; the title gives no rule family. |
| `1.2.5` | Recognize patterns | IV | Recognition from examples alone needs a convention for intended rules; a specified symbolic family would be a different contract. |

### 2. The Number System

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `2.3.1` | Digit values in numerals of at most four digits | II | Digit value at a selected position of a numeral needs a positional decomposition certificate or a semantic neighborhood test. |
| `2.3.2` | Digit values in numerals of at most seven digits | II | The same positional contract at greater width; width alone is structurally expressible. |
| `2.3.3` | Express whole-number numerals as number names | I | A bounded controlled number-name grammar can share the numeral's value. |
| `2.3.4` | Read number names for whole numbers | I | The same controlled grammar supports the reverse conversion. |
| `2.3.5` | Standard notation → expanded notation | I | Positional expression syntax plus value equality in a declared width band. |
| `2.3.6` | Expanded notation → standard notation | I | Positional expression syntax to canonical numeral by equality. |
| `2.3.7` | Represent one value with different place-value groupings | I | Equivalent place counts with a public target grouping and value equality. |
| `2.3.8` | Further equivalent regroupings by place | I | Additional widths or grouping targets have the same form; title gives no further guards. |
| `2.3.9` | Regroup by borrowing from another place | I | Positive source-place count can be structural; equality and a one-unit change specify a selected regrouping. |
| `2.4.1` | Compare values by digit position | I | Positive comparison evidence and an explicit order tag; digit strategy is not required by the goal. |
| `2.4.2` | Determine which whole number is greater or whether they are equal | I | Strict additive-gap evidence or equality can certify a three-way order tag. |
| `2.4.3` | Use digit positions to compare whole numbers | I | Same comparison goal at wider digit positions; strategy discovery is unverified. |
| `2.4.4` | Downward rounding of whole numbers | II | General variable-place rounding needs a multiple and interval certificate; fixed-scale syntax can avoid the witness. |
| `2.4.5` | Upward rounding of whole numbers | II | Next-multiple and rounding interval evidence at a selected place. |
| `2.4.6` | Round up when the digit being increased is 9 | II | Same rounding contract at a digit boundary; a 9 does not provide a carry axiom. |

### 3. Addition & Subtraction

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `3.5.1` | Add two 2-digit whole numbers | I | Sum equality on canonical two-digit operands. |
| `3.5.2` | Add a 3-digit number and a 2-digit number | I | Same sum equality with a three-digit operand. |
| `3.5.3` | Add 3-digit numbers | I | Same sum equality on two three-digit operands. |
| `3.5.4` | Add numbers with at most 5 digits | I | Same sum equality with a five-digit width bound. |
| `3.5.5` | Add numbers with at most 7 digits | I | Same sum equality with a seven-digit width bound. |
| `3.5.6` | Add three numbers with multiple digits | I | An extra addend is additional public expression syntax. |
| `3.5.7` | Estimate sums of multi-digit numbers | II | Once the estimation rule is declared, a variable-place rounding certificate uses auxiliary value evidence. |
| `3.6.1` | Subtract two 2-digit numbers | II | A natural difference on arbitrary paired fields needs a solvability requirement, such as an additive gap. |
| `3.6.2` | Subtract a 2-digit number from a 3-digit number | I | Positive most-significant digits and the operand widths already ensure the natural difference exists. |
| `3.6.3` | Subtract 3-digit numbers | II | Same-width operands need a solvability test for natural outputs. |
| `3.6.4` | Subtract numbers with at most 5 digits | II | A five-digit maximum width does not ensure that the minuend is larger. |
| `3.6.5` | Subtract numbers with at most 7 digits | II | A seven-digit maximum width does not ensure that the minuend is larger. |
| `3.6.6` | Estimate differences of multi-digit numbers | II | Requires a specified estimation criterion, with rounding evidence and any natural difference applicability guard. |

### 4. Multiplication

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `4.7.1` | Relate a product to its factors | I | A stated factor pair and its product are related by a multiplication equation. |
| `4.7.2` | Determine a number’s factors | III | An exhaustive factor list needs completeness; a particular factor witness is positive. |
| `4.7.3` | Distinguish primes from composites | III | Nonexistence of a nontrivial factorization is outside the direct positive fragment; compositeness has a positive witness. |
| `4.7.4` | Determine multiples of a number | I | Specified multiplier or finitely many requested initial multiples can be expressed by product equations. |
| `4.7.5` | Find the smallest common multiple | II | Positive least-common-multiple certification can use a divisor and Bézout witnesses once positive inputs are specified. |
| `4.7.6` | Relate being a factor to being a multiple | I | One exhibited multiplier demonstrates both factor and multiple relations; unrestricted yes/no decisions include negative cases. |
| `4.7.7` | Find the largest common factor | II | Divisibility plus a Bézout certificate gives a positive greatest-common-factor contract. |
| `4.8.1` | Use place value to multiply by 10, 100, or 1,000 | I | A power-of-ten product is a value equality over numerals. |
| `4.8.2` | Use the zero pattern for products with 10, 100, or 1,000 | I | Same product contract; efficient use of the spelling is an empirical question. |
| `4.8.3` | Rewrite numerals that have trailing zeros | I | A stated scale supports a factored spelling with the same value. |
| `4.8.4` | Compute products of whole numbers with trailing zeros | I | Products of numerals with trailing zeros have the same multiplication contract. |
| `4.8.5` | Express multiplication through repeated addition | II | A general repeated-sum spelling needs evidence of repeat count and equality of the repeated operands. |
| `4.8.6` | Use repeated subtraction to multiply | II | A symbolic subtraction chain needs value tests connecting consecutive steps and any natural-domain restrictions. |
| `4.8.7` | Estimate products of multi-digit numbers | II | Declaring the estimation rule permits a symbolic task with rounding certificates. |
| `4.9.1` | Area model for 2-digit × 1-digit products | V | Area-grid representation of a two-by-one-digit product. |
| `4.9.2` | Area model for multi-digit × 1-digit products | V | Area-grid representation at greater width. |
| `4.9.3` | Place-value method for 2-digit × 1-digit products | I | Symbolic product and place-value equality; no prewritten partial-product procedure. |
| `4.9.4` | Place-value method for multi-digit × 1-digit products | I | Same symbolic product contract for wider multiplicands. |
| `4.9.5` | Area model for 2-digit × 2-digit products | V | Area-grid representation with both factors two-digit. |
| `4.9.6` | Place-value method for 2-digit × 2-digit products | I | Same symbolic product contract with both factors two-digit. |

### 5. Division

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `5.10.1` | Connect division to multiplication | II | A general inverse-multiplication task returning an exact natural quotient needs divisibility admission. |
| `5.10.2` | Use models to explain what a remainder represents | V | Visual explanation of a remainder. |
| `5.10.3` | Determine what is left over after division | II | A remainder without an explicit quotient needs auxiliary quotient evidence and a bound. |
| `5.10.4` | Name and distinguish the four quantities in division | I | The four quantities can be identified within a supplied, controlled division notation. |
| `5.10.5` | Compute a division result when there is a remainder | II | Euclidean identity plus a strict remainder bound expressed with an additive witness. |
| `5.10.6` | Decide what a remainder means in a given situation | IV | Context decides whether to round up, discard or retain the remainder. |
| `5.10.7` | Use zero patterns to divide by 10, 100, or 1,000 | I | Fixed power-of-ten exact divisions can use inputs with the corresponding trailing-zero spelling. |
| `5.10.8` | Use multiplication to divide by a 1-digit number | II | Exact inverse multiplication on raw fields needs an existence test, or a remainder contract on general inputs. |
| `5.10.9` | Use positional decomposition to divide | II | Positional quotient computation still needs exactness admission or a bounded remainder certificate. |
| `5.10.10` | Estimate quotients involving multi-digit numbers | II | A specified estimation rule permits a symbolic task with rounding and quotient evidence. |
| `5.11.1` | Area model for a 2-digit dividend and 1-digit divisor | V | Area model for two-by-one-digit division. |
| `5.11.2` | Area model for a multi-digit dividend and 1-digit divisor | V | Area model with a wider dividend. |
| `5.11.3` | Further area-model work with multi-digit dividends and 1-digit divisors | V | Further area-model continuation; no additional symbolic contract is specified. |
| `5.11.4` | Partial quotients for a 2-digit dividend and 1-digit divisor | II | Partial-quotient work can use a symbolic sum of multiples; the exact domain needs divisibility admission. |
| `5.11.5` | Partial quotients with a remainder, 2-digit dividend and 1-digit divisor | II | Partial-quotient identity with a proper remainder needs a remainder bound certificate. |
| `5.11.6` | Partial quotients for a multi-digit dividend and 1-digit divisor | II | Symbolic partial quotients at greater width retain the exactness or remainder condition. |

### 6. Fractions & Decimals

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `6.12.1` | Represent fractions with models | V | Visual fraction models. |
| `6.12.2` | Show fractions on a number line | V | Number-line representation of fractions. |
| `6.12.3` | Write number names for unit fractions | I | A controlled unit-fraction grammar names mathematically specified denominator values. |
| `6.12.4` | Write number names for fractions | I | The controlled grammar can include a numerator and denominator. |
| `6.12.5` | Read a fraction as a quotient | I | Fraction and quotient notation can denote the same rational value with a structurally positive denominator. |
| `6.13.1` | Introduce improper fractions | II | An improper-only input class or answer needs a numerator/denominator value guard. |
| `6.13.2` | Show mixed numbers with models | V | Visual mixed-number models. |
| `6.13.3` | Show mixed numbers on a number line | V | Number-line representation of mixed numbers. |
| `6.13.4` | Express division results in mixed notation | II | A canonical mixed division result needs proof that the fractional remainder is proper. |
| `6.13.5` | Improper fraction → mixed number | II | Improper-to-mixed identity needs a proper remainder; improper-only input may also need an admission test. |
| `6.13.6` | Mixed number → improper fraction | II | Natural mixed-number syntax alone cannot require a proper fractional component with variable denominator. |
| `6.14.1` | Use area models to obtain equivalent fractions | V | Area model supplies fraction equivalence. |
| `6.14.2` | Work with equal fractions in different forms | I | Cross-product equality with stated or requested positive denominators; no minimum-size claim. |
| `6.14.3` | Find the smallest shared denominator | II | Smallest shared denominator can be certified by positive common-multiple and Bézout evidence. |
| `6.14.4` | Reduce fractions to simplest form | II | Cross-product equality proves equivalence; primitive form additionally needs Bézout witnesses. |
| `6.15.1` | Determine the order of two fractions | I | Cross-products of fractions with positive denominators admit a symbolic order tag. |
| `6.15.2` | Use unit benchmarks to order fractions | I | Positive symbolic comparison to a supplied unit benchmark. |
| `6.15.3` | Use ½ as a reference in fraction comparisons | I | Positive symbolic comparison to one-half via cross-multiplication. |
| `6.15.4` | Use a shared denominator to compare visual fraction models | V | Shared-denominator comparison of visual fraction models. |
| `6.15.5` | Use a shared denominator to compare fractions | I | Positive common denominator and equivalent numerators can be exhibited explicitly; no least-denominator demand. |
| `6.16.1` | Model addition of fractions with a shared denominator | V | Visual model for adding same-denominator fractions. |
| `6.16.2` | Compute sums of fractions with a shared denominator | I | One shared positive denominator and numerator equality express the sum. |
| `6.16.3` | Compute differences of fractions with a shared denominator | II | Unsigned numerator subtraction needs a solvability requirement on same-denominator inputs. |
| `6.16.4` | Solve stories involving fraction sums with a shared denominator | IV | Story-to-equation modeling for fraction addition. |
| `6.16.5` | Solve stories involving fraction differences with a shared denominator | IV | Story-to-equation modeling for fraction subtraction. |
| `6.16.6` | Use models to split a fraction into addends | V | A visual split of a fraction into addends. |
| `6.16.7` | Express a fraction as a sum of fractions | I | A specified finite additive decomposition has a symbolic equality contract. |
| `6.17.1` | Add mixed numbers whose fractional parts have a shared denominator | II | Canonical mixed input and output need variable-denominator properness tests. |
| `6.17.2` | Subtract mixed numbers whose fractional parts have a shared denominator | II | Properness and unsigned subtraction applicability need value/domain conditions. |
| `6.17.3` | Convert to improper fractions to subtract mixed numbers with a shared denominator | II | Changing spellings does not remove properness and subtraction domain limits. |
| `6.17.4` | Solve stories about adding mixed numbers with a shared denominator | IV | Story-to-equation modeling for mixed-number addition. |
| `6.17.5` | Solve stories about subtracting mixed numbers with a shared denominator | IV | Story-to-equation modeling for mixed-number subtraction. |
| `6.18.1` | Model a unit fraction times a whole number | V | Visual multiplication of a unit fraction. |
| `6.18.2` | Model a fraction times a whole number | V | Visual multiplication of a general fraction. |
| `6.18.3` | Compute a fraction times a whole number | I | General positive-denominator product via numerator equality, without requiring reduction. |
| `6.18.4` | Solve stories about multiplying a fraction by a whole number | IV | Story-to-equation modeling for fraction multiplication. |
| `6.18.5` | Use simplification strategies for fraction × whole-number products | II | A simplest-form result requires a coprimality certificate even when an unsimplified product is easy to express. |
| `6.19.1` | Fractions with power-of-ten denominators | I | Designated decimal scales can be represented by syntax with ordinary place-value meanings. |
| `6.19.2` | Locate decimals on a number line | V | Decimal placement on a number line. |
| `6.19.3` | Compare decimals through the hundredths place | I | Compare scaled values from fixed-precision decimal spellings. |
| `6.19.4` | Fraction → decimal | I | A power-of-ten denominator and the corresponding decimal scale are structural; arbitrary finite decimal representability needs a test. |
| `6.19.5` | Mixed number → decimal | II | General mixed input needs properness and, at a fixed requested precision, a representability condition. |
| `6.19.6` | Decimal → fraction | I | Power-of-ten output denominator can follow the public notation; requesting lowest terms adds a coprimality test. |
| `6.19.7` | Decimal → mixed number | II | General mixed spelling requires properness or an equivalent remainder certificate. |
| `6.19.8` | Compute sums of decimal fractions | I | Sums of decimal fractions have a value-equality contract via stated decimal scales. |

### 7. Measurement & Data

| E3 ID | Topic | Class | Scope judgment |
| --- | --- | --- | --- |
| `7.20.1` | Length measurement units | I | Controlled length-unit labels and conversion definitions; selecting an appropriate unit in a scenario is contextual. |
| `7.20.2` | Mass measurement units | I | Controlled mass-unit labels and conversion definitions. |
| `7.20.3` | Time measurement units | I | Controlled time-unit labels and conversion definitions. |
| `7.20.4` | Volume measurement units | I | Controlled volume-unit labels and conversion definitions. |
| `7.20.5` | Express metric lengths in smaller units | I | Metric length conversion is equality of quantities under stated unit meanings. |
| `7.20.6` | Express customary lengths in smaller units | I | Customary length conversion with supplied unit semantics. |
| `7.20.7` | Express volumes in smaller units | I | Volume conversion with supplied unit semantics. |
| `7.20.8` | Express masses in smaller units | I | Mass conversion with supplied unit semantics. |
| `7.20.9` | Express durations in smaller units | I | Duration conversion with supplied unit semantics. |
| `7.21.1` | Make and read line plots | V | Constructing and reading a line plot. |
| `7.21.2` | Make and read line plots involving fractions | V | Line plots with fractional values. |
| `7.22.1` | Distinguish points, lines, rays, and line segments | V | Recognize geometric objects in the depicted setting; symbolic type declarations would be a separate contract. |
| `7.22.2` | Identify angles and quantify their size | V | Identification and measurement of depicted angles. |
| `7.22.3` | Relate angle measure to circles | V | Circle-based representation of angles; symbolic turn-to-degree conversion would fit a quantity equality. |
| `7.22.4` | Read angle sizes with a protractor | V | Protractor diagram and instrument reading. |
| `7.22.5` | Classify angles of 90°, 180°, 360°, and 0° | I | For given degree measures the named classes have positive equality definitions. |
| `7.22.6` | Distinguish acute, obtuse, and reflex angles | I | For given degree measures the three named open intervals have positive order definitions. |
| `7.22.7` | Sort figures by their angles | V | Sort figures using their depicted angle properties. |
| `7.22.8` | Add angle measures | I | Add supplied degree measures as scalar quantities. |
| `7.22.9` | Solve problems about angles | II | Symbolic missing-measure problems can use angle equations and admissibility bounds; diagram-based instances are V. |
| `7.22.10` | Recognize parallel and perpendicular lines | V | Recognition of line relations in figures; a supplied symbolic line theory would be a separate contract. |
| `7.22.11` | Use rectangles as models | V | Rectangle modeling uses a diagrammatic representation. |
