# R1b Revision 4 empirical report

**Draft experiment.** All 13 manifest runs reached a checked answer within the 1,048,576-tick cap. Training compressed all three corpora in the restricted Sleep search. On held-out prompts, only words gained reach. Decimal paid for 49 unsuccessful retrievals. Geometry used learned work in its proof and still cost over ten times as many ticks as the primitive arm.

The experiment uses the declarations in [R0 §4](R0-non-cheating-theory-input.md#4-checks-against-the-domains), the retrieval and objective in [R1a §3](R1a-derived-skills-and-coupled-library-learning.md#3-one-minimum-over-libraries-factorizations-and-solution-covers), and the [Revision 4 manifest](R1b-cold-start-discovery.md#1-contract-and-experiment). The held-out output spellings emerge from the chart. The engine has no domain-specific branches.

## Wake

“Raw” counts charged R0 vertices outside calls. “Expanded” counts R0 vertices replayed inside calls. The competitor column gives frequencies as `(compatible definitions, passing guards)`. “Call in slice” gives the number of retained primitive vertices from each contributing call. Times include fresh-store verification and exclude trace encoding and control runs.

| Domain | Prompt | Arm | Stop | Ticks | Raw | Proposals | Chart rows | Foci | Competitors | Calls | Expanded | Slice | Call in slice | Wall s |
|---|---|---|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---:|
| Words | `aA` | Wake 1 | Checked | 436 | 26 | 10 | 10 | 0 | — | 0 | 0 | 21 | No | 0.003 |
| Words | `aAb` | Wake 1 | Checked | 6,995 | 417 | 255 | 68 | 0 | — | 0 | 0 | 75 | No | 0.034 |
| Words | `bBa` | Wake 1 | Checked | 7,027 | 419 | 255 | 68 | 0 | — | 0 | 0 | 75 | No | 0.045 |
| Words | `aAaAb` | Primitive | Checked | 7,802 | 467 | 262 | 68 | 0 | — | 0 | 0 | 85 | No | 0.035 |
| Words | `aAaAb` | Learned | Checked | 4,451 | 94 | 33 | 33 | 80 | `(1,0)×79, (1,1)×1` | 1 | 24 | 87 | Yes, 18 | 0.035 |
| Decimal | `29+1` | Wake 1 | Checked | 3,301 | 185 | 182 | 159 | 0 | — | 0 | 0 | 49 | No | 0.092 |
| Decimal | `39+1` | Wake 1 | Checked | 3,301 | 185 | 182 | 159 | 0 | — | 0 | 0 | 49 | No | 0.084 |
| Decimal | `199+1` | Primitive | Checked | 135,161 | 7,989 | 5,625 | 1,712 | 0 | — | 0 | 0 | 262 | No | 8.313 |
| Decimal | `199+1` | Learned | Checked | 136,876 | 7,989 | 5,625 | 1,712 | 49 | `(1,0)×49` | 0 | 0 | 262 | No | 9.275 |
| Geometry | I.1 #1 | Wake 1 | Checked | 629 | 37 | 17 | 20 | 0 | — | 0 | 0 | 22 | No | 0.006 |
| Geometry | I.1 #2 | Wake 1 | Checked | 629 | 37 | 17 | 20 | 0 | — | 0 | 0 | 22 | No | 0.006 |
| Geometry | Dependent transfer | Primitive | Checked | 20,121 | 1,201 | 561 | 344 | 0 | — | 0 | 0 | 53 | No | 0.547 |
| Geometry | Dependent transfer | Learned | Checked | 215,512 | 5,656 | 2,106 | 264 | 4,539 | `(1,0)×4446, (1,1)×93` | 10 | 220 | 54 | Yes, 22 and 2 | 4.892 |

The word answers were empty, `b`, `a`, and `b`. The learned held-out arm paid 2,881 ticks for retrieval and saved 373 raw actions. Both decimal arms spelled `200` with identical primitive actions and slices. Their 1,715-tick gap is exactly the failed retrieval charge. Both geometry arms produced one apex and a dependent ray witness. Primitive geometry fired 4 depth-one and 150 depth-two binders. Learned geometry, including call expansions, fired 4 and 88 and skipped 960 over-depth triggers after premise materialization. Retrieval alone cost 122,646 ticks. The learned arm also used 4,455 more raw actions, largely literal substitution and congruence bookkeeping.

### Paired reach at every common integer cap

| Held-out prompt | Both fail | Learned alone | Primitive alone | Both succeed |
|---|---|---|---|---|
| `aAaAb` | 0–4,450 | 4,451–7,801 | ∅ | 7,802–1,048,576 |
| `199+1` | 0–135,160 | ∅ | 135,161–136,875 | 136,876–1,048,576 |
| Dependent transfer | 0–20,120 | ∅ | 20,121–215,511 | 215,512–1,048,576 |

The driver reran each arm at its first checked cap and one tick below. The first checked cap reproduced the full trace fingerprint. The lower cap exhausted. The ledger debits before each event and cap never changes ranking, so these thresholds determine every interval with Sleep held fixed.

## Sleep

**Exact within the following family.** Each checked slice supplies one variant in its original primitive order. Every nonempty contiguous interval is a candidate cut. Intervals are contractible and can unfold in that same order. An interval uses the fixed literal skeleton with typed port renaming, or one of two deterministic pairwise anti-unifications of intervals with the same action colors. The anti-unifications descend through common term symbols or abstract outer differing subterms. Literal probe labels, receipt identities, rule positions and exact slot supports remain constraints. Rigid symbolic replay and concrete guard/expansion checks certify admitted uses.

The solver compares an empty library with a single flat definition at any set of disjoint sites. In this family a valid invocation costs $25+p+g$ ticks at every site, including exactly one passing guard against that site's own preceding prefix. Interval scheduling minimizes the corpus replay charge for each candidate. The optimizer adds its header and raw definition cost, checks proposed uses, and breaks ties by unfolded reference count and serialization. Setup and replay are separate in the table. Divide $J$ by 16 to convert ticks to R1a units.

| Domain | Slice sizes | Variants | Interval cuts | Open cuts after recurrence filter | Pair lift attempts | Structural patterns | Patterns with disjoint payable uses | Plans replay-checked | Raw $J$ | Setup | Replay | Winning $J$ | Wall s | Peak traced MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | 21, 75, 75 | 3 | 5,931 | 2,138 | 6,624 | 3,512 | 1,164 | 1 | 2,736 | 400 | 2,042 | 2,442 | 5.36 | 121.5 |
| Decimal | 49, 49 | 2 | 2,450 | 1,232 | 2,500 | 2,064 | 826 | 1 | 1,568 | 416 | 840 | 1,256 | 11.59 | 251.9 |
| Geometry | 22, 22 | 2 | 506 | 506 | 20 | 248 | 228 | 1 | 704 | 368 | 56 | 424 | 0.41 | 25.5 |

The recurrence filter excludes action skeletons lacking two disjoint sites. “Structural patterns” is the catalogue count before symbolic replay. “Disjoint payable uses” counts patterns with at least two disjoint structural matches at positive per-call savings, before definition setup and replay verification. Each domain's lowest objective candidate replayed at both chosen sites. All searches used a 120-second wall limit per Sleep and per Wake. The table combines an uninstrumented wall-time run with a separate Python-allocation peak measurement. Traced timings were about 25 s, 49 s and 2 s. Peak traced memory measures Python allocations during Sleep.

The fixed-slice audit counted every contractible nonempty cut by counting convex sets in the producer DAG. It also counted eligible single blocks of binder-free inference, before searching for replacements. Each count took under 3 s with a 30 s cutoff. Counting shares subproblems and does not materialize any of these cuts.

| Wake 1 slice | All contractible cuts | Eligible single inference blocks |
|---|---:|---:|
| `aA` | 10,764 | 1,632 |
| `aAb` or `bBa`, each | 12,499,711,928,800 | 1,788,181,918,614 |
| `29+1` or `39+1`, each | 646,951,435 | 11,410,267 |
| I.1, each | 3,386 | 1,031 |

Sleep enumerated zero R1a §2.1 block replacements. The audit counts single cuts in the original slices. It excludes alternative proofs and simultaneous block packs. Exhaustive materialization of the word cuts alone would require over 208 billion cuts per second to finish in 120 s. The geometry cut count is small by comparison. This experiment leaves unrestricted replacement, additional lifts, joint library selection and nested factorizations unevaluated, so it supplies no unrestricted optimum or end-to-end runtime estimate.

**Actual selected definitions and transfer.**

- **Words.** The 24-vertex interval `[13,37)` is shared by the checked `aAb` and `bBa` slices. It imports six literal equations over four already exposed word handles and two support-free group terms. It lifts inverse-pair reassociation, part of the suffix reduction and the right-law proof that ultimately enables the left-unit simplification. In `aAaAb` its term ports bind $(b,a)$ on the inner `aAb` suffix. One output equates that suffix handle's meaning with $(aa^{-1})b$. Further retained outputs supply the equality chain used under the outer product. The checked slice includes 18 of the 24 vertices.
- **Decimal.** The 25-vertex interval `[3,28)` is shared by both training slices. It imports the first-digit definition over a tail and two word ports, with one support-free natural term slot. Six probes confirm a `digit9` followed by an empty tail and a standalone `1`. The effect reads their meanings, reassociates the sum, derives the distribution and identity equations used in the carry, and builds the empty and zero-tail nodes. In `199+1`, the tail directly licensed by the first-digit definition has another `digit9` below it. The inner `digit9` with an empty child lacks the required first-digit import. All 49 guards failed. This result concerns the selected interval family.
- **Geometry.** The 22 vertices are the full checked I.1 slice, with two point ports and one apartness import. Its joint intersection introduces the apex and both incidence facts in one action. The definition proves the distance equations and emits and reads the variable leaf. Both corpus invocations cost 28 ticks. In transfer the first call at $(A,B)$ supplies the apex $C$, positivity, radius equations and the emitted leaf used by the final slice. A later call at $(A,C)$ contributes the distance symmetry and its reversal used to transport $d(C,A)$.

Each selected library has one node and an empty prerequisite edge set. The family prevents nesting, so the empty sets provide no empirical evidence against useful prerequisite edges.

## Specification audit

- **Tick accounting misses the largest search costs.** The decimal held-out arms each examined 366,393 partial trigger rows and made 934,602 pattern scans for 5,625 debited proposals. Frozen minimum-priority batches finish before the next chart test. A priority-2 batch in decimal led to a long stretch of raw congruence and transport work. All prompts eventually succeeded, so these runs demonstrate delay and search blow-up rather than permanent starvation.
- **Dirty-focus broadcast can swamp useful reuse.** The geometry bucket tries every compatible pair as it becomes dirty. Fresh witnesses enlarge the set of pairs. Of 4,539 geometry retrievals, 93 had a passing guard and 10 dispatched. Only two calls contributed vertices to the checked proof. Cached guard results are private to each trial, so these costs buy no observations for losing trials.
- **Passing guards and later eligibility differ.** Revision 4 intentionally charges guard success before checking anchored bindings, novelty, prior execution and depth. Also, R1a imports distinguish receipt multiplicities, while Revision 4 gives duplicate receipts no dirtiness. A previously failing guard can gain the second distinct receipt it needs without that duplicate alone scheduling the focus again. The reported runs use the specified stamping policy.
- **Ordering details need a convention.** The draft orders literal serialization, private IDs and class representatives but leaves room over the least colliding application pair and replay receipt order for equivalent law declarations. The run uses the least pair of literal term IDs, keeps declared premises and heads in the R0 proof log, and uses permutation- and reversal-invariant law keys in the agenda. The two I.1 samples produce identical traces. These are reproducible results for those conventions.
- **Training gain does not establish the advertised transfer path.** Words selected an inference cut whose literal imports need the suffix observations, so the earlier input-demand calls suggested in §6 did not occur. Decimal selected a guarded two-digit computation and obtained zero dispatches. Geometry's learned I.1 proof was genuine reuse with a large reach regression.

## Reproduction and verification

Run [the driver](../../../scripts/verify_r1b.py) with Python bytecode disabled. It writes the ordered debit ledger, literal actions with premise and transport wires, witness depths, focus buckets, chosen bindings, call expansions, and checked certificates for each prompt. The trace includes the retained vertices per call, and the summary breaks raw and expanded actions down by operation. Saved successful traces can be replayed by passing `--replay`, `--domain` and the manifest `--prompt`.

```sh
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=42 python scripts/verify_r1b.py --check-caps --trace-dir /tmp/r1b-42
PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=17 python scripts/verify_r1b.py --trace-memory --compare /tmp/r1b-42/summary.json --trace-dir /tmp/r1b-17
PYTHONDONTWRITEBYTECODE=1 python scripts/verify_r1b.py --domain geometry --prompt 'I.1 #1' --replay '/tmp/r1b-42/geometry-I.1 #1.trace.json' --count-cuts
```

Every reported success was independently replayed from fresh opaque occurrences, with literal conclusion citations and structural read/follow evidence. Replaying the primitive logs under changed static formats, requirements and goals preserved every action result and the deliberately invalid action failures. The primitive kernel accepts only Syntax and Inference operations. A tampered certificate with reordered terminal citations was rejected. The two hash-seed runs compare ordered events, certificates, winning libraries and cap intervals, excluding wall time and memory instrumentation.
