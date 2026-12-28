# G2. Exact end-to-end scaling without lies

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft for review.** [Brief](../briefs/G2-exact-scaling-without-lies.md) · [G1](G1-universal-non-template-synthesis.md) · [A3](A3-scalable-apex-cpsat-encoding.md). The optimization domain is the finite checked catalogue emitted by the working tree. G1's bounded synthesis, including its expression and dependency budgets, gives no completeness guarantee over all programs.

## 1. What a verified call can reuse

**Theorem.** Fix the rebuilt linked image, sites, public entry classification, static G1 §3 analysis, deterministic extensional contracts and observation options. At a CALL take the complete ordered BFS snapshot of r0, including sharing, cycles, nulls and labels. Match the entry, snapshot, raw versus paper store and set of snapshot indices already protected as active envelope tags. Match the CALL site too, or parameterize the CALL and RETURN edges by the actual site and continuation. The formal port binding used for practice alone is insufficient. Restrict the shortcut to checked, unperturbed C2. The prototype also requires the same checker and caches only nonpublic calls.

A successful isolated execution under these conditions determines every subsequent *successful activation observation* provided its entire interval fits. Isolation means fresh registers apart from the argument and sealed continuation, blank private allocation region, same borrowed graph and protections. A checked occurrence in a blank-start execution supplies the same certificate. For a call at zero-based tick $i$, paper watermark $w$ and previous probe count $j$, cache the following immutable data.

* Count $t$ includes CALL and matching RETURN. Require $i+t\le T$ and $w+d\le P$ for effective meters and allocation count $d$. On a miss or insufficient room execute normally to preserve the first fault. Charge every occurrence. The suffix, including STOP, must still fit.
* Reserve all $d$ cells, including garbage. Store the fresh result graph **and its relative allocation offsets**. Map offset $a$ to $w+a$, instantiate fresh mutable cells and return the translated root. For full paper or register inspection retain the complete edit and register history with handle substitution, or run traced C2. The compact interface omits these diagnostics.
* Emit the interval $[i,i+t)$ and child intervals in return order with both ends shifted by $i$. Apply the public-site exclusion. Shift probe ticks by $i$ and occurrence numbers by $j$. Retain ordered site/successor keys, directed table observations, distinct probe cells and per-activation loop counts. Keep key counts **partitioned by enclosing calls** for pricing.

**Proof.** Pair borrowed handles by snapshot index, fresh handles by allocation rank, and sealed PCs by continuation. Definite assignment and transitive may-write invalidation exclude ambient reads. Equality respects this injection. READ sees the same label and veto set, FOLLOW the same edge, and LINK the same store restrictions. Each allocation extends the injection. The store kind at the root suffices because raw edges stay raw and C2 permits paper edges only to paper or null. Edits below or at the watermark fail. Probes and branches agree. Apply induction on call rank at nested entries, adding each envelope to the protected set until its paired exit. The exact successor, fresh reachable result and law are checked before publishing a summary. After return only r0 and preserved registers can expose data. Private garbage cannot be reached through the borrowed graph. Monotone allocation and time make the two fit tests sufficient. Resnapshot mutable inputs on every call. Reusing an address after relabeling does not establish a match.

For example, linking a fresh temporary to borrowed paper and then unlinking it can succeed. Linking it to a raw handle fails even on an isomorphic graph. A child reading a field that aliases an ancestor's active envelope also fails even if an isolated unprotected read succeeds. Static confinement alone cannot discharge either check.

**Streaming.** In the predecoded C2 loop maintain the checker stack and paper directly. Meter-only verification skips key collection. The prototype keeps the compact probe stream. Compact capture appends key runs and shared child chunks. On CALL mark the site in the parent path, start an empty child path, and on return test the resume PC in the parent, erasing a closed cycle exactly as in `capture`. This last loop increment depends on the caller. Add internal counts and union distinct cells. For fixed active stages group equal coverage and potential practice masks within each invocation context. A covered tick costs zero, otherwise a witnessed key hit costs $\eta$ and a miss costs one. Count each tick once even with nested calls. An early test $\eta\cdot\text{uncovered}>H$ certifies unready only. Every affordable load and comparison to it uses exact prices.

**Counterfactuals are whole executions.** A caller may ignore the result, or a changed branch may exhaust the remaining clock. Never transfer a witness from the child. Cache by exact image, raw prompt, effective clock and paper, key and witness policy. The runner uses `probe_fuel=1`, one counted trial per key. Preserve its order and liveness/rejoin rules. At the last visit to a hit, try MISS on a copy of the pre-probe registers and the same store, undoing edits and truncating allocations afterwards. If the suffix fails or changes submission, this is the first witness. It cannot be a dead change or a provably unchanged rejoin. Otherwise use the original witness procedure. Run altered suffixes under C2 itself, without baseline call checking or cache shortcuts. A fuel-limited negative establishes no exhaustive irrelevance claim.

## 2. Which rivals can be coalesced

Freeze the evidence universe logically before pruning. Preserve the minimum ticks over **all** certified rivals for each (head, raw) and the original predicate interpretation. Reindex by active extension, full first, with backpointers for equal labels. With the current nonnegative power-of-two grids, recomputing on surviving rows preserves every nonempty proper extension. Any higher threshold already denotes full, and a missing measure is identically zero. Keep original IDs for literal edge enumeration.

1. Intern exact lowered bodies, tables, resolved dependency identities, contracts and exported interfaces. Equality must be structural, including relocation and sharing identity. Cache a repeated lowering with the same inputs. Retain every distinct evaluator/exposure role for later rounds. Neither identical sample outputs nor equal dependency sets prove interchangeability. In particular, keying `discover_routes.fitted` only by standalone bytes is unsafe as a general rule. In `g2identity`, identical bytes under names a and b each win uniquely at 2,419 when a second block uses that name, in both modes. All 454 emitted Grade 4 entries at each horizon are distinct by entry and ordered module/contract identities. This test concerns emitted routes only.
2. **Readiness fixed point.** Grant every still possible invoked full and union its intervals. In the first selected stage containing a record, no earlier local stage can cover it. If even familiarity on every remaining tick exceeds $H$, reject its schedule. For a head owned by one block the schedule fixes all its local records. Visit projected scopes in increasing size. Grant every reachable strict subscope, covering its members and granting practice for every key observed there, even without a witness. Mark a scope reachable if all members pass this optimistic test. Require full reachable. Every actual local donor uses a strict subset, so induction includes every feasible scope. Repeat after head support changes. This proof tolerates shared callees and cycles. It preserves every feasible DAG in both modes.
3. **Contextual dominance.** For substitution $a\to b$ in a block require a lift for every legal outside choice. Check link legality, contracts, dependencies, conflicts, section counts, footprints and union bits with that outside atom set $X$. The bit difference is $w(B\setminus X)-w(A\setminus X)$. Require a bijection on active stages preserving own obligations and all external incidence, with corresponding references, assessments and loads for **every** held set, including withholding. Equal donor-mask histograms after transport suffice. Require componentwise nonincrease of union bits, section costs and every per-prompt resource including paper and ticks. Transport the order through the bijection. Every readiness, marginal and faithful test then agrees. A strict objective improvement in every context excludes an optimum. For equality retain all reverse lifts. Lower loads alone can destroy strict help or create a native bypass. Without a certificate retain the rival.
4. For fixed prices and a certified incumbent $U$, a proved conditional master bound **strictly above** $U$ excludes a switch from all optima. This is a search cut only. It need not preserve a Pareto frontier at other prices. To compute support in bulk impose the relaxed price at most $U$ on the initial master, maximize the number of unseen switches selected, mark them seen and repeat until the proved maximum is zero. An unseen switch then has no competitive extension. Use a fresh model without tuple-closure clauses.

There is no universal six-rival bound. Give each of $k$ alternatives a different reusable module and a second block whose choices can each share exactly one of them. With symmetric prices and equal cold costs every matched pair can be optimal. Even a tiny private wrapper saving can be outweighed by sharing. A cutoff by standalone rank would change the problem. In `g2sharing` two tags each admit 46 constant witnesses with different literals. The oracle finds exactly 46 matched minima at 2,419 in each mode. When the second tag offers only two, `g2support` reduces the first block from 46 to two in under 0.020 s per mode, agreeing with both oracle supports.

## 3. Presence tables and exact closure

Use A3's installation constraints and integer scaling. On an acyclic potential invocation graph let $S$ be the **entire** active record set of head $v$ across its owning blocks. Let $M$ be the present incoming full heads, including nested invocations. For the relaxation, one representative record per offered foreign head suffices to enable its full. Never grant a foreign proper here. Every tick it could help lies in a call covered by its full. The residual search uses the actual records.

Write $I$ for deployment plus $\kappa$ times installed bits, $\lambda$ for assessment weight, $\beta$ for strict-pair weight, $R_s$ for the largest member reference and $N_s$ for maximum acquisition load. For each nonempty $S$ form the active proper representatives ordered by size then ID. For prefix mask $E$ and next stage $s$ compute

$$
 f_s(E,M)=\lambda+\rho R_s+
 \min_{B\subseteq M,\ N_s(E\cup B)\le H}
 [p(N_s(E\cup B))+\beta|B|],\qquad p(x)=x+\gamma[x-c]_+.
$$

Try full as the terminal step at every prefix. Otherwise append a later proper $s$, adding $f_s+\beta$ and setting its bit. In faithful mode stop appending when full is ready with $E\cup M$. Minimize over paths, with empty minimum infinite and inactive price zero. Cache mask evaluations on their actual donor support. A3's free-foreign list bound can prune this search. Equivalently use a min-heap by accumulated cost. Stop when its minimum plus the fixed full charge cannot improve the best completion. First grant $M$ and scan all propers in order, accumulating every ready one. If full still fails, no feasible prefix exists by antitonicity. Compute the subset minimum recursively by comparing the entire offered mask to each one-bit restriction. If even the entire mask fails, all its subsets fail. This computes the pair-priced G1 §4 minimum $d_v$, since for a fixed list the choices of $B$ are independent.

For fixed $M$ and next index, merge local prefixes with identical unions of held strict-subscope records **for each remaining target**, full included. The union determines local coverage by membership and key availability by union of source keys. Appending the same proper updates equal unions equally. Keep the least accumulated price for the relaxation only. In CP-SAT strengthen any implications $x_i\Rightarrow z$ from mutually exclusive switches of a block by $\sum_i x_i\le z$.

**Lower bound.** In any legal design strict covers follow a call or a strict local subset, hence the chosen sort is a linear extension. Granting all earlier local stages and replacing contributing foreign predecessors by their full heads weakly reduces load. Each distinct foreign head used costs at least one pair into that target. Each selected proper also forces its own pair into full. These pairs are disjoint. In faithful mode all upstream stages and the local prefix can be held first, so an affordable full would bypass a subsequent proper. Therefore $I+\sum_v d_v\le J$ in either mode.

* Enumerate distinct unions of local records contributed by owning blocks. Fold constant presence bits. For small tables use one Boolean per finite row, exactly one row, and equate each input bit to the sum of rows carrying it. Include inactivity and link the head-live bit. Charge row price linearly. Thus $2^{42}$ upstream assignments can use 64 masks per local signature. The prototype switches to lazy refinement above eight variable inputs or 1,024 signature-mask pairs. These thresholds affect work only.
* For large tables initially charge zero. At a proved master minimum, for each unseen active state reify the conjunction fixing its local activity and presence bits, including absences. Forbid an infinite row or add its price times that literal. Reoptimize. Distinct state literals for the same head are disjoint. The model can underprice only unseen states, so a minimizing tuple with every active price known proves the minimum of the complete relaxation. No supermodularity assumption is needed.
* Seed with low installation or low peak choices and matched callees. Count only a certified complete design. Apply [A3 §§2–4](A3-scalable-apex-cpsat-encoding.md) with actual predecessor ideals, own proper obligations, strict withholding on covers and, for faithfulness, failure at the largest ideal avoiding each cover. The last test is necessary by reachability of that ideal and sufficient by considering the first violating step. Charge actual head cost minus its table price once. Each residual is nonnegative. For cyclic potential graphs use installation alone and general order extension.
* Close a tuple only after exhausting possible improvements, or cut a proved impossible donor-closed cone fixing all relevant choices including inactive inputs. Every iteration refines a finite state or closes a finite region. Stop when the open lower bound reaches the incumbent or the open set is empty. On interruption retain the bound for unfinished work and the certified upper bound separately. To enumerate ties retain equality throughout, including tied sink completions and prefix backpointers. The timed solver returns one optimum. Masks, local signatures, proper lists and residual ideals can all be exponential.

## 4. Measurements

Single wall-clock observations in seconds on this working tree. Temporary scripts use the repository modules in memory. Run from the repository root with

```sh
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src:scripts:/tmp:/tmp/mastery-dag-cpsat-deps
gcc -O3 -shared -fPIC /tmp/g2native.c -o /tmp/libg2native.so
gcc -O3 -shared -fPIC /tmp/g2native2.c -o /tmp/libg2native2.so
for test in g2replaytest g2replaybench g2replaysafety g2replaywitness g2replayprobes g2replayprobeall g2nativetest g2nativetest2 g2prunetest g2sharing g2mastersmall g2gradeoracle g2gradedporacle g2gradecoarseoracle g2forceoracle g2masteraudit g2master72base g2master72 g2decode
do
    /usr/bin/python3 "/tmp/$test.py" || exit 1
done
/usr/bin/python3 /tmp/g2support.py /tmp/g2sharingFalse.proto 2419
/usr/bin/python3 /tmp/g2support.py /tmp/g2sharingTrue.proto 2419
G2DEGREE=-1 /usr/bin/python3 /tmp/g2mastersmall.py
/usr/bin/python3 /tmp/g2grade.py discover
/usr/bin/python3 /tmp/g2replayfull.py
/usr/bin/python3 /tmp/g2identity.py
for n in 100 120
do
    /usr/bin/python3 /tmp/g2gradebuild.py "$n" || exit 1
    /usr/bin/python3 /tmp/g2gradefinal.py "$n" 1900 1901 || exit 1
    /usr/bin/python3 /tmp/g2gradefinal.py "$n" 1700 1701 || exit 1
done
/usr/bin/python3 /tmp/g2nativediff2.py
```

### Replay and witnesses

Seven-tag joint synthesis, CALL/STOP driver, GC disabled during timed comparisons. `g2replayfull` matches the entire entry and dependency modules to the 27-tag library. Times compare production traced capture with compact output, then cold and repeated compact capture, then separate cold and repeated meter-only verification.

| Prompt | Ticks | Paper | Calls | Probes | Production | Capture cold / warm | Verify cold / warm |
|---|---:|---:|---:|---:|---:|---:|---:|
| divisors(100) | 90,799 | 2,686 | 860 | 2,892 | 0.539 | 0.189 / 0.008 | 0.060 / 0.003 |
| prime120(113) | 107,000 | 3,040 | 1,000 | 3,459 | 0.552 | 0.198 / 0.011 | 0.081 / 0.003 |
| primes_up_to(100) | 1,963,858 | 66,281 | 20,683 | 58,606 | 11.514 | 7.860 / 0.074 | 1.273 / 0.005 |

Exact equality checks covered compact replay including submission, root and ordered probes, every key in order, all measures, probe indices and every invocation tuple. Exact meter limits passed and either limit one short failed. The 246, 301 and 425 key witness maps agreed with production. All had witnesses on the first MISS. For the longest record the reversible pass took 1.016 s versus 17.510 s for production with a full trace already available. The safety run exercised the call suite, both snapshot counterexamples, a repeated site reading a relabeled child through the same handle and the same probe consumed versus ignored. Full trace requests still use production C2.

### High fan-in and oracle checks

`g2master72base` and `g2master72` execute the same fixture prefix from `revbound.py`, with its explicit controllers and independent interval evidence. This is a synthetic scheduling benchmark, separate from synthesis. Both use one CP-SAT worker and exclude fixture construction. The 810 records yield 76 labels and 27 heads.

| Compulsory, H=210 | Compile | Search | Wall | With replay | Variables / constraints | Proved interval |
|---|---:|---:|---:|---:|---:|---:|
| Working-tree master, 60 s search limit | 0.595 | 60.115 | 60.711 | 60.935 | 4,747 / 14,313 | [99,998.1, 140,207.5] |
| Presence tables, no fixture cuts | 0.774 | 2.435 | 3.210 | 3.337 | 3,089 / 761 | [126,258.7, 126,258.7] |

The winner has 25,760 bits, 27 stages and 63 strict pairs. All 432 relocated submissions and site sequences passed. A separate binary decode and replay run (`g2decode`) confirmed the optimum in 4.966 s including replay. Use the working-tree dispatcher (READ, 72 EQ, FAIL, 72 JUMP) for reproduction. The published G1 total uses a different cost basis. The difference reconciles as $2(28064-25760)+432+27.9=5067.9$.

Independent subset enumeration checked 2,304 upstream rows and 576 composite masks per mode. The four small fixture families gave 14 `brute_force` comparisons per run including both modes, cyclic donors, infeasibility and large coefficients. Eager, forced-lazy and segmented grading passed. Examples include 469 / 486 on nonlocal competition and 4,770 / infeasible on the diamond. `g2prunetest` separately checked minimum values and minimizing schedules on eight Add cases.

### Grade 4 integration

Use `run_apex_grade4_31` workloads, evidence and normal exposure, 31 families, 27 paid tags, Balanced at 190 and Scaffolding at 170, both at each horizon. The executable checker is the authority for the experiment. The native witness pass (`g2native`, then `g2native2` with BFS submission comparison) runs the predecoded C2 operations with independent suffix stores, the same clock and a single forced MISS. It supplies only positive witnesses. Any unresolved key required for a price goes through production checking. On the three samples the second pass reproduced all 972 entries, including 425 in 0.064 s. On one short probing prompt per applicable first route, 22 records, it supplied 87 positives. Production completed the maps to 91 positives out of 95, with exact dictionary equality (`g2nativediff2`).

For a record bracket the cost between granting every potentially practiced probe key and granting none, with step keys exact. Resolve candidates in descending upper bound until no pending upper bound beats the established maximum. A lower bound above the ceiling proves failure immediately. Certification separately sweeps invocation endpoints over ordered raw keys. Winning policies go through binary decode, relocation and the full production trace checker on all prompts.

* Joint N=100 discovery took 141.587 s. Streaming began at the first Divisors candidate and applied thereafter. Extending the library to N=120 took another 8.341 s. The audit's 2,051.8 s stamp is cumulative progress at a Prime candidate, so it cannot serve as a matched time for 36 Primes Up To checks.
* Of 454 certified alternatives, five violated the installed entry storage limit, including four of the 46 Improper To Mixed candidates. N=100 capture took 81.701 s with seven workers. The changed N=120 block took 49.307 s, reusing equal prompt blocks and checking image identity. Capture jobs overlapped. The resulting 449 schedules have 8,313 / 8,633 records and 3,912 / 3,934 labels respectively.
* The readiness fixed point at 190 leaves 420 schedules, 7,011 / 7,171 records and 3,509 / 3,523 labels. This is also safe at 170 with the same familiarity. Loading, relinking, pruning and freezing took 49.885 / 66.380 s, including 30.270 / 42.120 s of pruning. Improper To Mixed still has 42 alternatives. **Conditional optimization** accounts for the large reduction below.

The first search has a 60 s search budget excluding compilation. Certification can overrun it. For the following second pass, restrict the initial master to switches supported at or below the verified first upper bound. Either maximize unseen count as in §2 or repeatedly minimize price subject to using at least one unseen switch. Stop on infeasibility or a proved minimum above the cutoff. Each iteration accounts for every switch in the decoded tuple. Restrict the original choices by key and run the exact solver again. References have zero weight in these runs. If the restricted optimum is at most the cutoff, it is the original optimum since every competitive tuple survived.

| N, H=190 | Mode | First solve (compile included) | First lower bound | Support time | Schedules / labels | Second solve¹ | Proved optimum |
|---|---|---:|---:|---:|---:|---:|---:|
| 100 | Compulsory | 174.478 | 1458943273/2160 | 6.492 | 33 / 243 | 9.733 | 1459098793/2160 |
| 100 | Faithful | 175.666 | 1467110233/2160 | 85.999 | 84 / 533 | 64.074 | 293571821/432 |
| 120 | Compulsory | 129.397 | 10298912287/15120 | 6.921 | 33 / 246 | 8.149 | 10299784207/15120 |
| 120 | Faithful | 135.481 | 10355872687/15120 | 179.572 | 84 / 536 | 58.772 | 10361106391/15120 |

¹ Second solve sums measured compilation and search, excluding reload and verification. Independent full checks after the first / second solve took 34.748 / 37.591, 39.683 / 37.240, 32.116 / 33.314 and 34.739 / 26.989 s in table order. The largest surviving block has three choices in compulsory mode and ten in faithful mode. These are upper bounds on optimal support.

**H=170.** Compulsory lists can be much longer. For more than 18 proper representatives the first compulsory pass uses a cheaper proved lower bound in place of the exact local minimum. At depth zero grant all incoming fulls. At each depth try finishing with full and grant *all* currently affordable propers for the next depth, adding the cheapest affordable proper charge plus one own pair. Include already granted propers in that minimum. Stop at a fixed point. By induction every actual prefix at that depth is contained in the grant and its cumulative price dominates the charge. Further depth at a fixed point cannot improve the relaxed finish. Exact order extension must still pay the full residual. Forcing this relaxation even on small heads passed all 14 oracle comparisons (`g2forceoracle`).

| N | Mode | First solve | First lower bound | Verified upper bound | (U−L)/U rounded up |
|---|---|---:|---:|---:|---:|
| 100 | Compulsory | 153.691 | 1038812713/1080 | 207893093/216 | 0.063% |
| 100 | Faithful | 292.794 | 1045262473/1080 | 1048007293/1080 | 0.262% |
| 120 | Compulsory | 165.405 | 1467514883/1512 | 7402610827/7560 | 0.879% |
| 120 | Faithful | 139.846 | 7383335851/7560 | 7402610827/7560 | 0.261% |

Both first compulsory solves returned UNKNOWN. Faithful incumbents passed full checks in 163.525 and 68.490 s and are also compulsory witnesses. At N=100 faithful support took 121.324 s and left 122 schedules and 887 labels. Another 197.605 s of compilation and search raised the lower bound to 1045263073/1080 with the same incumbent (56.585 s replay). This remains an open interval.

For N=100 compulsory, fix one minimizing initial master tuple and start exact residual enumeration with excess band zero, widening to 2 then doubling. This gave the table incumbent after 4.234 s compilation and 38.630 s search, with 50.484 s full replay. A bound for this tuple alone would be invalid globally. The same strategy at N=120 gave a weaker incumbent than faithful search.

**Reproducing the second passes.** In the same shell use the verified upper bounds as exact rationals. The first runs used forked workers. `g2gradefinal` runs the latest variant. Earlier N=100 runs at 190 and faithful 170 used unmerged prefixes and the earlier native witness path. Later runs also grouped switch implications and limited presolve. Timing includes contention from concurrent experiments within each measured phase. Phase times exclude waiting for the replay lock.

```sh
second_pass() {
    /usr/bin/python3 "/tmp/$4.py" "/tmp/g2grade$1-$2-$3.proto" "$5" &&
    /usr/bin/python3 "/tmp/$6.py" "$1" "$2" "$3"
}
second_pass 100 190 0 g2filter 1459098793/2160 g2close
second_pass 100 190 1 g2bulk 293571821/432 g2close
second_pass 120 190 0 g2filter 10299784207/15120 g2fastclose
second_pass 120 190 1 g2filter 10361106391/15120 g2fastclose
second_pass 100 170 1 g2bulk 1048007293/1080 g2fastclose
for n in 100 120
do
    /usr/bin/python3 /tmp/g2initial.py "/tmp/g2grade$n-170-0.proto" &&
    /usr/bin/python3 /tmp/g2first.py "$n" 170 0
done
```

**Verdict.** The 72-block solve meets the seconds target. Grade 4 still takes minutes, including expensive independent replay. At 170 neither mode has an optimality proof. The archived Grade 4 run supplied no matched completed baseline for an end-to-end speedup ratio. A separate realistic 70–80-block curriculum remains untested. The 72-block fixture measures the master on supplied evidence and cannot establish that broader result.
