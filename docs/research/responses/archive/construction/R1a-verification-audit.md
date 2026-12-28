# R1a Revision 5 production verification audit

> **Archived.** This comes from the earlier attempt to generate mastery DAGs automatically, whose code has been removed. The project now compares supplied DAGs. Status labels below are as originally written, and results hold only under their stated hypotheses.

**Draft verification at specification commit `c9993d7`.** Production Sleep matched all three worked examples at hash seeds 42 and 17. Before bucketing, Sleep checks that every external handle port traces through follows to a prompt field root, including handles used only in terms or imported literals. A handle produced inside the site's primitive expansion, including inside a child call, is internal. [R1a Revision 5, §§1–2.2 and §5](R1a-derived-skills-and-coupled-library-learning.md)

## Worked corpora

The affected-work columns isolate the regions priced in §5. The last column reports the entire corpus after refactoring and inlining.

| Corpus | Raw affected work | First accepted pack | Next accepted pack | Final corpus $J$ |
|---|---:|---|---|---:|
| Decimal, `47+58`, `36+85`, `999+1` | 70 | Four 11-action regroupings, $91/2$ | Two 24-action wrappers with $S\to T$, $594/16$ | $3939/16$ |
| Words, `aA`, `baA`, `aAb` | 102 | Three 34-action cancellations, $325/8$ | — | $493/8$ |
| Geometry, I.1 and two independent transfers | 58 | Three 12-action I.1 proofs, $161/4$ | Two 23-action proofs with $\mathrm{I.1}\to T$, $33$ | $33$ |

**Decimal.** The descending policy finds the same observed vector $(2,1)$ in the left branches of $A$ and $u$. It appends two unit summands to the shared slot for $A$ and five for $u$. Rigid replay and every concrete expansion pass. $T$ has four slots, and its low-sum guard fails at the two standalone $S$ occurrences. Those calls cost 35 ticks each. The two $T$ calls and the written $S$ reserve inside $T$ cost 36 ticks each. This gives $26+(2\cdot35+3\cdot36)/16=594/16$. The verifier separately replays and prices the five-slot outer lift at $601/16$ and the flat $S,R$ cover at $635/16$. The full corpus starts with 226 additional raw actions. Its six final definitions have expanded sizes $(11,24,8,11,3,5)$ and edges $0\to1$, $2\to3$ and $4\to5$ in creation order.

**Words.** The skill has one handle port and four external probes. The tail stays opaque. The worked score is $35+3(30/16)=325/8$. The full corpus includes 21 raw actions for the `baA` wrapper and answer-format evidence. The final library has no edges.

**Geometry.** Both skills have two point ports and one apartness import. Both guards pass on the unordered point pair at every call prefix, giving four written references at 32 ticks each. The child passes the same joint witness $C$ and its incidence facts into the transfer. The worked traces use name-token goal receipts as explicit answer sinks. The verifier checks those receipts against the actual emitted names and separately replays the handle-based R0 requests with their spelling equations.

## Full-corpus measurements

All costs in this table are in ticks, with 16 ticks per unit of $J$. Sites and packs are totals across mining rounds. The timing covers production Sleep from fresh corpus replay through verification of the expanded certificates. Peak memory counts Python allocations tracked by `tracemalloc` during Sleep.

| Corpus | Raw actions by run | Raw to accepted costs | Final setup + replay | Unfolded calls | Sites / packs | Lifts tried / rejected / plans checked | Sleep seconds, 42 / 17 | Peak traced bytes, 42 / 17 |
|---|---|---|---|---:|---:|---:|---:|---:|
| Decimal | 109, 107, 80 | 4,736 → 4,344 → 4,210 → 4,009 → 3,998 → 3,954 → 3,939 | 850 + 3,089 | 22 | 9,600 / 2,607 | 98 / 12 / 71 | 20.029956 / 19.547792 | 2,884,391 / 2,883,886 |
| Words | 35, 51, 37 | 1,968 → 986 | 560 + 426 | 3 | 1,223 / 1,345 | 6 / 0 / 3 | 0.686844 / 0.657458 | 995,016 / 995,176 |
| Geometry | 12, 23, 23 | 928 → 644 → 528 | 432 + 96 | 5 | 609 / 521 | 4 / 0 / 2 | 0.290771 / 0.275150 | 790,336 / 790,204 |

After the two worked Decimal packs, Sleep accepted four outer-first packs with $(q,m,p,g)$ equal to $(4,8,2,0)$, $(3,11,2,0)$, $(6,3,3,2)$ and $(3,5,4,2)$.

## Checks and scope

- Fresh R0 stores check every worked input and expanded run. The verifier independently re-expands each definition at every concrete call prefix and checks primitive actions, outputs, receipt wiring and bound resources.
- The verifier recomputes each call price and every maximum written-reference reserve. It checks at least two written references per definition, strict residual savings at every direct edge on its own unfolding contexts, and the absence of an improving single written-call inline.
- A focused mining check rejected external formed handles used only in a term or imported literal and rejected the followed descendant of a formed root. It admitted a prompt grandchild and a site with a formation inside a child call.
- Hash seeds 42 and 17 produce identical plans, ordered acceptance histories, certificates and exact prices. [Worked-corpus verifier](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/1067559a290dbde0dbaf79bdb3423b97c7774261/scripts/verify_r1a.py)
- The search certifies feasible compression and a local inlining minimum at the declared prices. Wake training and held-out evaluation use separate corpora. [R1b Rev 7 Wake + R1a Rev 5 Sleep](R1b-empirical-report.md)

## Reproduction

```sh
PYTHONDONTWRITEBYTECODE=1 python scripts/verify_r1a.py
for seed in 42 17; do
  PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED="$seed" PYTHONPATH=scripts python - <<'PY'
import verify_r1a as checks
from mastery_dag.r01 import sleep as production

sleep = production.sleep

def measured_sleep(corpus):
    result = sleep(corpus, memory=True)
    assert result.j == expected_ticks
    print(name, result.raw_j, result.j, result.setup, result.replay,
          result.counts, result.seconds, result.peak_bytes)
    return result

production.sleep = measured_sleep
for name, expected_ticks in (("decimal", 3939), ("words", 986), ("geometry", 528)):
    corpus, marks = getattr(checks, name + "_corpus")()
    assert checks.check_worked(name, corpus, marks)
PY
done
```
