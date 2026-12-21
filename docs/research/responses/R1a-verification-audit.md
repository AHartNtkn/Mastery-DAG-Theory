# R1a Revision 4 production verification audit

**Draft verification at specification commit `47bda58`.** Production Sleep recovered the worked Decimal and Geometry prerequisite edges and the 34-action Words skill. The Decimal example has a pricing discrepancy. The five-slot nested plan costs exactly $601/16$, and the specified best-lift rule selects a four-slot nested plan at $594/16$. Both beat the flat $S,R$ comparison at $635/16$. [R1a Revision 4, §§2–5](R1a-derived-skills-and-coupled-library-learning.md)

## Worked corpora

The affected-work columns isolate the regions priced in §5. The last column reports the entire corpus after refactoring and inlining.

| Corpus | Raw affected work | First accepted pack | Next accepted pack | Final corpus $J$ |
|---|---:|---|---|---:|
| Decimal, `47+58`, `36+85`, `999+1` | 70 | Four 11-action regroupings, $91/2$ | Two 24-action wrappers with $S\to T$, $594/16$ | $3809/16$ |
| Words, `aA`, `baA`, `aAb` | 102 | Three 34-action cancellations, $325/8$ | — | $493/8$ |
| Geometry, I.1 and two independent transfers | 58 | Three 12-action I.1 proofs, $161/4$ | Two 23-action proofs with $\mathrm{I.1}\to T$, $33$ | $33$ |

**Decimal.** The descending policy finds the same observed vector $(2,1)$ in the left branches of $A$ and $u$. It writes $A=X+2$ and $u=X+5$ using the same slot $X$. Rigid replay and every concrete expansion pass. $T$ has four slots, and its low-sum guard fails at the two standalone $S$ occurrences. Those calls cost 35 ticks each. The two $T$ calls and the written $S$ reserve inside $T$ cost 36 ticks each. This gives $26+(2\cdot35+3\cdot36)/16=594/16$. The verifier separately replays and prices the five-slot outer lift and the flat $S,R$ cover. The full corpus starts with 226 additional raw actions. Its seven final definitions have expanded sizes $(11,24,8,11,3,5,9)$ and edges $0\to1$, $2\to3$ and $4\to5$ in creation order.

**Words.** The skill has one handle port and four external probes. The tail stays opaque. The worked score is $35+3(30/16)=325/8$. The full corpus includes 21 raw actions for the `baA` wrapper and answer-format evidence. The final library has no edges.

**Geometry.** Both skills have two point ports and one apartness import. Both guards pass on the unordered point pair at every call prefix, giving four written references at 32 ticks each. The child passes the same joint witness $C$ and its incidence facts into the transfer. The worked traces use name-token goal receipts as explicit answer sinks. The verifier checks those receipts against the actual emitted names and separately replays the handle-based R0 requests with their spelling equations.

## Checks and scope

- Fresh R0 stores check every worked input and expanded run. The verifier independently re-expands each definition at every concrete call prefix and checks primitive actions, outputs, receipt wiring and bound resources.
- The verifier recomputes each call price and every maximum written-reference reserve. It checks at least two written references per definition, strict residual savings at every direct edge on its own unfolding contexts, and the absence of an improving single written-call inline.
- Hash seeds 42 and 17 produce identical plans, ordered acceptance histories, certificates and exact prices. Run `PYTHONDONTWRITEBYTECODE=1 python scripts/verify_r1a.py`. [Worked-corpus verifier](../../../scripts/verify_r1a.py)
- The search certifies feasible compression and a local inlining minimum at the declared prices. Wake training and held-out evaluation use separate corpora. [R1b Rev 4 Wake + R1a Rev 4 Sleep](R1b-empirical-report.md)
