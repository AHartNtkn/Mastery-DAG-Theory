# Improve an existing mastery DAG

| Branch goal | What success looks like |
| --- | --- |
| Develop domain-independent mathematical criteria for judging proposed changes to a mastery DAG. | Given the same tasks and starting preparation, explain what a change makes easier, what it costs, what it puts out of reach, and whether the evidence warrants calling it an improvement. |
| Use those criteria to improve real curricula. | Compare a credible starting curriculum with a hand-crafted or automated revision under the same computational model. Verify the methods on their declared domains, demonstrate a genuine gain and expose trade-offs. Full automation and global optimization are optional. |
| Make the judgment trustworthy. | Formalize the mathematics in Lean. Prove which changes cannot game the criteria, exhibit failures where guarantees break down, and test the same principles across subjects. |

## Open issues and remaining work

Keep unresolved objections visible while investigating how to judge improvements to a supplied mastery DAG. Before committing to a definition in Lean, check what it means, what choices it locks in, and how it handles the known counterexamples. Explore alternatives and do original research wherever the definition is uncertain. Once the definitions are sound enough to use, develop the proofs directly in Lean.

## Current position

| Item | Record |
| --- | --- |
| Branch | `explore/dag-improvement` at 5b1a55a when inventoried. The [revert][revert] stands. Task, Gaming and Decomposition are exploratory examples only. |
| Current work | Paused. The inventory below includes open definitions, proof obligations, counterexamples and validation work. No comparison criterion has been adopted. |
| Proposed first decision · J1 | What outcome would justify calling one supplied DAG better when the graphs have different skills? The answer must distinguish joint preparation from separate success, expose lost access and survive cosmetic edits. |
| Why this comes first | The judgment determines what a model of mastery must measure. The capability frontier is a proposal. A counterexample ruling it out would be useful progress. Original arguments and rival approaches are welcome. |
| Scope · O1 | The [charter][charter] still asks for a general optimal construction. The [agenda][agenda] and [README][readme] describe different earlier priorities. This branch studies improvement of supplied candidates. A local win cannot discharge the charter. The lead owns changes of goal. |
| Responsibility | The orchestrator maintains this record and challenges conclusions. A researcher investigates one decision at a time and may challenge the framing. A fresh reviewer tries to break proposed definitions. The lead owns priority decisions. |
| Continuity | Give each new objection an ID when it arises. Before switching questions, record what changed, the strongest remaining objection and the next decision it blocks. Close or supersede a row only with a linked reason and scope. Reopen it if a premise changes. |
| Definition review | Record the intended distinction, rival choices with different consequences, strongest known failure case and unresolved assumptions. Hold only work that depends on an uncertain choice. Existing files confer no authority. |
| Proof work | Record the statement, dependencies and Lean result or remaining obstacle. An unproved claim can enter proof work once its definitions are understood. If a counterexample exposes a bad definition, reopen that decision. |
| Scope of IDs | IDs below belong to this branch register. Source links use the original research titles. |

## What the comparison must preserve

| ID | Status and concern | What would resolve it |
| --- | --- | --- |
| J1 | Proposed first question. Comparing named nodes excludes rival decompositions. | Specify what an external observer must be able to do at a given preparation budget. Compare genuinely different DAGs for the same tasks. State when the judgment ties or abstains. |
| J2 | Open. Individual task frontiers can hide incompatible preparations. | Test a single preparation for a bundle against separate preparations for each task. Check whether progress toward one goal prevents a later extension. |
| J3 | Open. A cheaper course can delay the first useful capability or exclude experienced learners. | Track access to individual goals, joint goals and continuations from the same starting resources. Charge for assumed background. |
| J4 | Open. Peak difficulty, total work, breadth, space, early access, flexibility and speed can conflict. | Justify trade-offs. Distinguish dominance, incomparability and a preference conditional on prices or usage. Retain reversals as evidence. |
| J5 | Open. A safe judge can tie everything. | Specify intended improvement independently of the score. Establish soundness and useful strict decisions, or identify missing observations that force abstention. [Hidden drills][gaming] covers one toy setting. |

## Task correctness and computation

| ID | Status and concern | What would resolve it |
| --- | --- | --- |
| T1 | Direction fixed. Task meaning independent of DAG, model and author. | State the valid domain, permissible answers, existence requirements and observations. Include multiple answers, proof or construction tasks and partial heuristics. |
| T2 | Open. Success implies acceptance even for a method that never succeeds. See X1. | Establish termination and correctness of the actual method for every valid input before it competes. Cover every permitted intermediate result in composition. Connect any abstract proof to the method judged. |
| T3 | Open. A lossless prompt can contain the solution. A decoder can compute it. | Fix external access for both candidates. Account for internal conversions and tools. Test omitted inputs, leaked answers, scratch visibility and write order. Distinguish preservation of meaning from preservation of effort. |
| T4 | Direction fixed. Authors can supply methods. The judge must be domain agnostic. | Check invariance to author and subject relabeling. Reject answers smuggled into primitives, parameters, transfer rules or the workload. Use a second subject as a diagnostic. |
| C1 | Open specification. Computation has to be fixed even without cognitive claims. | State admissible computations, costs, storage, information and how mastery changes work. Separate general hypotheses from particular machines and empirical claims. |
| C2 | Prior distinction, scope open. Prompted performance differs from independent solving. | Account for recognition, search, coordination and tools. Exclude free input-specific choice of an answer. State when a uniform method or adaptive strategy is allowed. |

## Mastery, decomposition and prerequisites

| ID | Status and concern | What would resolve it |
| --- | --- | --- |
| M1 | Open definition. Whole programs can become unit-cost shortcuts by declaration. | Identify what becomes automatic, what remains deliberate and which recognition, communication and coordination costs survive. Test a wrapper around an arbitrary computation and a table memorizing an entire finite task. |
| M2 | Open definition. Identical output can hide different procedures. Syntax can split equivalent variants. | Determine what makes a method the same for transfer. Try renaming, inlining, reordering, specialized variants, altered resource demands and multiple representations. See [G4][g4]. |
| M3 | Open definition. Structural familiarity need not include unfamiliar facts. | Distinguish procedures from facts, repeated exposure from meaningful variation, and overlapping or duplicate suppliers from independent contributions. Test credit for irrelevant operations and changes to unrelated parts of an exercise. |
| M4 | Open definition. Prompted difficulty, execution time and acquisition burden can disagree. | Specify the investment being compared without requiring an account of human learning. Separate new material from repetition without making brute force free. Test progressive stages, repeated loops and an unmanageable first step. See [G5][g5]. |
| M5 | Open definition. A fee per label rewards fake merges. Convex load rewards fake splits. | Identify genuine changes to preparation independently of headings. Test a useful one-off split, repeated use, disjoint routes, no reuse, cosmetic refactoring and endless subdivision. See X3. |
| P1 | Open definition. Calling, helping and being required for readiness differ. | Distinguish deliberate use, reduction of work and necessity under a readiness bound. Compare withdrawal within a method to replacing the method entirely. Test manufactured detours, access delays and savings away from the peak. |
| P2 | Prior boundary. Compulsory edges cannot express two incomparable sufficient preparations. | Identify when joint prerequisites suffice, what alternatives or stages must be represented and when no first step is possible. Preserve attainable states and next choices. See [orders][orders] and [extensions][extensions]. |
| P3 | Open definition. Mastery may help a prompted action while increasing search costs. | State which benefits are optional, which impose interference and whether history matters beyond the mastered set. Do not assume monotonicity, additive savings or diminishing returns without the relevant hypotheses. |

## Proof questions · no theorem here is assumed

| ID | Depends on | Intended Lean result or useful obstruction |
| --- | --- | --- |
| R1 | T1–T3, C1 | Establish correctness across representations and composition under explicit contracts. Refute the always-failing and constant-answer candidates for the intended tasks. |
| R2 | M1–M3, T4, C1–C2 | Establish that pure naming, unmastered abstraction, aliases and cosmetic duplication cannot purchase savings. Identify what real changes would invalidate invariance. |
| R3 | M4–M5, J2–J4 | Characterize break-even decomposition including all preparation, downstream savings and access changes. Exhibit wins and losses. Establish a bound on profitable subdivision or a counterexample. |
| R4 | P1–P3 | For finite compulsory orders, formalize reachability of exactly the downward-closed sets and recovery of prerequisites and next choices from reachable states. Characterize when useful preparation is compulsory, when the graph preserves readiness and when adding mastery is monotone. Test redundant transitive edges, alternative routes, cycles and artificial dependencies. |
| R5 | J1–J5, T2, C1–C2, M1 | Under independently specified goals, prove that a strict improvement cannot arise solely from gaming the measurement. Seek limits if two observationally identical candidates have different real burdens. |
| R6 | R5, P3 | Certify individual improvements by bounds or local comparison without global synthesis. Identify when shared skills, cue competition, cross-subject transfer or distant descendants require wider recomputation. Overlapping bounds alone do not decide. |

## Counterexamples and validation evidence

| ID | Evidence to retain | Question it tests |
| --- | --- | --- |
| X1 | [Reverted example][witness], audited before the revert. On the same six sheets at the active prices, the original scored 263, a direct solution 210, and writing two ones unconditionally 160. The two GV examples were 010 and 101. Across the eight binary triples the methods passed 8, 8 and 2 respectively. The declared input type also allowed (2,0,0), where the original failed. | T1–T2, P1. The shortcut replaced GV only. The direct method wrote one row farther down without copying first. These were audit variants, not part of the committed witness. Preserve the counterexample without restoring the port. |
| X2 | [Order comparison][edit]. A direct edge changed the peak from 151/8 to 169/16. Default cost rose from 262 to 263. At the witness prices it fell from 2099/2 to 263. [Withholding two demonstrations][witness] raised the prepared peak to 197/16 while cutting the execution bill. | J4, M3, P1. Equal comfort and hard limits erase all excess-load savings for feasible orders. Do not compare totals across different exercise sets as evidence of improvement. |
| X3 | [Split examples][split]. Squaring loads with unit fees rewards changing 4 to 2+2, dropping cost from 17 to 10. Linear cost with positive fees rewards hiding two lessons under one name. | M4–M5. A bound on the number of labels does not imply good granularity. |
| X4 | [G4][g4] found seven of nine isolates lacked a compositional alternative. [G5][g5] reports 57 and 107 stages for the same implementations. [I11][i11] reports better unseen answers through sharing without a teaching edge. | M2, M4, P1. Separate missing alternatives, poor pricing and beneficial sharing. These reports use different setups. |
| X5 | [Earlier limits][limits]. A faithful encoding can hide arbitrarily difficult recognition. Pairwise overlap among permitted answers need not supply one common answer for a collapsed class. | T3. Check both computational burden and information loss. |
| X6 | Open validation risk. Joint runs restricted to standalone successes can discard exactly the tasks that need sharing. Changing repetition, case mix or prior knowledge can reverse a ranking. | J3–J5. Keep intended targets and exclusions visible, hold comparisons fixed, and separate evaluation examples from correctness. Use fresh cases for generalization after inspecting prior tests. |
| X7 | Deferred validation. Compare a credible human curriculum with a concrete edit, such as teaching the column step separately in addition. Include carry chains, unequal lengths and a non-arithmetic control. | M4–M5, T4. Compare the same method inlined, factored and taught separately. Include a different correct method. Record where a curriculum judgment and the model disagree. |

## Prior work and boundaries

| Material | Disposition |
| --- | --- |
| [Prior milestones M1–M3][moves], [prior milestones M4–M5][unified] | Reuse prompted versus independent work, preparation, frontier and separability results within their hypotheses. Authored methods are legitimate candidates. They cannot establish automatic derivation from a bare theory. |
| [I9][i9], [I11][i11] | Sources of counterexamples and ideas about transfer and alternatives. The Python implementation is not a specification. No port. Automated proposal generation, scaling and global search are deferred. |
| [Task][task], [Gaming][gaming], [Decomposition][split] | Earlier isolated drafts. No assumption that their definitions survive. Their proofs do not certify a curriculum. |
| [Original comparison][edit], [judgment notes][note] | Explorations. Preserve why scores reversed and the scope of the negative examples. No price law or capability frontier has been selected. |

[revert]: https://github.com/AHartNtkn/Mastery-DAG-Theory/commit/5b1a55a
[witness]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/0e5a02b864ba75718f313394e6aa66e5db04d416/src/lean/WitnessG.lean
[charter]: docs/research/charter.md
[agenda]: docs/research/questions.md
[readme]: README.md
[gaming]: src/lean/Gaming.lean
[task]: src/lean/Task.lean
[split]: src/lean/Decomposition.lean
[g4]: docs/research/responses/G4-reuse-duplication-and-identity.md
[g5]: docs/research/responses/G5-acquisition-load-and-granularity.md
[orders]: docs/research/results/preservation-and-prerequisites.md
[extensions]: docs/research/results/progressive-and-cross-representation-extensions.md
[limits]: docs/research/results/modeling-boundaries.md
[moves]: docs/research/results/representational-move-slice.md
[unified]: docs/research/results/unified-completion-theorem.md
[i9]: docs/research/responses/I9-generalizing-rules-and-compositional-paper-skills.md
[i11]: docs/research/responses/I11-general-sparse-and-compositional-synthesis.md
[edit]: docs/research/responses/dag-improvement.md
[note]: docs/research/responses/task-judgment.md
