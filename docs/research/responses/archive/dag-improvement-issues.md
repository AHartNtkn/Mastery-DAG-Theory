# Judging mastery DAG improvements · Historical draft issue register

> **Archived.** The rows marked settled describe `Comparison.lean` and `Computation.lean`, which have been removed, and a larger version of `TaskContract.lean`. An open row here is not a task.

Keep unresolved objections visible while investigating how to judge improvements to a supplied mastery DAG. Before committing to a definition in Lean, check what it means, what choices it locks in, and how it handles the known counterexamples. Explore alternatives and do original research wherever the definition is uncertain. Once the definitions are sound enough to use, develop the proofs directly in Lean.

## Position when recorded

| Item | Record |
| --- | --- |
| Branch | Merged into `main` (`329778a`); [charter][charter] updated (`00fa018`) for Lean-formalized mastery DAG improvement judgment. The earlier [revert][revert] stands. `Task`, `Gaming` and `Decomposition` remain standalone exploratory modules until integrated. |
| Work at the time | **J1** ([Comparison.lean][comparison], 80 theorems), **T1–T3** ([TaskContract.lean][taskcontract], 67 theorems), and **C1–C2** ([Computation.lean][computation], 49 theorems, 1,326 declarations audited across all 3 modules under Lean 4.35.0 `-DwarningAsError=true`) are machine-checked (`ACCEPT`). Research at the time: **M1–M3** (automaticity, procedural identity/transfer and practice-earned resources `Earn` plugging into `Computation.Basis.meter` and `Contracts.Interpreter.use`). |
| Settled decision · J1 | Per-view `Selected` readiness with peak-bounded reachability `Reach_e^b`, cumulative `K = (p, l, u, m)` demand-tree delivery, `Dominates` preorder, `Certified` over `Nonempty W`, and `Exposed` as the advice-aware extension (with the dual-track observation boundary). Formalized in [Comparison.lean][comparison] alongside Witness G (+ capstone & interference), skill splitting and disjoint-view controls. |
| Settled decision · T1–T3 | Independent `Task` + frozen `Port`, general `Interpreter` projecting faithfully into `Comparison.Ops.call` (`exact_call` unconditional, preserving off-plan `Reach`), `passNode_total` enforcing full-domain `TotalAt` (refuting `X1`), shared-port `PortDominates`, writable `fibres`, stateful composition (`compose_sound`), 3-branch charged recovery (`recover_sound`), and priced internal conversion (`convert_sound`). Formalized in [TaskContract.lean][taskcontract] alongside all R1 controls. |
| Settled decision · C1–C2 | Frozen shared `Basis` (`mount`, `access`, `exec`, write-only `meter`) separated from per-method `Program` (`entry`, `act`, `upd`), projecting via `toInterpreter` into `Contracts.Interpreter` with `exact_run`, `reprice`, `prefixLaw`, `Public`/`publicTrace`/`publicRun`, `inlineBill`, and mastery-modulated residual floors (`Paid`/`discounted`/`residual`). Formalized in [Computation.lean][computation] alongside Latch, Unary, Lamps and the end-to-end 3-module `Lamps.port_incomparable` witness. |
| Next decision proposed at the time | **M1–M3**: define automaticity, procedural identity/transfer, and practice-earned resources `Earn` plugging into `Computation.Basis.meter` and `Contracts.Interpreter.use` without allowing unit-cost wrapper shortcuts, unpaid memorized tables, or fake duplicate practice credit (`R2`). |
| Scope · O1 | Closed for [charter][charter] (`00fa018`): judging and certifying improvements to supplied mastery DAGs in Lean is now the primary goal, with automation tools as long-term goals. [Agenda][agenda] and [README][readme] still reflect earlier priorities pending paragraph-by-paragraph approval. |
| Responsibility | The orchestrator maintains this record and challenges conclusions. A researcher investigates one decision at a time and may challenge the framing. A fresh reviewer tries to break proposed definitions. The lead owns priority decisions. |
| Continuity | Give each new objection an ID when it arises. Before switching questions, record what changed, the strongest remaining objection and the next decision it blocks. Close or supersede a row only with a linked reason and scope. Reopen it if a premise changes. |
| Definition review | Record the intended distinction, rival choices with different consequences, strongest known failure case and unresolved assumptions. Hold only work that depends on an uncertain choice. Existing files confer no authority. |
| Proof work | Record the statement, dependencies and Lean result or remaining obstacle. An unproved claim can enter proof work once its definitions are understood. If a counterexample exposes a bad definition, reopen that decision. |
| Scope of IDs | IDs below belong to this branch register. Source links use the original research titles. |

## What the comparison must preserve

| ID | Status and concern | What would resolve it |
| --- | --- | --- |
| J1 | **Settled and machine-checked** ([Rev 6][j1], [Comparison.lean][comparison], fresh-audited `ACCEPT`). Compares supplied DAGs by ordinary and peak-qualified delivery of finite external demand trees (`Selected` per-view `Ready` over `Reach_e^b`, cumulative `K=(p,l,u,m)`). | Rejects existential simulation (Empty-DAG dominance), click-count/zero-cost exhaustion (split/smooth/alternative paralysis), global `Reach_e` safety (capstone collapse, baseline empty-DAG veto, advanced-extension poisoning), and `∃ μ` minimal-sublist closure (accelerator regressions). Remaining boundary: separating an honors track from an unsafe recommendation requires observing `Show` (`Exposed`); cosmetic grouping across boundaries requires M4–M5 boundary recovery. Lean 4.35.0 verifies 80 theorems including cost algebra, view factorization, play-prefix reachability, empty-DAG baseline, bijection invariance, `sharp_limit`, Witness G (+ capstone/interference), skill splitting and disjoint-view controls. |
| J2 | Open. Individual task frontiers can hide incompatible preparations. | Test a single preparation for a bundle against separate preparations for each task. Check whether progress toward one goal prevents a later extension. |
| J3 | Open. A cheaper course can delay the first useful capability or exclude experienced learners. | Track access to individual goals, joint goals and continuations from the same starting resources. Charge for assumed background. |
| J4 | Open. Peak difficulty, total work, breadth, space, early access, flexibility and speed can conflict. | Justify trade-offs. Distinguish dominance, incomparability and a preference conditional on prices or usage. Retain reversals as evidence. |
| J5 | Open. A safe judge can tie everything. | Specify intended improvement independently of the score. Establish soundness and useful strict decisions, or identify missing observations that force abstention. [Hidden drills][gaming] covers one toy setting. |

## Task correctness and computation

| ID | Status and concern | What would resolve it |
| --- | --- | --- |
| T1 | **Settled and machine-checked** ([Rev 2][t1t3], [TaskContract.lean][taskcontract], fresh-audited `ACCEPT`). Independent `Task` (`I`, `O`, `Nonempty I`, `R`, `∀ i, ∃ o, R i o`) with frozen `Port` (`display`, `readout`). | Interactive/probabilistic extensions remain explicitly outside deterministic J1. |
| T2 | **Settled and machine-checked** ([Rev 2][t1t3], [TaskContract.lean][taskcontract], fresh-audited `ACCEPT`). General `Interpreter` keeps off-plan `Reach` faithful (`exact_call` unconditional) while `passNode_total` enforces full-domain `TotalAt` (refuting `X1`). Includes `compose_sound` and 3-branch `recover_sound` (with stateful decline/accept/reject controls). | Linking abstract `run` to deployed effective code passes to `C1`. |
| T3 | **Settled and machine-checked** ([Rev 2][t1t3], [TaskContract.lean][taskcontract], fresh-audited `ACCEPT`). `PortDominates` statically binds both candidates to one frozen `P : ∀ t, Port (A t)` (blocking unilateral `leak`/decoder cheats); internal conversions priced via `convert_sound`; exact writable `fibres` theorem + bijection sensitivity gap + array-vs-stack strict dominance under one frozen port. | External provenance audit of the frozen port itself remains an explicit experiment obligation. |
| T4 | Direction fixed. Authors can supply methods. The judge must be domain agnostic. | Check invariance to author and subject relabeling. Reject answers smuggled into primitives, parameters, transfer rules or the workload. Use a second subject as a diagnostic. |
| C1 | **Settled and machine-checked** ([Rev 3][c1c2], [Computation.lean][computation], fresh-audited `ACCEPT`). Frozen shared `Basis` (`mount`, `access`, `exec`, write-only `meter`) + per-method `Program` projecting into `Contracts.Interpreter` with `exact_run`, `reprice`, `prefixLaw`, `Public`/`publicTrace`/`publicRun`, `inlineBill`, and `Paid`/`discounted`/`residual` floors. | Effective local rules, control budgets and basis provenance remain explicit experiment obligations. |
| C2 | **Settled and machine-checked** ([Rev 3][c1c2], [Computation.lean][computation], fresh-audited `ACCEPT`). Prompted vs. independent mixed-task solving modeled on the same shared `Basis`, proving exact cue-sensitivity lower bounds (`3` prompted, `5` mixed on unequal lamps), `collapsed` impossibility, optimal worst-case rise `6 → 7`, and same-start end-to-end `Lamps.port_incomparable` at `b = some (q 1)`. | General search/cue-competition acquisition rules pass to `M1–M3` and `P3`. |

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
| R1 | T1–T3, C1 | **Machine-checked** across [TaskContract.lean][taskcontract] and [Computation.lean][computation] (`ACCEPT`): full-domain `passNode_total` refuting always-failing and X1 constant/out-of-domain shortcuts, multi-answer `compose_sound`, 3-branch `recover_sound`, `convert_sound`, writable `fibres`, array-vs-stack `PortStrictDominates`, and trace-derived `Unary`/`Lamps` realizations on frozen `Basis`+`Port`. |
| R2 | M1–M3, T4, C1–C2 | Establish that pure naming, unmastered abstraction, aliases and cosmetic duplication cannot purchase savings. Identify what real changes would invalidate invariance. |
| R3 | M4–M5, J2–J4 | Characterize break-even decomposition including all preparation, downstream savings and access changes. Exhibit wins and losses. Establish a bound on profitable subdivision or a counterexample. |
| R4 | P1–P3 | Characterize when useful preparation is compulsory, when the graph preserves readiness and when adding mastery is monotone. Test redundant transitive edges, alternative routes, cycles and artificial dependencies. |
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
[charter]: ../../charter.md
[agenda]: ../../questions.md
[readme]: ../../../../README.md
[gaming]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Gaming.lean
[task]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Task.lean
[split]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/6664206/src/lean/Decomposition.lean
[comparison]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/8cdca5291e1c2aa3926707b88b75cfb1d3faefa0/src/lean/Comparison.lean
[taskcontract]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/8cdca5291e1c2aa3926707b88b75cfb1d3faefa0/src/lean/TaskContract.lean
[computation]: https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/8cdca5291e1c2aa3926707b88b75cfb1d3faefa0/src/lean/Computation.lean
[g4]: construction/G4-reuse-duplication-and-identity.md
[g5]: construction/G5-acquisition-load-and-granularity.md
[orders]: ../../results/prerequisite-orders.md
[extensions]: construction/results/progressive-and-cross-representation-extensions.md
[limits]: ../../results/modeling-boundaries.md
[moves]: construction/results/representational-move-slice.md
[unified]: construction/results/unified-completion-theorem.md
[i9]: construction/I9-generalizing-rules-and-compositional-paper-skills.md
[i11]: construction/I11-general-sparse-and-compositional-synthesis.md
[edit]: dag-improvement.md
[note]: task-judgment.md
[j1]: J1-cross-dag-comparison-outcome.md
[t1t3]: ../T1-T3-task-contracts-and-interfaces.md
[c1c2]: C1-C2-computation-and-recognition.md
