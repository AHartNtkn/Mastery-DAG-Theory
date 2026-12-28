**Decision T1–T3 research response (Rev 2 — fresh-audited ACCEPT)**

# Which procedure earned this successful call?

> **Standing.** The reasoning here about meaning, observations and access is part of the main account of [who performs the computation](../results/ink-mastery-and-comparison.md#who-performs-the-computation). That account is now part of the comparison, which lets each DAG bring its own notations and layouts and takes no separate reader of answers. The single frozen port that this document requires of both DAGs is too strict, because DAGs for the same task may use different notations. The Lean definitions discussed here have since been removed or cut down, so check a claim about them against [InkDAG.lean](../../../src/lean/InkDAG.lean) and [TaskContract.lean](../../../src/lean/TaskContract.lean).

## 1. Intended distinctions

**T1 fixes the promise.** For each public tag, specify the valid instances and what counts as a satisfactory response. **T2 binds the promise to execution.** At every prescribed post-study state, the very procedure whose effects and bill enter the comparison must terminate successfully on every valid instance. **T3 fixes the exchange with the outside world.** Candidates may change how they work between receiving the prompt and submitting the response. Charge the whole interval.

In this deterministic, single-submission experiment, **one licensed success can change what is reachable. A prescribed demonstration must work on every valid input.** Both judgments use the same interpreter. As in [J1 §2](J1-cross-dag-comparison-outcome.md), a partial method can affect readiness through its off-plan successes.

## 2. Consequential alternatives

| Choice | Separating observation | Decision |
|---|---|---|
| Require correctness whenever a result occurs | Divergence on every input satisfies the implication. | Require a finite accepting return for each input. |
| Pick a method after seeing the instance | Two constant writers cover the identity task on bits jointly. Neither solves it. | Prescribe one procedure per offered tag before the instance. Charge any dispatch inside it. |
| Require a canonical answer, or link contracts through one convenient witness | Either Spanish morning greeting suffices. Only one works with a plural-only consumer. | Allow either answer. Prove universal compatibility at the guarantee actually exported. |
| Permit any faithful external notation | A lossless pair can include the solution. Even bijections can change optimal work. | Fix access independently and price both internal conversions. |
| Treat every skill as an independent total solver | A fast test that sometimes declines can save work as part of a strategy. | Distinguish an internal branch from a promised demonstration. |

## 3. Formal contract and Lean bridge

### Meaning, observations and access

Fix a family A indexed by T before seeing either course. For each tag take a nonempty type I of valid inputs (use a subtype for a precondition), a type O and R : I → O → Prop with ∀ i, ∃ o, R i o. This implies nonempty O. It gives neither an algorithm nor a decision procedure for R. Specify proof objects, drawings, derivations or explanations as submitted data with a validity relation whenever producing them matters. A metatheoretic proof of existence cannot stand in for the required artifact. A task asking for a justified refusal may explicitly accept one. A heuristic's decline has no such privilege.

Fix the following independently of the candidate, author, DAG and prices.

* Specify what the caller receives, such as an exact string or just a category. If the caller is promised a property of the abstract answer, prove the transmitted observation agrees with that property of the decoded submission. Make other externally required facts part of O and R, including relevant public before/after data. If order matters, record the ordered submission or use an independently monitored transcript. A solver's claim about its own writes is insufficient.
* Fix the port display : I → X and readout : Y → O. X describes available material, with a public rule for how to inspect it. Y describes legal completed submissions. Malformed attempts fail, or use an explicit invalid output rejected by R. Fix the observable initial workspace, allowed reads, erasures, write order, output visibility, persistence and reset, tool interfaces, responses and who supplies each operation. For instance, submitting the same pair by writing right first is legal in a random-access grid and illegal on a left-to-right tape. Rereading a submitted digit requires a readable channel or retaining a paid copy. A scratch sheet visible to the next caller and a private sheet cleared at return give different contracts.
* The port includes these access rules even though only display and readout appear in the Lean projection. Actual legal traces, observations and costs require C1 evidence. No fresh information about i enters during the call except through the fixed display. Tools may operate on available data. A grader inspecting i and sending hints would change this assumption. External grading may use i privately. No free grading oracle is available for branch selection. Exposing a computed property requires a declared service or paid computation, even when the property factors through y.

Distinguish the enrollment map view : E → U, the current public learner observation, and task data X. At each deliberate step require a common effective policy for that method on the public action, permitted observations so far and retained working data derived by legal steps. Equal such histories force equal choices. Include tool queries, control, timing reads and stopping. The evaluator may use hidden state for physical effects and charges. It may never provide a private branch selector. The policy cannot read i, the acceptance proof, the input log, remaining evaluator budget or hidden credits. A mixed recognition task must hide the case tag inside a single external task when that distinction is owed.

J1 checks acceptance and forgets y. Any permitted feedback affecting future behavior must already be reflected in the returned state with its proper visibility. Caller access inside a composite uses actual transmitted data. J1 child assignments cannot prescribe a new list as a function of y. A demand for a particular answer property must be expressed in the goal or in a separately justified richer experiment.

### Admission and projection

Fix the task family A, port family P, method family M and common evaluator. The evaluator instantiates each course as a PortCandidate. Its interpreter v licenses method f at state s for tag t by the proposition v.use s t f, independently of the instance. Licensing depends on justified resources. Any check the learner performs costs work.

A returning run records the actual submission, successor and bill. Failure or divergence gives no successful execution witness. The evaluator alone checks licensing and acceptance. Classical case analysis in call supplies no executable oracle to the learner. TotalAt adds the full-domain obligation at a particular state.

`PortDominates D C tests` compares passes on the chosen J1 test family under one P and view. Fix admissible starts, demands, downward limits and optional peak bounds independently of the courses. The wrapper checks both port indices before compile projects the candidates to Ops.

The following block targets [Comparison.lean](https://github.com/AHartNtkn/Mastery-DAG-Theory/blob/61445e4/src/lean/Comparison.lean) with Lean 4.35.0. The evaluator must justify the fields independently of both authors. The types alone cannot enforce that provenance.

```lean
import Comparison
open Comparison
namespace Contracts
structure Task where
  I : Type
  O : Type
  inhabited : Nonempty I
  R : I → O → Prop
  total : ∀ i, ∃ o, R i o
structure Port (a : Task) where
  X : Type
  Y : Type
  display : a.I → X
  readout : Y → a.O
variable {T S E U V : Type} {A : T → Task} {M : T → Type}
structure Interpreter (P : ∀ t, Port (A t)) (S : Type) (M : T → Type) where
  use : S → (t : T) → M t → Prop
  run : S → (t : T) → M t → (P t).X → Option ((P t).Y × S × Cost)
variable {P : ∀ t, Port (A t)} (v : Interpreter P S M)
open Classical in
noncomputable def call (s : S) (t : T) (f : M t) (i : (A t).I) : Option (S × Cost) :=
  if v.use s t f then
    match v.run s t f ((P t).display i) with
    | some (y,r,k) => if (A t).R i ((P t).readout y) then some (r,k) else none
    | none => none
  else none
theorem exact_call {s t f i r k} :
    call v s t f i = some (r,k) ↔ v.use s t f ∧ ∃ y,
      v.run s t f ((P t).display i) = some (y,r,k) ∧ (A t).R i ((P t).readout y) := by
  unfold call
  split <;> grind
def TotalAt (s : S) (t : T) (f : M t) :=
  v.use s t f ∧ ∀ i, ∃ y r k, v.run s t f ((P t).display i) = some (y,r,k) ∧
    (A t).R i ((P t).readout y)
open Classical in
theorem total_call (all : ∀ s t f, v.use s t f → TotalAt v s t f) (s t f i) :
    call v s t f i = if v.use s t f then
      (v.run s t f ((P t).display i)).map Prod.snd else none := by
  by_cases lic : v.use s t f
  · obtain ⟨y,r,k,run,ok⟩ := (all s t f lic).2 i
    simp [call, lic, run, ok]
  · simp [call, lic]

structure PortCandidate (P : ∀ t, Port (A t)) (view : E → U) (V S : Type) (M : T → Type) where
  interp : Interpreter P S M
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × Cost)
  learn_front : ∀ s a r k, learn s a = some (r,k) → front s a
  allowed : U → (q : Demand T) → Prescription V M q → Prop
  fee : U → (q : Demand T) → Prescription V M q → Path → Cost
variable {view : E → U} (C : PortCandidate P view V S M)
noncomputable def compile : Ops view V S (fun t => (A t).I) M :=
  ⟨C.init, C.front, C.learn, C.learn_front, call C.interp, C.allowed, C.fee⟩
def PortDominates {V' S' : Type} (D : PortCandidate P view V' S' M) (C : PortCandidate P view V S M)
    (tests : (E → Prop) → Demand T → Limit (fun t => (A t).I) → Option NQ → Prop) :=
  ∀ H q L bound, tests H q L bound → Pass (compile C) H q L bound → Pass (compile D) H q L bound
theorem passNode_total {L c n tags d child h s k log}
    {p : Prescription V M (.node n tags d child)}
    (pass : PassNode (compile C) L c (.node n tags d child) p h s k log) :
    ∃ r z, Study (compile C) p.1 s (k.add (c h)) = some (r,z) ∧
      ∀ j, TotalAt C.interp r (tags j) (p.2.1 j) := by
  obtain ⟨r,z,fold,calls⟩ := pass
  refine ⟨r,z,fold,fun j => ?_⟩
  obtain ⟨i₀⟩ := (A (tags j)).inhabited
  obtain ⟨_,_,eq,_⟩ := calls j i₀
  refine ⟨((exact_call C.interp).mp eq).1,fun i => ?_⟩
  obtain ⟨r',u,run,_⟩ := calls j i
  obtain ⟨y,out,ok⟩ := ((exact_call C.interp).mp run).2
  exact ⟨y,r',u,out,ok⟩
theorem fibres {a : Task} (p : Port a) :
    (∃ f : p.X → p.Y, ∀ i, a.R i (p.readout (f (p.display i)))) ↔
    ∀ x, ∃ y, ∀ i, p.display i = x → a.R i (p.readout y) := by
  constructor
  · exact fun ⟨f,hf⟩ x => ⟨f x, fun i h => h ▸ hf i⟩
  · exact fun h => ⟨fun x => (h x).choose, fun i => (h (p.display i)).choose_spec i rfl⟩

variable {X Y Z Proposal : Type}
abbrev Step (S X Y : Type) := S → X → Option (Y × S × Cost)
def composeStep (first : Step S X Y) (second : Step S Y Z) : Step S X Z := fun s x =>
  (first s x).bind fun (y,r,k) => (second r y).map fun (z,w,u) => (z,w,k.add u)
theorem compose_sound (first : Step S X Y) (second : Step S Y Z)
    (Entry : S → X → Prop) (D₂ : S → Y → Prop) (H₁ : S → X → Y → S → Prop)
    (H₂ : S → Y → Z → S → Prop) (Goal : S → X → Z → S → Prop)
    (one : ∀ s x, Entry s x → ∃ y r k, first s x = some (y,r,k) ∧ H₁ s x y r)
    (two : ∀ r y, D₂ r y → ∃ z w u, second r y = some (z,w,u) ∧ H₂ r y z w)
    (link : ∀ s x y r, Entry s x → H₁ s x y r → D₂ r y ∧ ∀ z w, H₂ r y z w → Goal s x z w)
    {s x} (start : Entry s x) :
    ∃ y r k z w u, first s x = some (y,r,k) ∧ second r y = some (z,w,u) ∧
      composeStep first second s x = some (z,w,k.add u) ∧ Goal s x z w := by
  obtain ⟨y,r,k,e₁,h₁⟩ := one s x start
  obtain ⟨domain,done⟩ := link s x y r start h₁
  obtain ⟨z,w,u,e₂,h₂⟩ := two r y domain
  exact ⟨y,r,k,z,w,u,e₁,e₂,by simp [composeStep,e₁,e₂],done z w h₂⟩

variable (attempt : Option Proposal × S × Cost) (check : S → Proposal → Option Y × S × Cost)
def screen : Option Y × S × Cost :=
  match attempt with
  | (none,r,k) => (none,r,k)
  | (some guess,r,k) => let (out,w,u) := check r guess; (out,w,k.add u)
variable (fallback : S → Option (Y × S × Cost))
def recover : Option (Y × S × Cost) :=
  match screen attempt check with
  | (some y,r,k) => some (y,r,k)
  | (none,r,k) => (fallback r).map fun (z,w,u) => (z,w,k.add u)
theorem recover_sound (Goal : Y → S → Prop)
    (accept : ∀ y r k, screen attempt check = (some y,r,k) → Goal y r)
    (retry : ∀ r k, screen attempt check = (none,r,k) →
      ∃ z w u, fallback r = some (z,w,u) ∧ Goal z w) :
    ∃ y w total, recover attempt check fallback = some (y,w,total) ∧ Goal y w ∧
      (screen attempt check = (some y,w,total) ∨ ∃ r k u,
        screen attempt check = (none,r,k) ∧ fallback r = some (y,w,u) ∧ total = k.add u) := by
  obtain ⟨out,r,k,h⟩ : ∃ out r k, screen attempt check = (out,r,k) := ⟨_,_,_,rfl⟩
  cases out with
  | some y => exact ⟨y,r,k,by simp [recover,h],accept y r k h,.inl h⟩
  | none =>
    obtain ⟨z,w,u,eq,ok⟩ := retry r k h
    exact ⟨z,w,k.add u,by simp [recover,h,eq],ok,.inr ⟨r,k,u,h,eq,rfl⟩⟩

variable {t : T} (conv_in : Step S (P t).X X) (core : Step S X Y) (conv_out : Step S Y (P t).Y)
def convert := composeStep (composeStep conv_in core) conv_out
theorem convert_sound (J : S → X → Y → S → Prop) (s : S) (i : (A t).I)
    (input : ∃ x r k, conv_in s ((P t).display i) = some (x,r,k))
    (solve : ∀ x r k, conv_in s ((P t).display i) = some (x,r,k) →
      ∃ y w u, core r x = some (y,w,u) ∧ J r x y w)
    (output : ∀ x r k y w, conv_in s ((P t).display i) = some (x,r,k) → J r x y w →
      ∃ z final fee, conv_out w y = some (z,final,fee) ∧ (A t).R i ((P t).readout z)) :
    ∃ x r k y w u z final fee, conv_in s ((P t).display i) = some (x,r,k) ∧
      core r x = some (y,w,u) ∧ conv_out w y = some (z,final,fee) ∧
      convert conv_in core conv_out s ((P t).display i) = some (z,final,(k.add u).add fee) ∧
      (A t).R i ((P t).readout z) := by
  obtain ⟨x,r,k,ei⟩ := input
  obtain ⟨y,w,u,ec,hj⟩ := solve x r k ei
  obtain ⟨z,final,fee,eo,ok⟩ := output x r k y w ei hj
  exact ⟨x,r,k,y,w,u,z,final,fee,ei,ec,eo,by simp [convert,composeStep,ei,ec,eo],ok⟩
end Contracts
```

**Evidence behind run.** For each licensed invocation require equivalence of the successful run equation with a finite legal execution of that code from that state and display ending in exactly that submission and state, with k the common valuation of the execution. Include initial data acquisition, both conversions, recognition, checks, failed branches, communication, coordination, storage and tool use. Measure peak storage over simultaneous live data, including retained caller data. For sequential pieces use J1's ⊕ (sum the p and u coordinates and take maxima for l and m) on costs measured in context. A proof about an ideal function F transfers if actual execution terminates, its decoded output refines F's proved contract and its actual effects meet the promised postcondition. Derive the bill from that same execution. A simulation that allows infinite silent steps needs a termination argument. Separate code, including a port to another language, needs its own realization proof. Extensional agreement alone cannot establish a price.

## 4. Theorems and controls for R1

### 1. Totality at the node excludes X1

By exact_call each licensed accepting return projects with exactly its own successor and bill. Thus every J1 call step in Reach is witnessed through compile and conversely, with identical peak checks. At a passing node the study fold fixes one state r before the examiner chooses a tag or instance. For each tag position j, passNode_total uses one valid instance to recover licensing, then applies exact_call to every instance with the same prescribed method. Repeat at every required child. Nonempty inputs exclude an always-failing method. Per-input termination need not give a uniform finite cap on an infinite domain.

In the [X1 record](archive/dag-improvement-issues.md), the two relevant examples among six sheets are 010 and 101. Writing two ones passes those two and fails the other six binary triples. By passNode_total one failure rules out prescribing that writer there regardless of the sampled cost 160. Its two licensed successes still count for Reach when their peaks fit. The method failing at (2,0,0) also fails certification **when that triple belongs to the declared domain**, even with eight binary successes. It is outside the sample's alphabet. If the task actually specifies three bits, that triple is ill-typed and cannot refute it. Narrowing a domain to rescue a run changes the task. A constant is legitimate exactly when its decoded answer lies in every acceptance set and its execution meets the other obligations.

**Optional specialization.** If ∀ s t f, v.use s t f → TotalAt v s t f, total_call simplifies a licensed call to run mapped by Prod.snd, with none when unlicensed. This hypothesis covers all accessible actions, including off-plan ones.

**Optional reduction for exploring Reach.** Holding lessons and starts fixed, pure restriction of the call relation preserves all bounded reach sets iff for every start e and peak b each omitted successful step fitting b from a restricted-reachable source lands in the restricted reach set. Necessity follows by equality and closure, sufficiency by induction on unrestricted reach. Use full history-bearing states. J1 bounds each step’s peak separately, so no path balance is needed. This criterion justifies restricted exploration for Ready with unchanged openings and lesson checks. It gives no license to restrict offers or delivery witnesses.

For example, let a selected lesson open at entry at peak 1, and after a successful off-plan attempt at peak 0 let it remain open at peak 2. The attempt succeeds on just one of two possible inputs. With no other way to reach that state, a plan taking the lesson immediately then demonstrating by a total method can deliver yet violate Ready at 1. Filtering attempts would manufacture a qualification. Here the omitted successor violates closure. The compiled call retains the success and Ready detects the excessive lesson peak.

### 2. Composition uses the actual handoff

For pure tasks with total first and second realizers the sufficient link is

    ∀ i m o, R₁ i m → R₂ m o → R i o.

Apply it to both actual results. It is also necessary for arbitrary pointwise choices permitted by those relations (classically extend a violating pair to selectors elsewhere). Necessity need not hold for a restricted implementation class. For a consumer with a precondition prove it for every permitted handoff as well.

For stateful steps, compose_sound requires finite realization of H₁ from Entry and H₂ from D₂. For every permitted handoff y and state r prove

    Entry s x ∧ H₁ s x y r ⇒ D₂ r y
    Entry s x ∧ H₁ s x y r ∧ H₂ r y z w ⇒ Goal s x z w.

The second stage receives the actual handoff and state. The conclusion records both run equations and their combined cost. Carry retained context explicitly. Hidden facts may appear in proofs but the second policy sees only its legal view. Charge any adapter. If the first stage may clear scratch, a consumer requiring a surviving mark fails the first implication even for a unique correct answer. A stronger H₁ proved for the exact producer can discharge it.

In [Task.lean](../../../src/lean/Task.lean), hello permits “hola” and good morning permits “buenos días” and “buen día”. The goal ∃ m, translate i m ∧ o = “¡” ++ m ++ “!” follows by using the transmitted string as witness. A consumer accepting only “hola” and “buenos días” fails on “buen día”. If totalized by emitting an empty string there it violates the goal. For a taught translator proved to return the plural on morning, strengthen H₁ accordingly and retain the hello guarantee. This proves the specific composition only. If the handoff is just a success bit, the second stage cannot read the string by citing the existential witness.

### 3. Recovery is a returning branch

Use an internal attempt returning (Option proposal, state, cost). A returned none is observed decline, distinct from divergence of the attempt. Prove finite return on every entry (or enforce a paid bound), a terminating discriminator whose accepted proposals are sound, and total fallback from **every actual rejected state**, with the needed input retained. A proved sound success tag needs only dispatch. An uncertain proposal requires an effective check or another sound justification. In either case pay the work performed. If failure consumes a unique write slot, recovery needs a legal strategy preserving the slot or paying for an available reset.

In recover_sound fix the original state and input as parameters of Goal. Close check and fallback over only legally retained data. C1 must realize the tuple-valued attempt and check by terminating code. Include dispatch in the attempt price. Unfolding screen gives the three bills.

| Outcome | Final state | Bill |
|---|---|---|
| Decline | Fallback successor from the attempt state | attempt ⊕ fallback |
| Accepted proposal | Check successor | attempt ⊕ check including emission |
| Rejected proposal | Fallback successor from the check state | attempt ⊕ check ⊕ fallback |

For multiplication of two 8-bit words modulo 256, test whether the first operand is zero. Propose zero on a match and decline otherwise. Charge 2 u for the test and 1 u for dispatch, then 1 u to emit a certified zero or 5 u for general multiplication from the readable display including output. Hold other charges and effects equal. The two bills are 4 u and 8 u. For n calls with h zero first operands the work is 4h + 8(n−h), at most 8n and equal to 20 for three hits in four calls. Four direct multiplications also cost 20. Correctness needs no frequency assumption. These illustrative prices imply no optimality.

### 4. What freezing actually blocks

For one fixed state, tag and method, equal displays give the same run and hence the same submission, successor and cost on return. Both arguments of PortDominates carry the same P. A candidate indexed by a different port cannot enter that comparison. This blocks unilateral substitution of the answer-bearing display i ↦ (i,F i) from Task.lean’s leak or of a readout that computes F from an echoed input. If the common port already supplies either service, everyone can exploit it. Freezing and injectivity alone cannot exclude that.

Audit against an independent record of the raw stimulus and required final artifact. Exhibit how every accessible field, layout cue, ordering, scratch initialization, dictionary, timing signal and aid response arises from the permitted source. Trace every credited output component to a required submission or a declared external interpretation. Try projection, echo and constant writers. If an arithmetic expression is credited as its evaluated numeral, determine whether the task actually asks for an expression. If a computed answer or tool is supplied, label the assisted condition separately or charge the operation inside the method. With no evidence for this boundary abstain from an unaided claim. Even identity maps can conceal an answer in the chosen raw data.

For an internal representation, convert_sound starts with an actual conv_in return on the fixed display. For each such return the core must terminate and establish J on its input, output and states. For every J-compatible result the output conversion must terminate with a submission accepted under the fixed readout for the original instance. The theorem records all three executions and their exact combined bill. Apply it at every required state and instance. Neither conversion needs to be invertible. An internal answer-bearing pair is legal if the method really constructs it. A proof-level change of coordinates can cost zero only when execution justifies that claim.

### 5. Information and effort separate

The checked fibres theorem requires a common **writable** answer on each display fibre. Necessity substitutes the common display. Sufficiency chooses a submission for each x, without any effectiveness conclusion. The condition on range display is logically equivalent to ∀ x, ∃ y, ∀ i, display i = x → R i (readout y). Restriction is immediate. Conversely take i₀ from Task.inhabited and a writable witness y₀ at display i₀. Reuse y₀ on every empty fibre, where the implication is vacuous. A common abstract answer suffices only if some common answer lies in range readout, automatic for surjective readout. A singleton input requiring 1 with only 0 writable refutes the weaker test. For a fixed state satisfying TotalAt the necessity applies because every i remains possible there. Extra input-dependent observations would require refining the fibre.

The three sets {red,blue}, {blue,green}, {red,green} intersect pairwise but have no common element. One collapsed prompt is impossible. Displaying just the first addend identifies (0,0) and (0,1), requiring both 0 and 1. No deterministic solver can recover either missing distinction. These are instances of the [preservation criterion](../results/preservation-and-prerequisites.md).

**Unbounded separation even for bijections.** For n ≥ 2 take all n-bit words, ask for the first bit, and use identity readout. Compare identity display with

    display(i) = (i₁ xor i₂ xor … xor iₙ, i₂, …, iₙ).

This map is its own inverse. Both have singleton fibres and realize the task. For this witness alone charge one unit per individual displayed bit inspected, with no other input channel, free local Boolean work and a common output charge w. Identity has exact worst cost 1+w. In the second display the answer is parity of all displayed bits. If a terminating adaptive solver ever leaves one unread, flipping it preserves the entire inspected history but reverses the answer. Thus every run reads all n, and a single scan attains n+w. This proves a gap of n−1 under a stated access law, with no general C1 price axiom. These are two different experiments. Making the transform internal requires paying for it. See [modeling boundaries](../results/modeling-boundaries.md) for the general recognition issue.

### 6. From projection to a verdict

Use compile with the independently interpreted init, front, learn, learn_front, allowed and fee. The law learn_front concerns successful lessons only. Calls preserve the starting identity and completed set and cannot increase earned resources under J1. Induct on Study and then the demand tree. Each occupied view receives one allowed prescription for all its starts. At each node the fee and one lesson fold precede all offered tags and inputs. Replace every successful call by exact_call. Each child inherits the same actual successor and cumulative bill, with the external input appended to the log. Conversely those executions witness PassNode. For Pass at some b also prove the cumulative peak checks and Ready on all bounded histories for that prescription. Deliver is Pass at none. Dominance requires preserving every pass in the specified family. Strictness also requires a separating test.

**Tie.** Suppose an internal bijection conjugates the implementation, preserves observation and licensing, and both transports together preserve all charges and effects, including off-plan transitions. With common method indices, corresponding starts, vertex and state bijections preserving front, learning, offers and fees, exact_call gives the call equation of Comparison.Renaming. Apply pass_bijection_tie. If method indices also change, first reindex every prescription along their bijection and transport allowed and fee. Reach transfers both ways by mapping the existential method. A cheap bijection alone says nothing about changed core work or teaching.

**Strict witness within one port.** Display four bits left to right and require the reversed word written left to right. Stipulate a common trace price of one u per load into private storage, one per private read or pop, one per private overwrite and one per external write from a register. Use fixed unrolled instructions with no other u charges. Both methods pay 4 loads into private storage, 4 reads or pops and 4 external writes, totaling 12 u. The array method also swaps positions (1,4) and (2,3) before reading in order. Each swap costs two reads and two overwrites, adding 2 × (2 + 2) = 8 u. The stack pops directly into the output register. At position j both emit input 5−j. The array costs 20 u and the stack 12 u, saving 8 u per call.

Take one novice start and no baseline solver. Each course has one lesson open until completed, with work and peak 1 and zero execution charge. Only its taught method is licensed after study. Calls preserve state, with equal non-u coordinates (reserve four cells and two registers in each). Fees are zero and all prescriptions are allowed. Common method indices can name both procedures with licenses tied to the acquired resource.

The method index changes, so use Comparison.pass_transport. Replace array by stack throughout each passing prescription. Induction on the tree gives successful runs with unrestricted limits and matches each stack CheckAt to the array check at the same path and input log. Study costs agree and cumulative work drops by 8 u per call, so the stack bill is componentwise no larger. Openings, lessons and reachable completion states correspond at every peak, preserving Ready. Thus pass_transport gives inclusion for every downward limit. The ordinary one-call test u ≤ 12 separates because every successful array plan pays 20 u. Together these certify strict dominance for any such family containing the separator. This argument depends on the stated licenses, lesson costs and state effects.

## 5. Strongest remaining attacks

* **A fabricated interpreter passes the types.** A zero-cost oracle returning the correct answer can satisfy TotalAt. A hidden state branch can satisfy display extensionality at each fixed state. Only independent execution evidence, the cross-history control law and a justified baseline rule exclude these. A candidate-controlled license list could also suppress an inconvenient off-plan action. Prove completeness against actual accessible actions when claiming failure or readiness.
* **A verifier can accidentally become a solver.** Classical choice in fibres, a semantic decoder, an acceptance proof or an omniscient grader cannot drive execution. An explanation task whose relation accepts vacuous text is a defect in the independent goal. T1 cannot infer the intended standard from examples.
* **Different answers can have different futures.** Equality of acceptance does not justify exchanging two translations if a visible form affects later work. Record the effect or restrict the claim. For random or nondeterministic runs, existence of one good trace is inadequate. Universal termination and correctness would still require representing all successor states and bills, or a separately specified probabilistic judgment. Interactive prompts with new external replies require strategies and a protocol. Neither extension follows from deterministic J1.
* **Scope of proof.** Lean checks the call equivalence and specialization, node totality, shared-port comparison type, writable-fibre equivalence and soundness of composition, recovery and conversion. The remaining arguments are conditional paper proofs. R1 for a deployed system still requires C1 realization and the access audit. No claim of human calibration, transfer, or optimality follows.

## 6. Downstream contract

| Owner | Evidence consumed by this proposal |
|---|---|
| T1–T3 | Common tasks, observable guarantees, audited ports and action scope. Prove TotalAt at every prescribed invocation, including any refinement used by a caller. |
| C1 | Supply effective procedures and faithful deterministic execution, legal observations and effects, exact contextual valuation and correspondence to the deployed code. Establish that the licensed action universe models exploration. |
| C2 | Justify how the public tag, prescription and permitted observations support selection. Charge recognition, planning where owed, search, checking and recovery. |
| M1–M3 | Justify resources, changing automatic work, procedure identity and transfer from actual practice. Preserve baseline access and J1 resource laws. Correctness alone grants no credit. |
| M4–M5 | Supply independently assignable opportunities, admission, acquisition costs, peaks and real boundaries. Prove learn_front and any claimed invariance of study and invitations. |

The same obligations apply under renaming subjects or changing authors. Transport the public data, policies, evidence and tests together. No proof rule inspects a subject name. For Selected, justify the entire off-plan action set used by Reach before claiming readiness.
