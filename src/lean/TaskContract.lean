import Order
import Comparison
open Order Comparison

/-! Task admission, stateful step composition, and shared-port comparison. -/

namespace Contracts

/-- A task has inhabited inputs and accepts at least one output for each input. -/
structure Task where
  Input : Type
  Output : Type
  inhabited : Nonempty Input
  accepts : Input → Output → Prop
  total : ∀ input, ∃ output, accepts input output

/-- The fixed display and readout through which a method encounters a task. -/
structure Port (task : Task) where
  Display : Type
  Submission : Type
  display : task.Input → Display
  readout : Submission → task.Output
variable {K Bound T S E U V Continuation : Type} {tasks : T → Task} {M : T → Type}

/-- State-dependent method licensing and raw submissions at a fixed family of ports. -/
structure Interpreter (K : Type) (ports : ∀ tag, Port (tasks tag)) (S : Type) (M : T → Type) where
  use : S → (tag : T) → M tag → Prop
  run : S → (tag : T) → M tag → (ports tag).Display → Option ((ports tag).Submission × S × K)
variable {ports : ∀ tag, Port (tasks tag)} (interpreter : Interpreter K ports S M)
open Classical in
/-- Return the next state and charge only for a licensed run with an accepted readout. -/
noncomputable def call (state : S) (tag : T) (method : M tag) (input : (tasks tag).Input) : Option (S × K) :=
  if interpreter.use state tag method then
    match interpreter.run state tag method ((ports tag).display input) with
    | some (submission, nextState, charge) =>
      if (tasks tag).accepts input ((ports tag).readout submission) then
        some (nextState, charge)
      else none
    | none => none
  else none

/-- An admitted call has a licensed, successful run whose readout solves the task. -/
theorem exact_call {state tag method input nextState charge} :
    call interpreter state tag method input = some (nextState, charge) ↔
      interpreter.use state tag method ∧ ∃ submission,
        interpreter.run state tag method ((ports tag).display input) =
          some (submission, nextState, charge) ∧
        (tasks tag).accepts input ((ports tag).readout submission) := by
  unfold call
  split <;> grind

/-- A method is licensed and solves every input of the task from this state. -/
def TotalAt (state : S) (tag : T) (method : M tag) : Prop :=
  interpreter.use state tag method ∧ ∀ input, ∃ submission nextState charge,
    interpreter.run state tag method ((ports tag).display input) =
      some (submission, nextState, charge) ∧
    (tasks tag).accepts input ((ports tag).readout submission)
open Classical in
/-- When all licensed methods are total, admission only needs the license check. -/
theorem total_call
    (all : ∀ state tag method, interpreter.use state tag method → TotalAt interpreter state tag method)
    (state tag method input) :
    call interpreter state tag method input = if interpreter.use state tag method then
      (interpreter.run state tag method ((ports tag).display input)).map Prod.snd else none := by
  by_cases licensed : interpreter.use state tag method
  · obtain ⟨submission,nextState,charge,run,ok⟩ := (all state tag method licensed).2 input
    simp [call, licensed, run, ok]
  · simp [call, licensed]

/-- Lessons, plans, and a method interpreter sharing the same task ports. -/
structure PortCandidate (K Continuation : Type) (ports : ∀ tag, Port (tasks tag)) (view : E → U)
    (V S : Type) (M : T → Type) where
  interp : Interpreter K ports S M
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × K)
  learn_front : ∀ state lesson nextState charge, learn state lesson = some (nextState,charge) → front state lesson
  allowed : U → (demand : Demand T Continuation) → Prescription V M demand → Prop
  fee : U → (demand : Demand T Continuation) → Prescription V M demand → At demand → K

variable {view : E → U}

/-- Use checked task calls as the call operation for comparison. -/
noncomputable def compile (candidate : PortCandidate K Continuation ports view V S M) :
    Ops K Continuation view V S (fun tag => (tasks tag).Input) M :=
  ⟨candidate.init, candidate.front, candidate.learn, candidate.learn_front,
    call candidate.interp, candidate.allowed, candidate.fee⟩

variable (cost : OrderedCost K) (peak : PeakBound cost Bound)
  (candidate : PortCandidate K Continuation ports view V S M)

-- The test packages a cohort, an intrinsic demand, its limit, and an optional peak cap.
private abbrev PortTest (tasks : T → Task) (Entrant Continuation K Bound : Type) :=
  (Entrant → Prop) × (demand : Demand T Continuation) ×
    (Limit K (fun task => (tasks task).Input) demand × Option Bound)

private def passesTest (candidate : PortCandidate K Continuation ports view V S M)
    (tests : (cohort : E → Prop) → (demand : Demand T Continuation) →
      Limit K (fun task => (tasks task).Input) demand → Option Bound → Prop) :
    PortTest tasks E Continuation K Bound → Prop :=
  fun ⟨cohort, demand, limit, bound⟩ =>
    tests cohort demand limit bound ∧ Pass cost peak (compile candidate) cohort demand limit bound

variable {tests : (cohort : E → Prop) → (demand : Demand T Continuation) →
  Limit K (fun task => (tasks task).Input) demand → Option Bound → Prop}

/-- Every admitted test passed by the baseline is passed by the candidate. -/
def PortDominates {V' S' : Type} {M' : T → Type}
    (candidate : PortCandidate K Continuation ports view V' S' M')
    (baseline : PortCandidate K Continuation ports view V S M)
    (tests : (cohort : E → Prop) → (demand : Demand T Continuation) →
      Limit K (fun task => (tasks task).Input) demand → Option Bound → Prop) : Prop :=
  passesTest cost peak candidate tests ≽ passesTest cost peak baseline tests

/-- Dominance with an admitted test passed only by the candidate. -/
def PortStrictDominates {V' S' : Type} {M' : T → Type}
    (candidate : PortCandidate K Continuation ports view V' S' M')
    (baseline : PortCandidate K Continuation ports view V S M)
    (tests : (cohort : E → Prop) → (demand : Demand T Continuation) →
      Limit K (fun task => (tasks task).Input) demand → Option Bound → Prop) : Prop :=
  passesTest cost peak candidate tests ≻ passesTest cost peak baseline tests

/-- A candidate dominates itself on any test class. -/
theorem portDominates_refl : PortDominates cost peak candidate candidate tests := dominates_refl

/-- Inclusion of admitted passes composes across candidates. -/
theorem portDominates_trans {V' S' V'' S'' : Type} {M' M'' : T → Type}
    {baseline : PortCandidate K Continuation ports view V S M}
    {intermediate : PortCandidate K Continuation ports view V' S' M'}
    {candidate : PortCandidate K Continuation ports view V'' S'' M''}
    (forward : PortDominates cost peak candidate intermediate tests)
    (backward : PortDominates cost peak intermediate baseline tests) :
    PortDominates cost peak candidate baseline tests :=
  dominates_trans forward backward

/-- No admitted test separates a candidate from itself. -/
theorem portStrictDominates_irrefl : ¬ PortStrictDominates cost peak candidate candidate tests :=
  strictDominates_irrefl

/-- Strict dominance composes across three candidates. -/
theorem portStrictDominates_trans {V' S' V'' S'' : Type} {M' M'' : T → Type}
    {baseline : PortCandidate K Continuation ports view V S M}
    {intermediate : PortCandidate K Continuation ports view V' S' M'}
    {candidate : PortCandidate K Continuation ports view V'' S'' M''}
    (forward : PortStrictDominates cost peak candidate intermediate tests)
    (backward : PortStrictDominates cost peak intermediate baseline tests) :
    PortStrictDominates cost peak candidate baseline tests :=
  strictDominates_trans forward backward

section Baseline

variable {V' S' : Type} {M' : T → Type} {target : PortCandidate K Continuation ports view V' S' M'}

/-- A fixed method translation works for every input and preserves the state
relation between successive calls. Admission and fees are preserved along translation. -/
structure EmptySimulation (cost : OrderedCost K) (target : PortCandidate K Continuation ports view V' S' M')
    (candidate : PortCandidate K Continuation ports view V S M) where
  translateMethod : ∀ tag, M tag → M' tag
  related : S → S' → Prop
  initial : ∀ entrant, related (candidate.init entrant) (target.init entrant)
  calls : ∀ {state targetState tag method input nextState charge},
    related state targetState →
    call candidate.interp state tag method input = some (nextState, charge) →
    ∃ targetNextState targetCharge,
      call target.interp targetState tag (translateMethod tag method) input =
        some (targetNextState, targetCharge) ∧
      related nextState targetNextState ∧ cost.le targetCharge charge
  allowed : ∀ observation demand plan, candidate.allowed observation demand plan →
    target.allowed observation demand (Prescription.map (fun _ => []) translateMethod demand plan)
  fee : ∀ observation demand plan position,
    target.fee observation demand (Prescription.map (fun _ => []) translateMethod demand plan) position =
      candidate.fee observation demand plan position

/-- Each candidate simulates the other with a fixed method translation and no lessons. -/
def SharedBaseline (cost : OrderedCost K) (target : PortCandidate K Continuation ports view V' S' M')
    (candidate : PortCandidate K Continuation ports view V S M) : Prop :=
  Nonempty (EmptySimulation cost target candidate) ∧ Nonempty (EmptySimulation cost candidate target)

private theorem EmptySimulation.dominates
    {candidate : PortCandidate K Continuation ports view V S M}
    (simulation : EmptySimulation cost target candidate)
    (candidateEmpty : V → False) (targetEmpty : V' → False)
    (down : ∀ cohort demand limit bound, tests cohort demand limit bound → Downward cost limit) :
    PortDominates cost peak target candidate tests := by
  rintro ⟨cohort, demand, limit, bound⟩ ⟨test, pass⟩
  refine ⟨test, ?_⟩
  apply pass_transport_blocks cost peak (sourceOps := compile candidate) (targetOps := compile target)
    (fun tag => (tasks tag).inhabited) simulation.translateMethod (within := fun _ => True) (chargeRel := cost.le)
    (relatedStates := simulation.related) (lessonBlock := fun _ => [])
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) ?_ cost.add_le_add ?_ ?_
    (fun entrant _ => simulation.initial entrant) (cost.le_refl _) ?_ pass
  · intro position l _ _ le check
    exact ⟨down cohort demand limit bound test position l le check.1, fun ceiling eq => peak.fits_le le (check.2 ceiling eq)⟩
  · intro _ _ v
    exact (candidateEmpty v).elim
  · intro _ _ _ _ _ _ _ rel run _
    exact simulation.calls rel run
  · intro observation _ plan allowed _
    refine ⟨simulation.allowed observation demand plan allowed, fun position => ?_, fun entrant _ _ ceiling _ => ?_⟩
    · change cost.le
        (target.fee observation demand
          (Prescription.map (fun _ => []) simulation.translateMethod demand plan) position)
        (candidate.fee observation demand plan position)
      rw [simulation.fee observation demand plan position]
      exact cost.le_refl _
    · exact ⟨fun _ => True, trivial, fun _ _ _ _ => trivial, fun _ _ v => (targetEmpty v).elim⟩

/-- Mutual baseline simulation gives the same admitted passes for empty lesson types and downward limits. -/
theorem empty_dag_tie_of_shared_baseline (baseline : SharedBaseline cost target candidate)
    (targetEmpty : V' → False) (candidateEmpty : V → False)
    (down : ∀ cohort demand limit bound, tests cohort demand limit bound → Downward cost limit) :
    PortDominates cost peak target candidate tests ∧ PortDominates cost peak candidate target tests := by
  obtain ⟨⟨forward⟩, ⟨backward⟩⟩ := baseline
  exact ⟨EmptySimulation.dominates cost peak forward candidateEmpty targetEmpty down,
    EmptySimulation.dominates cost peak backward targetEmpty candidateEmpty down⟩

/-- An initial call available only on one side at its cost is an oracle gap. -/
def OracleGap (cost : OrderedCost K) (target : PortCandidate K Continuation ports view V' S' M')
    (candidate : PortCandidate K Continuation ports view V S M) : Prop :=
  ∃ entrant tag method input nextState charge,
    call target.interp (target.init entrant) tag method input = some (nextState, charge) ∧
    ¬ ∃ otherMethod otherNextState otherCharge,
      call candidate.interp (candidate.init entrant) tag otherMethod input =
        some (otherNextState, otherCharge) ∧ cost.le otherCharge charge

/-- Baseline simulation covers every initial call at a charge no greater than the original. -/
theorem no_oracle_gap_of_shared_baseline (baseline : SharedBaseline cost target candidate) :
    ¬ OracleGap cost target candidate := by
  rintro ⟨entrant,tag,method,input,nextState,charge,run,gap⟩
  obtain ⟨simulation⟩ := baseline.2
  obtain ⟨nextState',charge',matched,_,le⟩ := simulation.calls (simulation.initial entrant) run
  exact gap ⟨simulation.translateMethod tag method,nextState',charge',matched,le⟩

end Baseline

/-- After the root lessons, every prescribed method is total at its selected task. -/
theorem passNode_total {tags finiteTags live next finiteNext child state charge log}
    {limit : Limit K (fun tag => (tasks tag).Input) (Demand.node (C := Continuation) tags finiteTags live next finiteNext child)}
    {fee : At (.node tags finiteTags live next finiteNext child) → K}
    {plan : Prescription V M (Demand.node (C := Continuation) tags finiteTags live next finiteNext child)}
    (pass : PassNode cost (compile candidate) (.node tags finiteTags live next finiteNext child) limit fee plan state charge log) :
    ∃ nextState totalCharge, Study cost (compile candidate) plan.1 state (cost.add charge (fee .root)) = some (nextState,totalCharge) ∧
      ∀ tag ht, TotalAt candidate.interp nextState tag (plan.2.1 tag ht) := by
  obtain ⟨nextState,totalCharge,fold,calls⟩ := pass
  refine ⟨nextState,totalCharge,fold,fun tag ht => ?_⟩
  obtain ⟨i₀⟩ := (tasks tag).inhabited
  obtain ⟨_,_,eq,_⟩ := calls tag ht i₀
  refine ⟨((exact_call candidate.interp).mp eq).1,fun input => ?_⟩
  obtain ⟨nextState',u,run,_⟩ := calls tag ht input
  obtain ⟨y,out,ok⟩ := ((exact_call candidate.interp).mp run).2
  exact ⟨y,nextState',u,out,ok⟩

/-- At each occupied view, a passing plan reaches total methods for every entrant at that view. -/
theorem pass_total {cohort bound tags finiteTags live next finiteNext child}
    {limit : Limit K (fun tag => (tasks tag).Input) (Demand.node (C := Continuation) tags finiteTags live next finiteNext child)}
    (pass : Pass cost peak (compile candidate) cohort (.node tags finiteTags live next finiteNext child) limit bound) :
    ∀ observation, (∃ entrant, cohort entrant ∧ view entrant = observation) →
      ∃ plan : Prescription V M (.node tags finiteTags live next finiteNext child), candidate.allowed observation _ plan ∧
        ∀ entrant, cohort entrant → view entrant = observation →
          ∃ nextState totalCharge, Study cost (compile candidate) plan.1 (candidate.init entrant) (cost.add cost.zero (candidate.fee observation _ plan .root)) =
            some (nextState,totalCharge) ∧ ∀ tag ht, TotalAt candidate.interp nextState tag (plan.2.1 tag ht) := by
  intro observation occupied
  obtain ⟨plan,allowed,plays⟩ := pass observation occupied
  exact ⟨plan,allowed,fun entrant he hx => passNode_total cost candidate (plays ⟨entrant,he⟩ hx).1⟩

/-- Removing calls preserves bounded reachability exactly when the removed edges reach no additional states. -/
theorem reach_restriction_iff {I : T → Type} (ops restricted : Ops K Continuation view V S I M)
    (init : restricted.init = ops.init) (front : restricted.front = ops.front)
    (learn : restricted.learn = ops.learn)
    (retainsCalls : ∀ state tag method input nextState charge, restricted.call state tag method input = some (nextState,charge) →
      ops.call state tag method input = some (nextState,charge)) :
    (∀ entrant bound state, Reach cost peak ops entrant bound state ↔ Reach cost peak restricted entrant bound state) ↔
    (∀ entrant bound state tag method input nextState charge, Reach cost peak restricted entrant bound state → peak.fits charge bound →
      ops.call state tag method input = some (nextState,charge) → restricted.call state tag method input ≠ some (nextState,charge) →
      Reach cost peak restricted entrant bound nextState) := by
  classical
  constructor
  · intro equal entrant bound state tag method input nextState charge reached fits run _
    exact (equal entrant bound nextState).mp (.step ((equal entrant bound state).mpr reached) ⟨charge, fits, .inr ⟨tag,method,input,run⟩⟩)
  · intro closed entrant bound state
    constructor
    · intro reached
      induction reached with
      | start => rw [← init]; exact .start
      | @step state nextState _ edge ih =>
        obtain ⟨charge, fits, action⟩ := edge
        rcases action with ⟨a,opened,studied⟩ | ⟨tag,method,input,run⟩
        · exact .step ih ⟨charge, fits, .inl ⟨a,front.symm ▸ opened,learn.symm ▸ studied⟩⟩
        · by_cases kept : restricted.call state tag method input = some (nextState,charge)
          · exact .step ih ⟨charge, fits, .inr ⟨tag,method,input,kept⟩⟩
          · exact closed entrant bound state tag method input nextState charge ih fits run kept
    · intro reached
      induction reached with
      | start => rw [init]; exact .start
      | step _ edge ih =>
        obtain ⟨charge, fits, action⟩ := edge
        rcases action with ⟨a,opened,studied⟩ | ⟨tag,method,input,run⟩
        · exact .step ih ⟨charge, fits, .inl ⟨a,front ▸ opened,learn ▸ studied⟩⟩
        · exact .step ih ⟨charge, fits, .inr ⟨tag,method,input,retainsCalls _ _ _ _ _ _ run⟩⟩

/-- A port admits a pure solver exactly when each display has a submission accepted by its entire fibre. -/
theorem fibres {task : Task} (port : Port task) :
    (∃ solver : port.Display → port.Submission, ∀ input, task.accepts input (port.readout (solver (port.display input)))) ↔
    ∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission) := by
  constructor
  · exact fun ⟨solver,hf⟩ display => ⟨solver display, fun input witness => witness ▸ hf input⟩
  · exact fun witness => ⟨fun display => (witness display).choose, fun input => (witness (port.display input)).choose_spec input rfl⟩

/-- It suffices to check the occupied display fibres, since task inputs are inhabited. -/
theorem fibres_range_iff {task : Task} (port : Port task) :
    (∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) ↔
    (∀ display, (∃ input, port.display input = display) → ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) := by
  classical
  refine ⟨fun witness display _ => witness display, fun witness display => ?_⟩
  by_cases reached : ∃ input, port.display input = display
  · exact witness display reached
  · obtain ⟨i₀⟩ := task.inhabited
    obtain ⟨submission,_⟩ := witness (port.display i₀) ⟨i₀,rfl⟩
    exact ⟨submission,fun input eq => (reached ⟨input,eq⟩).elim⟩

section CostedSteps

variable (monoid : CostMonoid K)

variable {X Y Z Proposal : Type}

/-- A partial operation returns an output, the next state, and a charge. -/
abbrev Step (K State Input Output : Type) :=
  State → Input → Option (Output × State × K)

/-- Run the second operation after a successful first operation and add their charges. -/
def compose (first : Step K S X Y) (second : Step K S Y Z) : Step K S X Z := fun state input =>
  (first state input).bind fun (intermediate, nextState, firstCharge) =>
    (second nextState intermediate).map fun (output, finalState, secondCharge) =>
      (output, finalState, monoid.add firstCharge secondCharge)

/-- Linked preconditions and postconditions give a correct two-step operation and its combined charge. -/
theorem compose_sound (first : Step K S X Y) (second : Step K S Y Z)
    (entry : S → X → Prop) (secondDomain : S → Y → Prop) (firstLaw : S → X → Y → S → Prop)
    (secondLaw : S → Y → Z → S → Prop) (goal : S → X → Z → S → Prop)
    (firstSound : ∀ state input, entry state input → ∃ intermediate nextState firstCharge,
      first state input = some (intermediate, nextState, firstCharge) ∧
      firstLaw state input intermediate nextState)
    (secondSound : ∀ nextState intermediate, secondDomain nextState intermediate →
      ∃ output finalState secondCharge,
        second nextState intermediate = some (output, finalState, secondCharge) ∧
        secondLaw nextState intermediate output finalState)
    (link : ∀ state input intermediate nextState, entry state input →
      firstLaw state input intermediate nextState → secondDomain nextState intermediate ∧
        ∀ output finalState, secondLaw nextState intermediate output finalState →
          goal state input output finalState)
    {state input} (start : entry state input) :
    ∃ intermediate nextState firstCharge output finalState secondCharge,
      first state input = some (intermediate, nextState, firstCharge) ∧
      second nextState intermediate = some (output, finalState, secondCharge) ∧
      compose monoid first second state input =
        some (output, finalState, monoid.add firstCharge secondCharge) ∧
      goal state input output finalState := by
  obtain ⟨intermediate,nextState,firstCharge,e₁,h₁⟩ := firstSound state input start
  obtain ⟨domain,done⟩ := link state input intermediate nextState start h₁
  obtain ⟨output,finalState,secondCharge,e₂,h₂⟩ := secondSound nextState intermediate domain
  exact ⟨intermediate, nextState, firstCharge, output, finalState, secondCharge,
    e₁, e₂, by simp [compose, e₁, e₂], done output finalState h₂⟩

/-- Uniform correctness for all valid pure implementations forces the relational link. -/
theorem pure_compose_necessary {Input Intermediate Output : Type}
    {firstAccepts : Input → Intermediate → Prop} {secondAccepts : Intermediate → Output → Prop}
    {goal : Input → Output → Prop}
    (first : ∀ input, ∃ intermediate, firstAccepts input intermediate)
    (second : ∀ intermediate, ∃ output, secondAccepts intermediate output)
    (sound : ∀ (chooseIntermediate : Input → Intermediate) (chooseOutput : Intermediate → Output),
      (∀ input, firstAccepts input (chooseIntermediate input)) →
      (∀ intermediate, secondAccepts intermediate (chooseOutput intermediate)) →
      ∀ input, goal input (chooseOutput (chooseIntermediate input))) :
    ∀ input intermediate output,
      firstAccepts input intermediate → secondAccepts intermediate output → goal input output := by
  classical
  intro input intermediate output hm ho
  let chooseIntermediate := fun x => if x = input then intermediate else (first x).choose
  let chooseOutput := fun y => if y = intermediate then output else (second y).choose
  have hf (x) : firstAccepts x (chooseIntermediate x) := by
    by_cases h : x = input
    · simpa [chooseIntermediate,h] using hm
    · simpa [chooseIntermediate,h] using (first x).choose_spec
  have hg (y) : secondAccepts y (chooseOutput y) := by
    by_cases h : y = intermediate
    · simpa [chooseOutput,h] using ho
    · simpa [chooseOutput,h] using (second y).choose_spec
  simpa [chooseIntermediate,chooseOutput] using sound chooseIntermediate chooseOutput hf hg input

variable (attempt : Option Proposal × S × K) (check : S → Proposal → Option Y × S × K)

/-- Check a proposed answer in the post-attempt state and account for the check charge. -/
def screen : Option Y × S × K :=
  match attempt with
  | (none, nextState, charge) => (none, nextState, charge)
  | (some guess, nextState, charge) =>
    let (answer, finalState, checkCharge) := check nextState guess
    (answer, finalState, monoid.add charge checkCharge)
variable (fallback : S → Option (Y × S × K))

/-- Return an accepted answer or run the fallback from the post-screening state. -/
def recover : Option (Y × S × K) :=
  match screen monoid attempt check with
  | (some answer, nextState, charge) => some (answer, nextState, charge)
  | (none, nextState, charge) =>
    (fallback nextState).map fun (answer, finalState, fallbackCharge) =>
      (answer, finalState, monoid.add charge fallbackCharge)

/-- The accepted and fallback cases each establish the goal with their actual charges. -/
theorem recover_sound (goal : Y → S → Prop)
    (accept : ∀ answer nextState charge,
      screen monoid attempt check = (some answer, nextState, charge) → goal answer nextState)
    (retry : ∀ nextState charge, screen monoid attempt check = (none, nextState, charge) →
      ∃ fallbackAnswer finalState nextCharge,
        fallback nextState = some (fallbackAnswer, finalState, nextCharge) ∧ goal fallbackAnswer finalState) :
    ∃ answer finalState total,
      recover monoid attempt check fallback = some (answer, finalState, total) ∧ goal answer finalState ∧
      (screen monoid attempt check = (some answer, finalState, total) ∨ ∃ nextState charge nextCharge,
        screen monoid attempt check = (none, nextState, charge) ∧
        fallback nextState = some (answer, finalState, nextCharge) ∧ total = monoid.add charge nextCharge) := by
  obtain ⟨out,nextState,charge,h⟩ : ∃ out nextState charge, screen monoid attempt check = (out,nextState,charge) := ⟨_,_,_,rfl⟩
  cases out with
  | some answer => exact ⟨answer,nextState,charge,by simp [recover,h],accept answer nextState charge h,.inl h⟩
  | none =>
    obtain ⟨fallbackAnswer,finalState,nextCharge,eq,ok⟩ := retry nextState charge h
    exact ⟨fallbackAnswer, finalState, monoid.add charge nextCharge,
      by simp [recover, h, eq], ok, .inr ⟨nextState, charge, nextCharge, h, eq, rfl⟩⟩

/-- A declined proposal sends the attempt state and charge directly to fallback. -/
theorem recover_decline (check : S → Proposal → Option Y × S × K)
    {fallback : S → Option (Y × S × K)} {nextState fallbackAnswer finalState charge nextCharge}
    (run : fallback nextState = some (fallbackAnswer,finalState,nextCharge)) :
    recover monoid (none,nextState,charge) check fallback = some (fallbackAnswer,finalState,monoid.add charge nextCharge) := by
  simp [recover,screen,run]

/-- An accepted proposal returns the checker result and the attempt plus check charges. -/
theorem recover_accept {check : S → Proposal → Option Y × S × K}
    (fallback : S → Option (Y × S × K)) {guess nextState answer finalState charge nextCharge}
    (run : check nextState guess = (some answer,finalState,nextCharge)) :
    recover monoid (some guess,nextState,charge) check fallback = some (answer,finalState,monoid.add charge nextCharge) := by
  simp [recover,screen,run]

/-- A rejected proposal falls back from the checker state and pays all three charges. -/
theorem recover_reject {check : S → Proposal → Option Y × S × K}
    {fallback : S → Option (Y × S × K)} {guess nextState checkedState fallbackAnswer finalState charge nextCharge fallbackCharge}
    (run : check nextState guess = (none, checkedState, nextCharge))
    (retry : fallback checkedState = some (fallbackAnswer, finalState, fallbackCharge)) :
    recover monoid (some guess, nextState, charge) check fallback =
      some (fallbackAnswer, finalState, monoid.add (monoid.add charge nextCharge) fallbackCharge) := by
  simp [recover,screen,run,retry]

variable {tag : T} (encode : Step K S (ports tag).Display X) (core : Step K S X Y) (decode : Step K S Y (ports tag).Submission)

/-- Run the input conversion, solver, and output conversion in sequence. -/
def convert := compose monoid (compose monoid encode core) decode

/-- Correct conversions and a correct middle step produce an accepted task readout. -/
theorem convert_sound (solved : S → X → Y → S → Prop) (state : S) (input : (tasks tag).Input)
    (encodedRun : ∃ encoded encodedState encodeCharge,
      encode state ((ports tag).display input) = some (encoded, encodedState, encodeCharge))
    (solve : ∀ encoded encodedState encodeCharge,
      encode state ((ports tag).display input) = some (encoded, encodedState, encodeCharge) →
      ∃ answer solvedState solveCharge,
        core encodedState encoded = some (answer, solvedState, solveCharge) ∧
        solved encodedState encoded answer solvedState)
    (output : ∀ encoded encodedState encodeCharge answer solvedState,
      encode state ((ports tag).display input) = some (encoded, encodedState, encodeCharge) →
      solved encodedState encoded answer solvedState →
      ∃ submission finalState decodeCharge,
        decode solvedState answer = some (submission, finalState, decodeCharge) ∧
        (tasks tag).accepts input ((ports tag).readout submission)) :
    ∃ encoded encodedState encodeCharge answer solvedState solveCharge submission finalState decodeCharge,
      encode state ((ports tag).display input) = some (encoded, encodedState, encodeCharge) ∧
      core encodedState encoded = some (answer, solvedState, solveCharge) ∧
      decode solvedState answer = some (submission, finalState, decodeCharge) ∧
      convert monoid encode core decode state ((ports tag).display input) =
        some (submission, finalState, monoid.add (monoid.add encodeCharge solveCharge) decodeCharge) ∧
      (tasks tag).accepts input ((ports tag).readout submission) := by
  obtain ⟨encoded,encodedState,encodeCharge,ei⟩ := encodedRun
  obtain ⟨answer,solvedState,solveCharge,ec,hj⟩ := solve encoded encodedState encodeCharge ei
  obtain ⟨submission,finalState,decodeCharge,eo,ok⟩ := output encoded encodedState encodeCharge answer solvedState ei hj
  exact ⟨encoded, encodedState, encodeCharge, answer, solvedState, solveCharge,
    submission, finalState, decodeCharge, ei, ec, eo, by simp [convert, compose, ei, ec, eo], ok⟩

end CostedSteps

end Contracts
