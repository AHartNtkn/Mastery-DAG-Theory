import Order
import Comparison
import DataRepresentation
open Order Comparison

/-! Task correctness, board representations, and checked assessment calls. -/

namespace Contracts

/-- A task has inhabited inputs and accepts at least one output for each input. -/
structure Task (Input Output : Type) where
  inhabited : Nonempty Input
  accepts : Input → Output → Prop
  total : ∀ input, ∃ output, accepts input output

/-- A decoded result is accepted when it supplies an accepted semantic output. -/
def Task.decoded {Input Output : Type} (task : Task Input Output) : Task Input (Option Output) where
  inhabited := task.inhabited
  accepts input result := ∃ output, result = some output ∧ task.accepts input output
  total input := by
    obtain ⟨output, accepted⟩ := task.total input
    exact ⟨some output, output, rfl, accepted⟩

/-- A failed decode supplies no acceptable output. -/
theorem Task.decoded_rejects_none {Input Output : Type} (task : Task Input Output) (input : Input) :
    ¬ task.decoded.accepts input none := by
  rintro ⟨_, failed, _⟩
  cases failed

/-- The fixed display and readout through which a method encounters a task. -/
structure Port {Input Output : Type} (task : Task Input Output) (Display Submission : Type) where
  display : Input → Display
  readout : Submission → Output

/-- A task interface presents represented inputs and partially decodes submissions.
Only valid inputs must be presented. A method need only produce some accepted
output for each input, so representing every semantic output is unnecessary. -/
structure Representation {Input Output : Type} (task : Task Input Output)
    (Display Submission : Type) extends DataRepresentation Input Display where
  abstractOutput : Submission → Option Output

namespace Representation

variable {Input Output Display Submission : Type} {task : Task Input Output}
  (representation : Representation task Display Submission)

/-- The inputs of a represented task are all valid displays. -/
abbrev ValidDisplay := {display // representation.valid display}

/-- Correctness on a concrete display is semantic correctness after abstraction.
A malformed submission has no abstract output and cannot be accepted. -/
def concreteTask : Task representation.ValidDisplay (Option Output) where
  inhabited := by
    obtain ⟨input⟩ := task.inhabited
    obtain ⟨display, _⟩ := representation.covers input
    exact ⟨display⟩
  accepts display := task.decoded.accepts (representation.abstractInput display)
  total display := task.decoded.total (representation.abstractInput display)

/-- The assessment interface presents the actual display and interprets the submission. -/
def port : Port representation.concreteTask Display Submission where
  display := Subtype.val
  readout := representation.abstractOutput

/-- A concrete submission is accepted exactly when it decodes to an accepted semantic output. -/
theorem accepts_readout_iff (display : representation.ValidDisplay) (submission : Submission) :
    representation.concreteTask.accepts display (representation.abstractOutput submission) ↔
      ∃ output, representation.abstractOutput submission = some output ∧
        task.accepts (representation.abstractInput display) output :=
  Iff.rfl

/-- An injective display function defines a representation with exactly its image as valid displays. -/
noncomputable def ofDisplay (task : Task Input Output) (display : Input → Display)
    (injective : ∀ {first second}, display first = display second → first = second)
    (readout : Submission → Option Output) : Representation task Display Submission where
  toDataRepresentation := DataRepresentation.ofEncoding display injective
  abstractOutput := readout

/-- Encode an input in the representation induced by an injective display. -/
def encode {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (input : Input) :
    (ofDisplay task display injective readout).ValidDisplay :=
  ⟨display input, by exact ⟨input, rfl⟩⟩

/-- Decoding an encoded input recovers its semantic value. -/
theorem abstractInput_encode {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (input : Input) :
    (ofDisplay task display injective readout).abstractInput (encode (task := task) input) = input :=
  injective (encode (task := task) (injective := injective) (readout := readout) input).property.choose_spec

/-- Encoding a decoded valid display recovers that display. -/
theorem encode_abstractInput {display : Input → Display}
    {injective : ∀ {first second}, display first = display second → first = second}
    {readout : Submission → Option Output} (board : (ofDisplay task display injective readout).ValidDisplay) :
    encode (task := task) ((ofDisplay task display injective readout).abstractInput board) = board :=
  Subtype.ext board.property.choose_spec

end Representation

variable {Charge Bound Tag State Entrant Observation Lesson Continuation : Type} {Input Output Display Submission : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {Method : Tag → Type}

/-- A mastery state licenses methods and determines their submissions and charges. -/
structure Interpreter (Charge : Type) (ports : ∀ tag, Port (tasks tag) (Display tag) (Submission tag))
    (State : Type) (Method : Tag → Type) where
  use : State → (tag : Tag) → Method tag → Prop
  run : State → (tag : Tag) → Method tag → Display tag → Option (Submission tag × Charge)

variable {ports : ∀ tag, Port (tasks tag) (Display tag) (Submission tag)}
  (interpreter : Interpreter Charge ports State Method)

open Classical in
/-- Return the charge only for a licensed run with an accepted readout. -/
noncomputable def call (state : State) (tag : Tag) (method : Method tag) (input : Input tag) : Option Charge :=
  if interpreter.use state tag method then
    match interpreter.run state tag method ((ports tag).display input) with
    | some (submission, charge) =>
      if (tasks tag).accepts input ((ports tag).readout submission) then
        some charge
      else none
    | none => none
  else none

/-- An admitted call has a licensed, successful run whose readout solves the task. -/
theorem exact_call {state tag method input charge} :
    call interpreter state tag method input = some charge ↔
      interpreter.use state tag method ∧ ∃ submission,
        interpreter.run state tag method ((ports tag).display input) =
          some (submission, charge) ∧
        (tasks tag).accepts input ((ports tag).readout submission) := by
  unfold call
  split <;> grind

/-- A method is licensed and solves every input of the task from this state. -/
def TotalAt (state : State) (tag : Tag) (method : Method tag) : Prop :=
  interpreter.use state tag method ∧ ∀ input, ∃ submission charge,
    interpreter.run state tag method ((ports tag).display input) =
      some (submission, charge) ∧
    (tasks tag).accepts input ((ports tag).readout submission)
open Classical in
/-- When all licensed methods are total, admission only needs the license check. -/
theorem total_call
    (all : ∀ state tag method, interpreter.use state tag method → TotalAt interpreter state tag method)
    (state tag method input) :
    call interpreter state tag method input = if interpreter.use state tag method then
      (interpreter.run state tag method ((ports tag).display input)).map Prod.snd else none := by
  by_cases licensed : interpreter.use state tag method
  · obtain ⟨submission, charge, run, ok⟩ := (all state tag method licensed).2 input
    simp [call, licensed, run, ok]
  · simp [call, licensed]

/-- Learning transitions and a method interpreter that uses the common task ports. -/
structure PortCandidate (Charge : Type) (ports : ∀ tag, Port (tasks tag) (Display tag) (Submission tag))
    (Entrant Lesson State : Type) (Method : Tag → Type) where
  interp : Interpreter Charge ports State Method
  init : Entrant → State
  front : State → Lesson → Prop
  learn : State → Lesson → Option (State × Charge)
  learn_front : ∀ state lesson nextState charge, learn state lesson = some (nextState, charge) → front state lesson

variable {view : Entrant → Observation}

/-- Use checked task calls as the call operation for comparison. -/
noncomputable def compile (candidate : PortCandidate Charge ports Entrant Lesson State Method) :
    Ops Charge Entrant Lesson State Input Method :=
  ⟨candidate.init, candidate.front, candidate.learn, candidate.learn_front,
    call candidate.interp⟩

variable (cost : OrderedCost Charge) (peak : PeakBound cost Bound)
  (candidate : PortCandidate Charge ports Entrant Lesson State Method)

-- The test packages a cohort, an intrinsic demand, its limit, and an optional peak cap.
private abbrev PortTest (Input : Tag → Type) (Entrant Continuation Charge Bound : Type) :=
  (Entrant → Prop) × (demand : Demand Tag Continuation) ×
    (Limit Charge Input demand × Option Bound)

private def passesTest (candidate : PortCandidate Charge ports Entrant Lesson State Method)
    (tests : (cohort : Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit Charge Input demand → Option Bound → Prop) :
    PortTest Input Entrant Continuation Charge Bound → Prop :=
  fun ⟨cohort, demand, limit, bound⟩ =>
    tests cohort demand limit bound ∧ Pass cost peak (view := view) (compile candidate) cohort demand limit bound

variable {tests : (cohort : Entrant → Prop) → (demand : Demand Tag Continuation) →
  Limit Charge Input demand → Option Bound → Prop}

/-- Every admitted test passed by the baseline is passed by the candidate. -/
def PortDominates {TargetLesson TargetState : Type} {TargetMethod : Tag → Type}
    (candidate : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod)
    (baseline : PortCandidate Charge ports Entrant Lesson State Method)
    (tests : (cohort : Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit Charge Input demand → Option Bound → Prop) : Prop :=
  passesTest cost peak (view := view) candidate tests ≽ passesTest cost peak (view := view) baseline tests

/-- Dominance with an admitted test passed only by the candidate. -/
def PortStrictDominates {TargetLesson TargetState : Type} {TargetMethod : Tag → Type}
    (candidate : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod)
    (baseline : PortCandidate Charge ports Entrant Lesson State Method)
    (tests : (cohort : Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit Charge Input demand → Option Bound → Prop) : Prop :=
  passesTest cost peak (view := view) candidate tests ≻ passesTest cost peak (view := view) baseline tests

/-- A candidate dominates itself on any test class. -/
theorem portDominates_refl : PortDominates cost peak (view := view) candidate candidate tests := dominates_refl

/-- Inclusion of admitted passes composes across candidates. -/
theorem portDominates_trans {TargetLesson TargetState CandidateLesson CandidateState : Type} {TargetMethod CandidateMethod : Tag → Type}
    {baseline : PortCandidate Charge ports Entrant Lesson State Method}
    {intermediate : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod}
    {candidate : PortCandidate Charge ports Entrant CandidateLesson CandidateState CandidateMethod}
    (forward : PortDominates cost peak (view := view) candidate intermediate tests)
    (backward : PortDominates cost peak (view := view) intermediate baseline tests) :
    PortDominates cost peak (view := view) candidate baseline tests :=
  dominates_trans forward backward

/-- No admitted test separates a candidate from itself. -/
theorem portStrictDominates_irrefl : ¬ PortStrictDominates cost peak (view := view) candidate candidate tests :=
  strictDominates_irrefl

/-- Strict dominance composes across three candidates. -/
theorem portStrictDominates_trans {TargetLesson TargetState CandidateLesson CandidateState : Type} {TargetMethod CandidateMethod : Tag → Type}
    {baseline : PortCandidate Charge ports Entrant Lesson State Method}
    {intermediate : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod}
    {candidate : PortCandidate Charge ports Entrant CandidateLesson CandidateState CandidateMethod}
    (forward : PortStrictDominates cost peak (view := view) candidate intermediate tests)
    (backward : PortStrictDominates cost peak (view := view) intermediate baseline tests) :
    PortStrictDominates cost peak (view := view) candidate baseline tests :=
  strictDominates_trans forward backward

section Baseline

variable {TargetLesson TargetState : Type} {TargetMethod : Tag → Type} {target : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod}

/-- A fixed method translation matches each entry-state call at no greater charge. -/
structure EmptySimulation (cost : OrderedCost Charge) (target : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod)
    (candidate : PortCandidate Charge ports Entrant Lesson State Method) where
  translateMethod : ∀ tag, Method tag → TargetMethod tag
  calls : ∀ {entrant tag method input charge},
    call candidate.interp (candidate.init entrant) tag method input = some charge →
    ∃ targetCharge, call target.interp (target.init entrant) tag (translateMethod tag method) input =
      some targetCharge ∧ cost.le targetCharge charge

/-- Each candidate matches the other’s entry-state calls by a fixed method translation. -/
def SharedBaseline (cost : OrderedCost Charge) (target : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod)
    (candidate : PortCandidate Charge ports Entrant Lesson State Method) : Prop :=
  Nonempty (EmptySimulation cost target candidate) ∧ Nonempty (EmptySimulation cost candidate target)

private theorem uses_map_nil {demand : Demand Tag Continuation}
    (translateMethod : ∀ tag, Method tag → TargetMethod tag)
    (plan : Prescription Lesson Method demand) (lesson : TargetLesson) :
    ¬ Uses lesson demand (Prescription.map (fun _ => []) translateMethod demand plan) := by
  induction demand with
  | node tags live next child ih =>
    obtain ⟨_, _, continuations⟩ := plan
    rintro (mem | ⟨tag, taskOffered, branch, branchOffered, used⟩)
    · simp at mem
    · exact ih tag taskOffered branch branchOffered (continuations tag taskOffered branch branchOffered) used

/-- A fixed call simulation transports every downward test when no lesson can be taken at entry. -/
theorem EmptySimulation.dominates
    {candidate : PortCandidate Charge ports Entrant Lesson State Method}
    (simulation : EmptySimulation cost target candidate)
    (noEntryLesson : ∀ entrant lesson, candidate.learn (candidate.init entrant) lesson = none)
    (down : ∀ cohort demand limit bound, tests cohort demand limit bound → Downward cost limit) :
    PortDominates cost peak (view := view) target candidate tests := by
  rintro ⟨cohort, demand, limit, bound⟩ ⟨test, pass⟩
  refine ⟨test, ?_⟩
  apply pass_transport_blocks cost peak (view := view) (sourceOps := compile candidate) (targetOps := compile target)
    (fun tag => (tasks tag).inhabited) simulation.translateMethod (within := fun _ => True) (chargeRel := cost.le)
    (relatedStates := fun state targetState =>
      ∃ entrant, state = candidate.init entrant ∧ targetState = target.init entrant) (lessonBlock := fun _ => [])
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) ?_ cost.add_le_add ?_ ?_
    (fun entrant _ => ⟨entrant, rfl, rfl⟩) (cost.le_refl _) ?_ pass
  · intro position l _ _ le check
    exact ⟨down cohort demand limit bound test position l le check.1, fun ceiling eq => peak.fits_le le (check.2 ceiling eq)⟩
  · rintro _ _ lesson _ _ _ _ ⟨entrant, rfl, rfl⟩ learn _ _
    simp [compile, noEntryLesson entrant lesson] at learn
  · rintro _ _ _ _ _ _ ⟨entrant, rfl, rfl⟩ run _
    exact simulation.calls run
  · intro _ _ plan _ _ _ _ _ _
    exact ⟨fun _ => True, trivial, fun _ _ _ _ => trivial,
      fun _ _ lesson used => (uses_map_nil simulation.translateMethod plan lesson used).elim⟩

/-- Mutual baseline simulation gives the same admitted passes for no-lesson courses and downward limits. -/
theorem empty_dag_tie_of_shared_baseline (baseline : SharedBaseline cost target candidate)
    (targetEmpty : ∀ state lesson, target.learn state lesson = none)
    (candidateEmpty : ∀ state lesson, candidate.learn state lesson = none)
    (down : ∀ cohort demand limit bound, tests cohort demand limit bound → Downward cost limit) :
    PortDominates cost peak (view := view) target candidate tests ∧ PortDominates cost peak (view := view) candidate target tests := by
  obtain ⟨⟨forward⟩, ⟨backward⟩⟩ := baseline
  exact ⟨EmptySimulation.dominates cost peak forward (fun entrant => candidateEmpty (candidate.init entrant)) down,
    EmptySimulation.dominates cost peak backward (fun entrant => targetEmpty (target.init entrant)) down⟩

/-- An initial call available only on one side at its cost is an oracle gap. -/
def OracleGap (cost : OrderedCost Charge) (target : PortCandidate Charge ports Entrant TargetLesson TargetState TargetMethod)
    (candidate : PortCandidate Charge ports Entrant Lesson State Method) : Prop :=
  ∃ entrant tag method input charge,
    call target.interp (target.init entrant) tag method input = some charge ∧
    ¬ ∃ otherMethod otherCharge,
      call candidate.interp (candidate.init entrant) tag otherMethod input =
        some otherCharge ∧ cost.le otherCharge charge

/-- Baseline simulation covers every initial call at a charge no greater than the original. -/
theorem no_oracle_gap_of_shared_baseline (baseline : SharedBaseline cost target candidate) :
    ¬ OracleGap cost target candidate := by
  rintro ⟨entrant, tag, method, input, charge, run, gap⟩
  obtain ⟨simulation⟩ := baseline.2
  obtain ⟨targetCharge, matched, le⟩ := simulation.calls run
  exact gap ⟨simulation.translateMethod tag method, targetCharge, matched, le⟩

end Baseline

/-- After the root lessons, every prescribed method is total at its selected task. -/
theorem passNode_total {tags live next child state charge log}
    {limit : Limit Charge Input (Demand.node (Continuation := Continuation) tags live next child)}
    {plan : Prescription Lesson Method (Demand.node (Continuation := Continuation) tags live next child)}
    (pass : PassNode cost (compile candidate) (.node tags live next child) limit plan state charge log) :
    ∃ nextState totalCharge, Study cost (compile candidate) plan.1 state charge = some (nextState, totalCharge) ∧
      ∀ tag ht, TotalAt candidate.interp nextState tag (plan.2.1 tag ht) := by
  obtain ⟨nextState, totalCharge, fold, calls⟩ := pass
  refine ⟨nextState, totalCharge, fold, fun tag ht => ?_⟩
  obtain ⟨i₀⟩ := (tasks tag).inhabited
  obtain ⟨_, eq, _⟩ := calls tag ht i₀
  refine ⟨((exact_call candidate.interp).mp eq).1, fun input => ?_⟩
  obtain ⟨callCharge, run, _⟩ := calls tag ht input
  obtain ⟨submission, execution, accepted⟩ := ((exact_call candidate.interp).mp run).2
  exact ⟨submission, callCharge, execution, accepted⟩

/-- At each occupied view, a passing plan reaches total methods for every entrant at that view. -/
theorem pass_total {cohort bound tags live next child}
    {limit : Limit Charge Input (Demand.node (Continuation := Continuation) tags live next child)}
    (pass : Pass cost peak (view := view) (compile candidate) cohort (.node tags live next child) limit bound) :
    ∀ observation, (∃ entrant, cohort entrant ∧ view entrant = observation) →
      ∃ plan : Prescription Lesson Method (.node tags live next child),
        ∀ entrant, cohort entrant → view entrant = observation →
          ∃ nextState totalCharge, Study cost (compile candidate) plan.1 (candidate.init entrant) cost.zero =
            some (nextState, totalCharge) ∧ ∀ tag ht, TotalAt candidate.interp nextState tag (plan.2.1 tag ht) := by
  intro observation occupied
  obtain ⟨plan, plays⟩ := pass observation occupied
  exact ⟨plan, fun entrant he hx => passNode_total cost candidate (plays ⟨entrant, he⟩ hx).1⟩

/-- A port admits a pure solver exactly when each display has a submission accepted by its entire fibre. -/
theorem fibres {Input Output Display Submission : Type} {task : Task Input Output} (port : Port task Display Submission) :
    (∃ solver : Display → Submission, ∀ input, task.accepts input (port.readout (solver (port.display input)))) ↔
    ∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission) := by
  constructor
  · exact fun ⟨solver, hf⟩ display => ⟨solver display, fun input witness => witness ▸ hf input⟩
  · exact fun witness => ⟨fun display => (witness display).choose, fun input => (witness (port.display input)).choose_spec input rfl⟩

/-- It suffices to check the occupied display fibres, since task inputs are inhabited. -/
theorem fibres_range_iff {Input Output Display Submission : Type} {task : Task Input Output} (port : Port task Display Submission) :
    (∀ display, ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) ↔
    (∀ display, (∃ input, port.display input = display) → ∃ submission, ∀ input, port.display input = display → task.accepts input (port.readout submission)) := by
  classical
  refine ⟨fun witness display _ => witness display, fun witness display => ?_⟩
  by_cases reached : ∃ input, port.display input = display
  · exact witness display reached
  · obtain ⟨i₀⟩ := task.inhabited
    obtain ⟨submission, _⟩ := witness (port.display i₀) ⟨i₀, rfl⟩
    exact ⟨submission, fun input eq => (reached ⟨input, eq⟩).elim⟩

end Contracts
