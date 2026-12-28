import InkDAG

/-! Why a verdict accepts no reader of answers. A freely chosen reader lets a repertoire of `stop`
alone teach any tasks at no effort. On a worksheet it teaches only what the
sheet and its notations give away. -/

set_option autoImplicit false

namespace Ink.Control.DAG.ReadoutControl

open Contracts SkillModel Study

variable {limits : Limits} {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}

open Classical in
/-- The original input boards are retained. On them the readout supplies a correct answer. -/
private noncomputable def answerReadout {Input Output : Type}
    (task : Task Input Output) (inputs : DataRepresentation Input (Board limits)) :
    Representation task (Board limits) (Board limits) where
  toDataRepresentation := inputs
  abstractOutput board := if valid : inputs.valid board then
    some (task.total (inputs.abstractInput ⟨board, valid⟩)).choose else none

/-- A single stop vertex has no prerequisites. -/
def stopOrganization (limits : Limits) : Organization limits where
  vertices := [.stop]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ h => h.elim
  irrefl := fun _ h => h
  trans := fun _ _ _ h _ => h

private theorem prepares_stop : Prepares (stopOrganization limits) ⟨0, 0⟩ := by
  refine ⟨fun _ => 0, fun term member => ?_, rfl⟩
  obtain rfl : term = .stop := by simpa [stopOrganization] using member
  exact ⟨[], .stop, rfl⟩

private theorem only_stop_submission {board output : Board limits} {trace : Trace}
    (submitted : Submitted ((stopOrganization limits).memory .stop) board trace output) :
    trace = [] ∧ output = board := by
  obtain ⟨entry, _, linked, ran⟩ := submitted
  have equal : entry = .stop := (Option.some.inj linked).symm
  subst entry
  change Run ((stopOrganization limits).memory .stop) (State.returned board true) trace
    (State.returned output true) at ran
  cases ran with
  | refl => exact ⟨rfl, rfl⟩
  | step next _ => exact (Step.not_returned next).elim

variable (inputs : ∀ tag, DataRepresentation (Input tag) (Board limits))

/-- For any tasks and any way of setting the questions, some reader lets the stop organization
teach them all at no effort. -/
theorem free_reader_lets_stop_teach :
    ∃ representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits),
      (∀ tag, (representations tag).toDataRepresentation = inputs tag) ∧
      Teaches representations (stopOrganization limits) ∧
      Prepares (stopOrganization limits) ⟨0, 0⟩ := by
  refine ⟨fun tag => answerReadout (tasks tag) (inputs tag), fun _ => rfl, ?_, prepares_stop⟩
  refine fun tag => ⟨.stop, List.mem_cons_self, fun display => ⟨.submit _, ?_⟩⟩
  intro trace output submitted
  obtain ⟨rfl, rfl⟩ := only_stop_submission submitted
  apply ((answerReadout (tasks tag) (inputs tag)).accepts_readout_iff display display.val).2
  refine ⟨(tasks tag |>.total ((inputs tag).abstractInput display)).choose, ?_,
    (tasks tag |>.total ((inputs tag).abstractInput display)).choose_spec⟩
  unfold answerReadout
  exact dite_eq_left display.property

/-- On a worksheet the stop organization teaches a task only when every sheet already gives a
right answer as it is set. -/
theorem stop_teaches_only {content : Content Input Output}
    {presentation : Presentation limits tasks content}
    (teaches : TeachesIn presentation (stopOrganization limits)) (tag : Tag)
    {input : Input tag} {board : Board limits} (sets : (presentation.sheet tag).Sets input board) :
    ∃ output, (tasks tag).accepts input output ∧ (presentation.sheet tag).Gives board output := by
  obtain ⟨method⟩ := teaches
  obtain ⟨member, performs⟩ := method.solves tag
  generalize method.solve tag = entry at member performs
  obtain rfl : entry = .stop := by simpa [stopOrganization] using member
  let display : (presentation.sheet tag).representation.ValidDisplay := ⟨board, input, sets⟩
  obtain ⟨output, read, accepted⟩ := ((performs display).2 [] board
    ⟨.stop, List.mem_cons_self, rfl, .refl _⟩)
  have means : (presentation.sheet tag).representation.abstractInput display = input :=
    (presentation.sheet tag).abstractInput_eq display sets
  change (tasks tag).accepts ((presentation.sheet tag).representation.abstractInput display) output at accepted
  exact ⟨output, means ▸ accepted, (presentation.sheet tag).gives_of_abstractOutput read⟩

end Ink.Control.DAG.ReadoutControl
