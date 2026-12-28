import InkDAG

/-! Freely chosen readouts let a repertoire of `stop` alone teach any tasks at no effort. -/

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

private theorem prepares_stop (prices : Weights) {capacity : Nat} (fits : 1 ≤ capacity) :
    Prepares prices capacity (stopOrganization limits) SkillCost.zero := by
  refine ⟨⟨fun _ => ⟨0, fits⟩, ?_⟩, fun _ => 0, ?_, rfl⟩
  · intro first second _
    apply Subtype.ext
    have addresses : (⟨(stopOrganization limits).vertices, none⟩ : Memory limits).addresses =
        [.active (.reply true)] := by
      simp [stopOrganization, Memory.addresses, instructions, addressesAt, casesAt, enter, responseAddresses]
    have firstMember := first.property
    have secondMember := second.property
    simp only [addresses, List.mem_singleton] at firstMember secondMember
    exact firstMember.trans secondMember.symm
  · intro term member
    have equal : term = .stop := by simpa [stopOrganization] using member
    subst term
    exact ⟨[], 0, 0, .stop, by simp [Installation.unmastered]⟩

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

/-- For any semantic family and supplied input representations, a choice of readouts retaining
all input representations lets the stop organization teach the family at no effort, whenever one
slot fits and the standard admits an empty execution. The same readouts robustly dominate every
organization under every representation of the same tasks. -/
theorem answer_readouts_make_stop_least (standard : Standard Input)
    (admits : ∀ tag input, standard tag input []) :
    ∃ representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits),
      (∀ tag, (representations tag).toDataRepresentation = inputs tag) ∧
      ∀ capacity, 1 ≤ capacity →
        (∀ prices, Achieves representations standard prices capacity (stopOrganization limits)
          SkillCost.zero) ∧
        ∀ (baselineRepresentations : ∀ tag,
            Representation (tasks tag) (Board limits) (Board limits))
          (baseline : Organization limits),
          Dominates representations baselineRepresentations standard capacity
            (stopOrganization limits) baseline := by
  refine ⟨fun tag => answerReadout (tasks tag) (inputs tag), fun _ => rfl, ?_⟩
  intro capacity fits
  have teaches : Teaches (fun tag => answerReadout (tasks tag) (inputs tag)) standard
      (stopOrganization limits) := by
    refine fun tag => ⟨.stop, List.mem_cons_self, fun display => ⟨.submit _, ?_⟩⟩
    intro trace output submitted
    obtain ⟨rfl, rfl⟩ := only_stop_submission submitted
    refine ⟨?_, admits tag _⟩
    apply ((answerReadout (tasks tag) (inputs tag)).accepts_readout_iff display display.val).2
    refine ⟨(tasks tag |>.total ((inputs tag).abstractInput display)).choose, ?_,
      (tasks tag |>.total ((inputs tag).abstractInput display)).choose_spec⟩
    unfold answerReadout
    exact dite_eq_left display.property
  exact ⟨fun prices => ⟨teaches, _, prepares_stop prices fits, SkillCost.orderedCost.le_refl _⟩,
    fun _ _ prices budget _ => ⟨teaches, _, prepares_stop prices fits, SkillCost.orderedCost.zero_le budget⟩⟩

end Ink.Control.DAG.ReadoutControl
