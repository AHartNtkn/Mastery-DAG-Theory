import InkDAGSchedule

/-! A lower bound attained by freely chosen readouts with fixed input displays. -/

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

/-- A single stop vertex serves as the standing entry and has no prerequisites. -/
def stopOrganization (limits : Limits) : Organization limits where
  dag := ⟨[.stop], by simp, fun _ _ => False, fun _ _ h => h.elim,
    fun _ h => h, fun _ _ _ h _ => h⟩
  entry := .stop

private theorem prepares_stop (prices : Weights) {capacity : Nat} (fits : 1 ≤ capacity) :
    Prepares prices capacity (stopOrganization limits) (linkCharge prices) := by
  refine ⟨by simp [stopOrganization], ?_, fun _ => ⟨0, 0, 0⟩, ?_, ?_⟩
  · refine ⟨fun _ => ⟨0, fits⟩, ?_⟩
    intro first second _
    apply Subtype.ext
    have addresses : (stopOrganization limits).memory.addresses = [.active (.reply true)] := by
      simp [Organization.memory, stopOrganization, Memory.addresses, instructions, addressesAt, casesAt, enter, responseAddresses]
    have firstMember := first.property
    have secondMember := second.property
    simp only [addresses, List.mem_singleton] at firstMember secondMember
    exact firstMember.trans secondMember.symm
  · intro term member
    have equal : term = .stop := by simpa [stopOrganization] using member
    subst term
    exact .stop
  · have noInstallation : Installation.charge prices ([.stop] : List (Term limits)) =
        SkillCost.zero := by
      have noKeys : Installation.weight ([.stop] : List (Term limits)) = 0 := by
        rw [Installation.weight_of_nodup_keys]
        · rfl
        · exact List.nodup_nil
      simp [Installation.charge, noKeys, SkillCost.zero]
    change linkCharge prices = SkillCost.zero.add
      ((linkCharge prices).add (Installation.charge prices ([.stop] : List (Term limits))))
    rw [noInstallation]
    exact ((SkillCost.orderedCost.zero_add _).trans (SkillCost.orderedCost.add_zero _)).symm

private theorem submitted_stop (board : Board limits) :
    Submitted (stopOrganization limits).memory board [] board :=
  ⟨.stop, by simp [Organization.memory, stopOrganization], rfl, .refl _⟩

private theorem only_stop_submission {board output : Board limits} {trace : Trace}
    (submitted : Submitted (stopOrganization limits).memory board trace output) :
    trace = [] ∧ output = board := by
  obtain ⟨entry, _, linked, ran⟩ := submitted
  have equal : entry = .stop := (Option.some.inj linked).symm
  subst entry
  change Run (stopOrganization limits).memory (State.returned board true) trace
    (State.returned output true) at ran
  cases ran with
  | refl => exact ⟨rfl, rfl⟩
  | step next _ => exact (Step.not_returned next).elim

variable (inputs : ∀ tag, DataRepresentation (Input tag) (Board limits))

private theorem solves_stop (prices : Weights) (law : Overlap.Law) :
    Solves (fun tag => answerReadout (tasks tag) (inputs tag)) prices law
      (stopOrganization limits).memory := by
  intro tag display
  refine ⟨⟨.stop, by simp [Organization.memory, stopOrganization], rfl, .submit _⟩, ?_⟩
  intro trace output submitted
  obtain ⟨_, rfl⟩ := only_stop_submission submitted
  apply ((answerReadout (tasks tag) (inputs tag)).accepts_readout_iff display display.val).2
  refine ⟨(tasks tag |>.total ((inputs tag).abstractInput display)).choose, ?_,
    (tasks tag |>.total ((inputs tag).abstractInput display)).choose_spec⟩
  unfold answerReadout
  exact dite_eq_left display.property

private theorem checks_stop (prices : Weights) (law : Overlap.Law) :
    checks (fun tag => answerReadout (tasks tag) (inputs tag)) prices law
      (stopOrganization limits).memory (linkCharge prices) = fun point => point.2 = linkCharge prices := by
  funext point
  apply propext
  rcases point with ⟨⟨tag, input⟩, actual⟩
  constructor
  · rintro ⟨display, trace, output, _, submitted, rfl⟩
    obtain ⟨rfl, _⟩ := only_stop_submission submitted
    exact SkillCost.orderedCost.add_zero _
  · intro equal
    obtain ⟨display, decodes⟩ := (inputs tag).covers input
    exact ⟨display, [], display.val, decodes, submitted_stop display.val,
      equal.trans (SkillCost.orderedCost.add_zero _).symm⟩

private theorem link_le_preparation {prices : Weights} {capacity : Nat}
    {organization : Organization limits} {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation) :
    SkillCost.le (linkCharge prices) preparation := by
  obtain ⟨order, enumerates, ordered⟩ := organization.dag.exists_linear_extension
  have scheduled := prepared.schedule_of_linear_extension enumerates ordered
  obtain ⟨work, peak⟩ := scheduled.entry_paid rfl (by simp)
  exact ⟨work, peak, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem baseline_check
    (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    {prices : Weights} {law : Overlap.Law} {capacity : Nat} {organization : Organization limits}
    {footprint : Check Input → Prop}
    (feasible : Feasible representations prices law capacity organization footprint)
    (request : Sigma Input) :
    ∃ actual, footprint (request, actual) ∧ SkillCost.le (linkCharge prices) actual := by
  obtain ⟨preparation, prepared, solves, rfl⟩ := feasible
  rcases request with ⟨tag, input⟩
  obtain ⟨display, decodes⟩ := (representations tag).covers input
  obtain ⟨entry, known, linked, finishes⟩ := (solves tag display).1
  obtain ⟨trace, output, ran⟩ := finishes.some_submission
  let execution := charge prices law trace
  let executionCost : SkillCost := ⟨0, 0, execution.work, execution.live, execution.marks⟩
  refine ⟨preparation.add executionCost, ⟨display, trace, output, decodes, ⟨entry, known, linked, ran⟩, rfl⟩, ?_⟩
  have bound := SkillCost.orderedCost.add_le_add (link_le_preparation prepared)
    (SkillCost.orderedCost.zero_le executionCost)
  rw [SkillCost.orderedCost.add_zero] at bound
  exact bound

/-- For any semantic family and supplied input representations, a choice of readouts
retaining all input representations gives the stop organization the exact link-only
footprint at every price and recognition law whenever one slot fits. The same readouts
robustly dominate every organization under every representation of the same tasks. -/
theorem answer_readouts_make_stop_least :
    ∃ representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits),
      (∀ tag, (representations tag).toDataRepresentation = inputs tag) ∧
      ∀ capacity, 1 ≤ capacity →
        (∀ prices law, Feasible representations prices law capacity (stopOrganization limits)
          (fun point => point.2 = linkCharge prices)) ∧
        ∀ (baselineRepresentations : ∀ tag,
            Representation (tasks tag) (Board limits) (Board limits))
          (baseline : Organization limits),
          Dominates representations baselineRepresentations capacity (stopOrganization limits) baseline := by
  refine ⟨fun tag => answerReadout (tasks tag) (inputs tag), fun _ => rfl, ?_⟩
  intro capacity fits
  have feasible prices law : Feasible (fun tag => answerReadout (tasks tag) (inputs tag))
      prices law capacity (stopOrganization limits) (fun point => point.2 = linkCharge prices) :=
    ⟨linkCharge prices, prepares_stop prices fits, solves_stop inputs prices law,
      (checks_stop inputs prices law).symm⟩
  refine ⟨feasible, ?_⟩
  intro baselineRepresentations baseline prices law footprint baselineFeasible
  refine ⟨_, feasible prices law, ?_⟩
  rintro ⟨request, actual⟩ (rfl : actual = linkCharge prices)
  obtain ⟨baselineCost, checked, within⟩ := baseline_check baselineRepresentations baselineFeasible request
  exact ⟨(request, baselineCost), checked, rfl, within⟩

end Ink.Control.DAG.ReadoutControl
