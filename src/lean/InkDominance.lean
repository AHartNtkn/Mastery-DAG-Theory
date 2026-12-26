import InkReplacement

/-! Full-mastery Ink replacement in the shared-port comparison. -/

set_option autoImplicit false

namespace Ink

open Comparison Contracts SkillModel

variable {limits : Limits} {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}

/-- An open Ink curriculum with one entrant starting at full mastery. -/
noncomputable def assessmentCandidate (weights : Weights) (dag : MasteryDAG (Code limits))
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits)) :
    PortCandidate SkillCost ports Unit (Code limits) (MasteryState (Code limits))
      (fun _ => Method (Code limits)) :=
  toPortCandidate (machine limits) weights (openCurriculum dag) (fun _ => ()) (fun _ => true)
    ports (fun _ => full dag)

/-- A replacement transports all admitted downward tests at the common assessment ports,
including continuation demands and optional peak bounds. -/
theorem Replacement.portDominates {weights : Weights} {old new : MasteryDAG (Code limits)}
    (replacement : Replacement weights old new)
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {Observation Continuation : Type} {view : Unit → Observation}
    {tests : (Unit → Prop) → (demand : Demand Tag Continuation) →
      Limit SkillCost Input demand → Option Nat → Prop}
    (down : ∀ cohort demand limit bound, tests cohort demand limit bound →
      Downward SkillCost.orderedCost limit) :
    PortDominates SkillCost.orderedCost SkillCost.peakBound (view := view)
      (assessmentCandidate weights new ports) (assessmentCandidate weights old ports) tests := by
  let simulation : EmptySimulation SkillCost.orderedCost
      (assessmentCandidate weights new ports) (assessmentCandidate weights old ports) :=
    { translateMethod := fun _ => replacement.mapMethod
      calls := fun called => replacement.call_le ports called }
  apply simulation.dominates SkillCost.orderedCost SkillCost.peakBound ?_ down
  intro entrant lesson
  let baseline := assessmentCandidate weights old ports
  change baseline.learn (baseline.init entrant) lesson = none
  cases learned : baseline.learn (baseline.init entrant) lesson with
  | none => rfl
  | some result =>
    obtain ⟨next, charge⟩ := result
    have offered := baseline.learn_front _ _ next charge learned
    exact (offered.2.1 offered.1).elim

end Ink
