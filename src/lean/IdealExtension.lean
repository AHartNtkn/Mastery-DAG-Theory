import OrderRelaxation
import SharedRetrieval

/-! Extensions preserving ideals and predecessor sets on the old vertices. -/

set_option autoImplicit false

namespace SkillModel

open Comparison Contracts

variable {Display Program Key Cue Tag Entrant Continuation Observation : Type}
  {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {old new : Curriculum Program Cue} {retrievable : Cue → Program → Prop}
  (computation : Computation Display Program Key) (weights : Weights)
  (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display)
  (init : Entrant → MasteryState Program)

local notation "candidate " curriculum =>
  toPortCandidate computation weights curriculum cueOf ports init

local notation "ops " curriculum => compile (candidate curriculum)

/-- An extension that keeps the old vertices and their entire predecessor sets
preserves every passing shared-port test by the same prescription. The initial
mastery is an old ideal and both curricula inherit the same cue relation. -/
theorem portDominates_of_idealExtension
    (includes : ∀ program, program ∈ old.vertices → program ∈ new.vertices)
    (samePredecessors : ∀ program ∈ old.vertices, ∀ prior,
      new.before prior program ↔ old.before prior program)
    (oldRetrieval : InheritsRetrieval retrievable old)
    (newRetrieval : InheritsRetrieval retrievable new)
    (initialIdeal : ∀ entry, Ideal old.toMasteryDAG (init entry))
    {view : Entrant → Observation}
    {tests : (Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit SkillCost Input demand → Option Nat → Prop} :
    PortDominates SkillCost.orderedCost SkillCost.peakBound (view := view)
      (candidate new) (candidate old) tests := by
  have noNewPredecessors program member prior := (samePredecessors program member prior).mp
  have sameIndex cue program (member : program ∈ old.vertices) :
      old.indexed cue program ↔ new.indexed cue program := by
    rw [oldRetrieval cue program, newRetrieval cue program]
    simp only [member, includes program member, true_and]
  rintro ⟨cohort, demand, limit, cap⟩ ⟨admitted, pass⟩
  refine ⟨admitted, ?_⟩
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops old) cohort demand limit cap at pass
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops new) cohort demand limit cap
  intro observation occupied
  obtain ⟨plan, offers⟩ := pass observation occupied
  refine ⟨plan, fun entry observed => ?_⟩
  obtain ⟨played, ready⟩ := offers entry observed
  have playedNew := passNode_of_included_vertices cueOf ports includes noNewPredecessors sameIndex played
  refine ⟨playedNew, fun bound eq => ?_⟩
  have initOld := initialIdeal entry.val
  have usedIdeal := passNode_uses_ideal cueOf ports played initOld
  apply (ready_iff_initial_and_prior_fits_of_passNode cueOf ports
    (ideal_of_included_vertices includes noNewPredecessors initOld) playedNew).mpr
  intro program used fresh
  have member := usedIdeal.1 program (.inr used)
  have fits := (ready_iff_initial_and_prior_fits_of_passNode cueOf ports
    initOld played).mp (ready bound eq) program used fresh
  simpa only [samePredecessors program member] using fits

end SkillModel
