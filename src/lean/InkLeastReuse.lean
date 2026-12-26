import InkForced
import InkReuseProfile

/-! Least reuse for tick-only work. -/

set_option autoImplicit false

namespace Ink

open SkillModel

variable {limits : Limits}

/-- A trace witnessed by some completed play on the Ink machine. -/
def IsPlayTrace (trace : Trace (Code limits)) : Prop :=
  ∃ method input output visits, play (machine limits) method input = some (output, trace, visits)

/-- The background programs together with the standalone direct bindings used by the traces. -/
def forcedMastery (background : MasteryState (Code limits))
    (family : Trace (Code limits) → Prop) : MasteryState (Code limits) :=
  fun program => background program ∨
    ∃ trace, family trace ∧ ∃ moment ∈ trace, moment.direct = some program

/-- Every trace in the designated family runs at physical tick work. -/
def AtTickWork (weights : Weights) (mastered : MasteryState (Code limits))
    (family : Trace (Code limits) → Prop) : Prop :=
  ∀ trace, family trace →
    (SkillModel.measure (machine limits) weights mastered trace).work =
      weights.tick * (trace.map Moment.ticks).sum

private theorem atTickWork_iff_direct_zero (weights : Weights)
    {mastered : MasteryState (Code limits)} {family : Trace (Code limits) → Prop} :
    AtTickWork weights mastered family ↔
      ∀ trace, family trace → ∀ moment ∈ trace, ∀ key, moment.direct = some key →
        cold (machine limits) mastered key = 0 := by
  simp only [AtTickWork, measure_work_eq_ticks_iff_direct_cold_zero]

/-- Mastering the encountered standalone bindings suffices to run each play at physical tick work. -/
theorem forcedMastery_atTickWork (weights : Weights)
    (background : MasteryState (Code limits)) {family : Trace (Code limits) → Prop}
    (completed : ∀ trace, family trace → IsPlayTrace trace) :
    AtTickWork weights (forcedMastery background family) family := by
  apply (atTickWork_iff_direct_zero weights).mpr
  intro trace listed moment member key direct
  obtain ⟨_, _, _, _, played⟩ := completed trace listed
  obtain ⟨program, inOutline⟩ := play_moment_in_outline played moment member
  exact cold_eq_zero_of_easy (machine limits)
    ⟨key, Or.inr ⟨trace, listed, moment, member, direct⟩,
      direct_in_own_outline (program := program) inOutline direct⟩

/-- Among states extending the background, reaching the tick floor on the designated plays is
equivalent to preparing every fixed consumer at least as well as the forced mastery state. -/
theorem atTickWork_iff_study_work_le_forcedMastery (weights : Weights)
    {background mastered : MasteryState (Code limits)} {family : Trace (Code limits) → Prop}
    (completed : ∀ trace, family trace → IsPlayTrace trace)
    (extendsBackground : ∀ program, background program → mastered program) :
    AtTickWork weights mastered family ↔
      ∀ program, (study (machine limits) weights mastered program).work ≤
        (study (machine limits) weights (forcedMastery background family) program).work := by
  rw [atTickWork_iff_direct_zero weights, study_work_le_iff_easy_zero weights]
  constructor
  · rintro free binding ⟨key, prior | used, event, inKey, binds⟩
    · exact cold_eq_zero_of_easy (machine limits)
        ⟨key, extendsBackground key prior, event, inKey, binds⟩
    · obtain ⟨trace, listed, source, occurs, directs⟩ := used
      obtain ⟨_, _, _, _, played⟩ := completed trace listed
      obtain ⟨program, inOutline⟩ := play_moment_in_outline played source occurs
      exact cold_zero_of_binding_of_cold_zero (program := program) inOutline directs
        (free trace listed source occurs key directs) inKey binds
  · intro covered trace listed moment member key direct
    obtain ⟨_, _, _, _, played⟩ := completed trace listed
    obtain ⟨program, inOutline⟩ := play_moment_in_outline played moment member
    exact covered key ⟨key, Or.inr ⟨trace, listed, moment, member, direct⟩,
      direct_in_own_outline (program := program) inOutline direct⟩

end Ink
