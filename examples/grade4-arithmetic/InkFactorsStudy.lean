import InkFactors
import InkFactorsReadout
import InkDividePreparation

/-! Preparation of the factor search and primality search with real division reuse. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Grade4.InkFactors
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

private abbrev search (prime : Bool) : Code limits :=
  .sweep (.occupied unread) (searchStep prime) .stop

private def sampleBoard (prime : Bool) : Board limits :=
  if prime then displayPrime ⟨2,by decide⟩ else displayFactors ⟨1,by decide⟩

private theorem sample_run (prime : Bool) : Completed (search prime) (sampleBoard prime) := by
  have ran : (eval 400 (search prime) (sampleBoard prime)).isSome = true := by
    cases prime <;> decide +kernel
  obtain ⟨⟨result, trace⟩, execution⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp execution
  exact ⟨result, actions, ⟨400, trace, labelled⟩⟩

private theorem enters_search (prime : Bool) :
    ∃ board, SweepHead (Completed (search prime)) (.occupied unread) (searchStep prime) board ∧
      sees board (.occupied unread) = true := by
  refine ⟨sampleBoard prime, .entry (sample_run prime), ?_⟩
  cases prime <;> decide +kernel

private def reusedBodyPeak (prime : Bool) : Nat :=
  max (physicalPeak weights InkDivide.program) (coldCharge (afterDivision prime)).2

private theorem reuse_search {mastered : Code limits → Prop} (prime : Bool)
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered (search prime)
      (weights.tick * (test (.occupied unread) (searchStep prime)).ticks + weights.bind +
        (physicalWork weights InkDivide.program + (coldCharge (afterDivision prime)).1) +
        weights.tick * (resumeAt (.occupied unread) (searchStep prime)).ticks + 0)
      (max (weights.slot + weights.focus) (max (heldBodyPeak weights (searchStep prime) (reusedBodyPeak prime)) 0)) := by
  exact ⟨search prime, Equivalent.refl _,
    .sweep (.reuse (enters_search prime) known (derives_cold (afterDivision prime) _)) .stop⟩

/-- Cold preparation charges for the two search programs. -/
theorem factors_cold {mastered : Code limits → Prop} :
    Achievable weights mastered factorsProgram 1336 111 := by
  exact ⟨factorsProgram, Equivalent.refl _, derives_cold _ _⟩

theorem prime_cold {mastered : Code limits → Prop} :
    Achievable weights mastered primeProgram 1336 111 := by
  exact ⟨primeProgram, Equivalent.refl _, derives_cold _ _⟩

/-- The factor search uses the complete mastered division once per trial. -/
theorem factors_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered factorsProgram 962 107 := reuse_search false known

/-- The primality search uses the same division and stops on the first written nontrivial pair. -/
theorem prime_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered primeProgram 962 107 := reuse_search true known


private theorem completed_trial : Completed testTrial (sampleBoard false) := by
  have ran : (eval 400 testTrial (sampleBoard false)).isSome = true := by decide +kernel
  obtain ⟨⟨result, trace⟩, execution⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp execution
  exact ⟨result, actions, ⟨400, trace, labelled⟩⟩

/-- The shared trial is itself learned by calling the full division program. -/
theorem testTrial_after_division {mastered : Code limits → Prop} (known : Available mastered InkDivide.program) :
    Achievable weights mastered testTrial
      (physicalWork weights InkDivide.program + (coldCharge inspectTrial).1)
      (max (physicalPeak weights InkDivide.program) (coldCharge inspectTrial).2) :=
  ⟨testTrial, Equivalent.refl _,
    .reuse ⟨sampleBoard false, completed_trial⟩ known (derives_cold inspectTrial _)⟩

/-- Both search programs invoke the same mastered outcome-marking trial. -/
theorem search_after_testTrial {mastered : Code limits → Prop} (prime : Bool)
    (known : Available mastered testTrial) :
    Achievable weights mastered (search prime)
      (weights.tick * (test (.occupied unread) (searchStep prime)).ticks + weights.bind +
        (physicalWork weights testTrial + (coldCharge (afterTest prime)).1) +
        weights.tick * (resumeAt (.occupied unread) (searchStep prime)).ticks + 0)
      (max (weights.slot + weights.focus)
        (max (heldBodyPeak weights (searchStep prime)
          (max (physicalPeak weights testTrial) (coldCharge (afterTest prime)).2)) 0)) := by
  have invoked := enters_search prime
  have body := Derives.reuse invoked known (derives_cold (mastered := mastered) (afterTest prime) _)
  change Derives weights mastered _ (searchStep prime) _ _ at body
  exact ⟨search prime, Equivalent.refl _, .sweep body .stop⟩

theorem trial_after_division {mastered : Code limits → Prop}
    (known : Available mastered InkDivide.program) :
    Achievable weights mastered testTrial 536 105 := testTrial_after_division known

theorem factors_after_trial {mastered : Code limits → Prop}
    (known : Available mastered testTrial) :
    Achievable weights mastered factorsProgram 755 29 := search_after_testTrial false known

theorem prime_after_trial {mastered : Code limits → Prop}
    (known : Available mastered testTrial) :
    Achievable weights mastered primeProgram 755 29 := search_after_testTrial true known

end Grade4.InkFactors
