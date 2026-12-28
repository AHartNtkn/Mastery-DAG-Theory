import InkStandingClearance
import InkStandingExpression
import InkStandingMultiply
import InkStandingReduction
import InkStandingPreparation

/-! One standing controller serves the complete signed Grade 4 worksheet family. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel

/-- All frozen tasks are served by the same standing entry on the signed worksheet presentation. -/
theorem solves (prices : Weights) (law : Overlap.Law) :
    Study.Solves representations prices law (controllerMemory Joint.program) := by
  intro tag
  cases tag with
  | add =>
    exact served_tag .add prices law (by simpa only [display_cursor] using addition_clearance)
  | subtract =>
    exact served_tag .subtract prices law (by simpa only [display_cursor] using subtraction_clearance)
  | compare =>
    exact served_tag .compare prices law (by simpa only [display_cursor] using comparison_clearance)
  | divmod =>
    exact served_tag .divmod prices law (by simpa only [display_cursor] using divmod_clearance)
  | roundToPlace =>
    exact served_tag .roundToPlace prices law (by simpa only [display_cursor] using rounding_clearance)
  | improperToMixed =>
    exact served_tag .improperToMixed prices law (by simpa only [display_cursor] using improper_to_mixed_clearance)
  | fractionToDecimal =>
    exact served_tag .fractionToDecimal prices law (by simpa only [display_cursor] using fraction_to_decimal_clearance)
  | placeValue =>
    exact served_tag .placeValue prices law (by simpa only [display_cursor] using place_value_clearance)
  | evalExpr => exact serves_printed .evalExpr prices law expression_printed
  | isPrime => exact serves_printed .isPrime prices law prime_printed_correct
  | gcd => exact serves_printed .gcd prices law gcd_printed_correct
  | lcm => exact serves_printed .lcm prices law lcm_printed_correct
  | compareFraction => exact serves_printed .compareFraction prices law fraction_comparison_printed_correct
  | compareDecimal => exact serves_printed .compareDecimal prices law decimal_comparison_printed_correct
  | factors => exact serves_printed .factors prices law factors_printed_correct
  | multiply => exact serves_multiply prices law
  | mixedToImproper => exact serves_mixed_to_improper prices law
  | reduceFraction => exact serves_reduce_fraction prices law
  | decimalToFraction => exact serves_decimal_to_fraction prices law
  | addFraction => exact serves_add_fraction prices law
  | subtractFraction => exact serves_subtract_fraction prices law
  | multiplyFractionWhole => exact serves_multiply_fraction_whole prices law

/-- The single-vertex organization for the signed worksheet family. -/
def organization : DAG.Organization limits := organizationFor Joint.program

private noncomputable abbrev capacity : Nat := (organization.memory (controller Joint.program)).addresses.length

theorem prepares (prices : Weights) : ∃ cost, DAG.Prepares prices capacity organization cost :=
  prepares_controller prices Joint.program

/-- The controller performs every signed Grade 4 task, with no demand on performance. -/
theorem teaches : DAG.Teaches representations (fun _ _ _ => True) organization := by
  refine fun tag => ⟨controller Joint.program, List.mem_singleton_self _, fun display => ?_⟩
  obtain ⟨⟨entry, _, standing, finishes⟩, correct⟩ :=
    solves ⟨1, 1, 1, 1, by decide⟩ Overlap.zeroLaw tag display
  obtain rfl := Option.some.inj standing
  exact ⟨finishes, fun trace output submitted => ⟨correct trace output submitted, True.intro⟩⟩

/-- One organization teaches every signed Grade 4 worksheet and can be prepared in full. A
verdict on it would also need a presentation, which these worksheets do not all have yet. -/
theorem teaches_and_prepares (prices : Weights) :
    DAG.Teaches representations (fun _ _ _ => True) organization ∧
      ∃ cost, DAG.Prepares prices capacity organization cost :=
  ⟨teaches, prepares prices⟩

end Grade4.Standing
