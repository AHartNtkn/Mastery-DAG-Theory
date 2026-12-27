import Suite
import InkSuiteDecimalDisplay
import InkSuiteFractionDisplay
import InkExprDisplay
import InkSubtract
import InkCompare
import InkPlaces
import InkMultiplyStudy
import InkMixed
import InkRound
import InkCompareDecimal
import InkDivideFrame
import InkDividePreparation
import InkGcdPreparation
import InkFractionCompareStudy
import InkFactorsStudy
import InkLcmStudy
import InkFractionCorrect
import InkReductionCorrect
import InkFractionArithmeticStudy
import InkFractionNumeratorStudy
import InkExprStudy
import InkExprCorrect

/-! Written arithmetic representations and individual worksheet correctness. -/

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

namespace Grade4.Joint

open Ink SkillModel Contracts

abbrev limits := InkDecimal.limits

abbrev Tag := Suite.Tag
abbrev Input := Suite.Input
abbrev tasks := Suite.tasks

private def display : (tag : Tag) → Input tag → Board limits
  | .add => InkDecimal.display
  | .subtract => InkSubtract.display
  | .compare => InkCompare.display
  | .placeValue => InkPlaces.displayPlace
  | .fractionToDecimal => InkPlaces.displayFraction
  | .multiply => InkMultiply.display
  | .mixedToImproper => InkMixed.display
  | .roundToPlace => InkRound.displayRound
  | .compareDecimal => InkCompareDecimal.display
  | .divmod => InkDivide.display
  | .improperToMixed => InkDivide.displayImproper
  | .gcd => InkGcd.display
  | .compareFraction => InkFractionCompare.display
  | .factors => InkFactors.displayFactors
  | .isPrime => InkFactors.displayPrime
  | .lcm => InkLcm.display
  | .evalExpr => InkExpr.display
  | .reduceFraction => InkReduction.fractionDisplay
  | .decimalToFraction => InkReduction.decimalDisplay
  | .addFraction => InkFractionArithmetic.display
  | .subtractFraction => InkFractionArithmetic.subtractDisplay
  | .multiplyFractionWhole => InkFractionArithmetic.wholeDisplay

private def readout : (tag : Tag) → Board limits → Option (Suite.Answer tag)
  | .add => InkDecimal.readout
  | .subtract => InkSubtract.readout
  | .compare => InkCompare.readout
  | .placeValue => InkPlaces.readPlace
  | .fractionToDecimal => InkPlaces.readFraction
  | .multiply => InkMultiply.readout
  | .mixedToImproper => InkMixed.readout
  | .roundToPlace => InkRound.readRound
  | .compareDecimal => InkCompareDecimal.readout
  | .divmod => InkDivide.readout
  | .improperToMixed => InkDivide.readoutMixed
  | .gcd => InkGcd.readout
  | .compareFraction => InkFractionCompare.readout
  | .factors => InkFactors.readFactors
  | .isPrime => InkFactors.readPrime
  | .lcm => InkLcm.readout
  | .evalExpr => InkExpr.readout
  | .reduceFraction => InkReduction.readReduced
  | .decimalToFraction => InkReduction.readReduced
  | .addFraction => InkReduction.readReduced
  | .subtractFraction => InkReduction.readReduced
  | .multiplyFractionWhole => InkReduction.readReduced

private theorem display_injective (tag : Tag) : Function.Injective (display tag) := by
  cases tag with
  | add => exact fun _ _ equal => InkDecimal.display_injective equal
  | subtract => exact InkSuiteDisplay.subtraction
  | multiply => exact InkSuiteDisplay.multiply
  | divmod => exact InkSuiteDisplay.division
  | compare => exact InkSuiteDisplay.subtractionOperands
  | roundToPlace => exact InkSuiteDisplay.rounding
  | evalExpr => exact InkExpr.display_injective
  | isPrime => exact fun _ _ equal => Subtype.ext (congrArg Prod.fst (InkSuiteDisplay.gcdOperands equal))
  | gcd => exact InkSuiteDisplay.gcd
  | lcm => exact InkSuiteDisplay.lcm
  | reduceFraction => exact InkSuiteDisplay.reduction
  | compareFraction => exact InkSuiteDisplay.compareFraction
  | addFraction => exact InkSuiteDisplay.fractionArithmetic
  | subtractFraction => exact fun _ _ equal => Subtype.ext (InkSuiteDisplay.fractionArithmetic equal)
  | multiplyFractionWhole => exact InkSuiteDisplay.wholeFraction
  | improperToMixed => exact InkSuiteDisplay.improper
  | mixedToImproper => exact InkSuiteDisplay.mixed
  | fractionToDecimal => exact InkSuiteDisplay.fractionToDecimal
  | decimalToFraction => exact InkSuiteDisplay.decimalToFraction
  | compareDecimal => exact InkCompareDecimal.display_injective
  | factors => exact fun _ _ equal => Subtype.ext (congrArg Prod.fst (InkSuiteDisplay.gcdOperands equal))
  | placeValue => exact InkSuiteDisplay.placeValue

/-- Each task is assessed on all boards produced by its written display convention. -/
noncomputable def representations (tag : Tag) :
    Representation (tasks tag) (Board limits) (Board limits) :=
  Representation.ofDisplay (tasks tag) (display tag) (fun equal => display_injective tag equal) (readout tag)

def program : Tag → Code limits
  | .add => InkDecimal.program
  | .subtract => InkSubtract.program
  | .compare => InkCompare.program
  | .placeValue => InkPlaces.placeProgram
  | .fractionToDecimal => InkPlaces.fractionProgram
  | .multiply => InkMultiply.program
  | .mixedToImproper => InkMultiply.program
  | .roundToPlace => InkRound.roundProgram
  | .compareDecimal => InkCompareDecimal.program
  | .divmod | .improperToMixed => InkDivide.program
  | .gcd => InkGcd.program
  | .compareFraction => InkFractionCompare.program
  | .factors => InkFactors.factorsProgram
  | .isPrime => InkFactors.primeProgram
  | .lcm => InkLcm.program
  | .evalExpr => InkExpr.program
  | .reduceFraction => InkReduction.reduce
  | .decimalToFraction => InkReduction.decimalToFraction
  | .addFraction => InkFractionArithmetic.addProgram
  | .subtractFraction => InkFractionArithmetic.subtractProgram
  | .multiplyFractionWhole => InkFractionArithmetic.wholeProgram

private theorem reducer : InkFractionArithmetic.ReductionSolves := by
  intro input num den handoff clear
  obtain ⟨⟨columns, ready, numerator, denominator⟩, positive⟩ := handoff
  obtain ⟨out, actions, result, ran, decoded, reduced⟩ :=
    InkReduction.reduce_padded_runs input columns ready (by simpa [denominator] using positive)
      (fun u v east above bounded => clear u v east (by omega) bounded)
  exact ⟨out, actions, result, ran, decoded, by simpa [numerator, denominator] using reduced⟩

/-- Each task-specific program solves its worksheet for every semantic input. -/
theorem program_runs (tag : Tag) (input : Input tag) :
    ∃ output trace,
      (machine limits).run (program tag) (display tag input) (output, true) trace ∧
      (tasks tag).decoded.accepts input (readout tag output) := by
  cases tag with
  | add =>
    obtain ⟨output, trace, ran, correct⟩ := InkDecimal.solves_addition input
    exact ⟨output, trace, ⟨_, ran⟩, ⟨_, correct, rfl⟩⟩
  | subtract =>
    obtain ⟨output, trace, ran, correct⟩ := InkSubtract.solves_subtraction input
    refine ⟨output, trace, ⟨_, ran⟩, ⟨_, correct, ?_⟩⟩
    have valid := input.property
    change subtractCorrect input _
    unfold subtractCorrect
    omega
  | compare =>
    obtain ⟨fuel, output, trace, ran, correct⟩ := InkCompare.solves_comparison input
    refine ⟨output, trace, ⟨fuel, ran⟩, ⟨_, correct, ?_⟩⟩
    change compareCorrect input (if input.1 < input.2 then .lt
      else if input.1 = input.2 then .eq else .gt)
    by_cases less : input.1 < input.2
    · simp [less, compareCorrect]
    · by_cases equal : input.1 = input.2
      · simp [equal, compareCorrect]
      · simp [less, equal, compareCorrect]
        omega
  | placeValue =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkPlaces.solves_placeValue input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | fractionToDecimal =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkPlaces.solves_fractionToDecimal input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | multiply =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkMultiply.solves_multiply_task input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | mixedToImproper =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkMixed.solves_mixed_to_improper input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | roundToPlace =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkRound.solves_roundToPlace input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | compareDecimal =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkCompareDecimal.solves_compareDecimal input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | divmod =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkDivide.solves_divmod input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | improperToMixed =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkDivide.solves_improper_to_mixed input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | gcd =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkGcd.gcd_runs input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | compareFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFractionCompare.solves_compareFraction input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | factors =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFactors.solves_factors input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | isPrime =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFactors.solves_is_prime input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | lcm =>
    obtain ⟨output, actions, answer, ran, read, correct, _⟩ := InkLcm.solves_lcm input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | reduceFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkReduction.reduce_fraction_runs input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩
  | decimalToFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkReduction.decimal_to_fraction_runs input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩
  | addFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFractionArithmetic.solves_add reducer input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩
  | subtractFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFractionArithmetic.solves_subtraction reducer input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩
  | multiplyFractionWhole =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFractionArithmetic.solves_times_whole reducer input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩

  | evalExpr =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkExpr.solves_evalExpr input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, display, evaluated]⟩, ⟨answer, read, correct⟩⟩

/-- Each valid worksheet has a successful individual procedure and an accepted readout. -/
theorem checked_worksheet (tag : Tag) (board : (representations tag).ValidDisplay) :
    ∃ output trace,
      (machine limits).run (program tag) board.val (output, true) trace ∧
      (representations tag).concreteTask.accepts board
        ((representations tag).abstractOutput output) := by
  let input := (representations tag).abstractInput board
  have displayed : display tag input = board.val := board.property.choose_spec
  obtain ⟨output, trace, run, accepted⟩ := program_runs tag input
  rw [displayed] at run
  exact ⟨output, trace, run, accepted⟩

end Grade4.Joint
