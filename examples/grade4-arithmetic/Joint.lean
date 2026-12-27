import Suite
import InkSuiteDecimalDisplay
import InkSuiteFractionDisplay
import InkExprDisplay
import InkSubtract
import InkTriangle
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

/-! Study and assess multiple written arithmetic procedures at one open cue. -/

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

namespace Grade4.Joint

open Ink SkillModel Comparison Contracts

abbrev limits := InkDecimal.limits

/-- Offer each task at the same assessment position, with no continuation. -/
def exam (Tag : Type) (live : Nonempty Tag) : Demand Tag Empty :=
  .node (fun _ => True) (by obtain ⟨tag⟩ := live; exact ⟨tag, trivial⟩)
    (fun _ _ _ => False) (fun _ _ _ impossible => impossible.elim)

/-- One successful study schedule supports every task offered by a terminal demand. -/
theorem pass_exam
    {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {repertoire : Repertoire limits} {live : Nonempty Tag}
    {limit : Limit SkillCost Input (exam Tag live)}
    {studySteps : List (Repertoire.StudyStep limits)}
    {mastered : MasteryState (Code limits)} {studyCharge : SkillCost}
    (studied : Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports)
      studySteps InkDecimal.empty SkillCost.zero = some (mastered, studyCharge))
    (method : Tag → Method (Code limits))
    (calls : ∀ tag input, ∃ charge,
      repertoire.assessment InkDecimal.weights ports mastered tag (method tag) input = some charge ∧
      limit .root [⟨tag, input⟩] (SkillCost.orderedCost.add studyCharge charge)) :
    repertoire.Passes InkDecimal.weights ports (exam Tag live) limit := by
  intro observation _
  refine ⟨(studySteps, fun tag _ => method tag, fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨⟨mastered, studyCharge, studied, ?_⟩, fun _ impossible => by cases impossible⟩
  intro tag _ input
  obtain ⟨charge, called, within⟩ := calls tag input
  exact ⟨charge, called, ⟨within, fun _ impossible => by cases impossible⟩,
    fun _ impossible => impossible.elim⟩

/-- A committing accepted run of one mastered program incurs the open-cue rivalry charge. -/
theorem checked_singleton
    {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    (repertoire : Repertoire limits) (mastered : MasteryState (Code limits))
    (supported : ∀ code, mastered code → code ∈ repertoire.vertices)
    {program : Code limits} (known : mastered program)
    (tag : Tag) (input : Input tag) {output : Board limits} {trace : Trace (Code limits)}
    (ran : (machine limits).run program ((ports tag).display input) (output, true) trace)
    (correct : (tasks tag).accepts input ((ports tag).readout output)) :
    ∃ charge, play (machine limits) [[program]] ((ports tag).display input) =
        some (output, trace, [program]) ∧
      repertoire.assessment InkDecimal.weights ports mastered tag [[program]] input =
        some charge ∧ charge.time =
      (trace.map Moment.ticks).sum + (rivalCount repertoire.curriculum () mastered - 1) := by
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ran
  have played : play (machine limits) [[program]] ((ports tag).display input) =
      some (output, trace, [program]) := by simp [play, attempt, fired]
  have licensed : Licensed repertoire.curriculum () mastered [[program]] :=
    ⟨⟨supported, fun _ _ impossible => impossible.elim⟩, by
      simpa [SkillModel.Available, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG]
        using And.intro known (supported _ known)⟩
  let charge := assessCost (machine limits) InkDecimal.weights repertoire.curriculum
    () mastered trace [program]
  refine ⟨charge, played, ?_, ?_⟩
  · exact (exact_toPortCandidate_call (machine limits) InkDecimal.weights repertoire.curriculum
      (fun _ : Tag => ()) ports (fun _ : Unit => InkDecimal.empty)).mpr
        ⟨licensed, output, trace, [program], played, correct, rfl⟩
  · simp [charge, assessCost, InkDecimal.weights]

/-- Follow the left branch of the accumulated mastery until the named
program is the newly gained program. -/
local macro "in_study" : tactic =>
  `(tactic| repeat' (first | exact Or.inr rfl | apply Or.inl))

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

private noncomputable abbrev ports (tag : Tag) := (representations tag).port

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

def method (tag : Tag) : Method (Code limits) := [[program tag]]

def demand : Demand Tag Empty := exam Tag ⟨.add⟩

private def lookupOutputs : Code limits → Nat
  | .stop => 0
  | .move _ tail | .require _ tail => lookupOutputs tail
  | .inferAt table tail => (table.rows.map (fun row => row.1.val)).sum + lookupOutputs tail
  | .sweep _ body tail => lookupOutputs body + lookupOutputs tail

private def outlineShape (code : Code limits) : Nat × Nat × Nat × Nat :=
  let tableOutputs := match code with
    | .inferAt table _ => (table.rows.map (fun row => row.1.val)).sum
    | _ => 0
  ((outline code).length, ((outline code).map Moment.marks).sum, tableOutputs, lookupOutputs code)

private theorem distinct_of_outlineShape {left right : Code limits}
    (different : outlineShape left ≠ outlineShape right) : left ≠ right :=
  fun equal => different (congrArg outlineShape equal)

/-- The mastered facts, columns, and full procedures for twenty-two tasks. -/
def repertoire : Repertoire limits :=
  ⟨[InkTriangle.unorderedFacts, InkDecimal.column, InkDecimal.program, InkSubtract.program,
    InkCompare.program, InkPlaces.placeProgram, InkPlaces.fractionProgram,
    InkMultiply.unitsProductFacts, InkMultiply.tensProductFacts, InkMultiply.column,
    InkMultiply.program, InkRound.roundProgram, InkCompareDecimal.program,
    InkDivide.program, InkGcd.program, InkMultiply.columnFor .interleaved, InkFractionCompare.program,
    InkFactors.testTrial, InkFactors.factorsProgram, InkFactors.primeProgram,
    InkLcm.addColumn, InkLcm.compareBand, InkLcm.lane true, InkLcm.program,
    InkFractionCompare.pairedProducts,
    InkFractionNumerator.combine .add,
    InkFractionNumerator.combine .subtract,
    InkFractionArithmetic.denominatorAndHandoff,
    InkReduction.reduce,
    InkReduction.decimalToFraction,
    InkFractionArithmetic.addProgram,
    InkFractionArithmetic.subtractProgram,
    InkFractionArithmetic.wholeProgram, InkExpr.program], by
    apply List.Pairwise.imp (fun different => distinct_of_outlineShape different)
    rw [← List.pairwise_map]
    decide +kernel⟩

abbrev afterSubtraction := gain InkTriangle.threeProgramMastery InkSubtract.program
abbrev afterComparison := gain afterSubtraction InkCompare.program
abbrev afterPlace := gain afterComparison InkPlaces.placeProgram
abbrev afterFraction := gain afterPlace InkPlaces.fractionProgram
abbrev afterUnits := gain afterFraction InkMultiply.unitsProductFacts
abbrev afterTens := gain afterUnits InkMultiply.tensProductFacts
abbrev afterMultiplyColumn := gain afterTens InkMultiply.column
abbrev afterMultiply := gain afterMultiplyColumn InkMultiply.program
abbrev afterRound := gain afterMultiply InkRound.roundProgram
abbrev afterDecimalComparison := gain afterRound InkCompareDecimal.program
abbrev afterDivision := gain afterDecimalComparison InkDivide.program
abbrev afterGcd := gain afterDivision InkGcd.program
abbrev afterInterleaved := gain afterGcd (InkMultiply.columnFor .interleaved)
abbrev afterFractionComparison := gain afterInterleaved InkFractionCompare.program
abbrev afterTrial := gain afterFractionComparison InkFactors.testTrial
abbrev afterFactors := gain afterTrial InkFactors.factorsProgram
abbrev afterPrime := gain afterFactors InkFactors.primeProgram
abbrev afterLcmColumn := gain afterPrime InkLcm.addColumn
abbrev afterLcmCompare := gain afterLcmColumn InkLcm.compareBand
abbrev afterLcmLane := gain afterLcmCompare (InkLcm.lane true)
abbrev afterLcm := gain afterLcmLane InkLcm.program
abbrev afterPairedProducts := gain afterLcm (InkFractionCompare.pairedProducts)
abbrev afterNumeratorAddition := gain afterPairedProducts (InkFractionNumerator.combine .add)
abbrev afterNumeratorSubtraction := gain afterNumeratorAddition (InkFractionNumerator.combine .subtract)
abbrev afterDenominatorHandoff := gain afterNumeratorSubtraction (InkFractionArithmetic.denominatorAndHandoff)
abbrev afterReduction := gain afterDenominatorHandoff (InkReduction.reduce)
abbrev afterDecimalReduction := gain afterReduction (InkReduction.decimalToFraction)
abbrev afterFractionAddition := gain afterDecimalReduction (InkFractionArithmetic.addProgram)
abbrev afterFractionSubtraction := gain afterFractionAddition (InkFractionArithmetic.subtractProgram)
abbrev afterFractionWhole := gain afterFractionSubtraction (InkFractionArithmetic.wholeProgram)
abbrev mastered := gain afterFractionWhole InkExpr.program

private theorem mastered_iff_member (code : Code limits) :
    mastered code ↔ code ∈ repertoire.vertices := by
  simp [mastered, gain, InkDecimal.empty, repertoire, or_assoc]

private theorem thirty_four_rivals :
    rivalCount repertoire.curriculum () mastered = 34 := by
  classical
  unfold rivalCount rivals
  have all : ∀ code ∈ repertoire.vertices,
      decide (mastered code ∧ repertoire.curriculum.indexed () code) = true := by
    intro code member
    exact decide_eq_true ⟨(mastered_iff_member code).2 member, member⟩
  change (repertoire.vertices.filter _).length = 34
  rw [List.filter_eq_self.mpr all]
  rfl

private theorem reducer : InkFractionArithmetic.ReductionSolves := by
  intro input num den handoff clear
  obtain ⟨⟨columns, ready, numerator, denominator⟩, positive⟩ := handoff
  obtain ⟨out, actions, result, ran, decoded, reduced⟩ :=
    InkReduction.reduce_padded_runs input columns ready (by simpa [denominator] using positive)
      (fun u v east above bounded => clear u v east (by omega) bounded)
  exact ⟨out, actions, result, ran, decoded, by simpa [numerator, denominator] using reduced⟩

private theorem program_runs (tag : Tag) (input : Input tag) :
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

/-- Each checked answer visits its own full procedure and pays for thirty-three other mastered programs. -/
theorem checked_calls (tag : Tag) (board : (representations tag).ValidDisplay) :
    ∃ output trace charge,
      play (machine limits) (method tag) board.val =
        some (output, trace, [program tag]) ∧
      repertoire.assessment InkDecimal.weights ports mastered tag (method tag) board =
        some charge ∧ charge.time = (trace.map Moment.ticks).sum + 33 := by
  let input := (representations tag).abstractInput board
  have displayed : display tag input = board.val := board.property.choose_spec
  obtain ⟨output, trace, run, accepted⟩ := program_runs tag input
  have known : mastered (program tag) := by
    apply (mastered_iff_member _).mpr
    cases tag <;> simp [program, repertoire]
  rw [displayed] at run
  obtain ⟨charge, played, called, time⟩ := checked_singleton ports repertoire mastered
    (fun code => (mastered_iff_member code).mp) known tag board run accepted
  exact ⟨output, trace, charge, played, called, by simpa [thirty_four_rivals] using time⟩

/-- The carrying column is learned once and reused to study addition and subtraction. -/
def commonStudy : List (Repertoire.StudyStep limits) :=
  [⟨InkTriangle.unorderedFacts, 59, 58⟩, ⟨InkDecimal.column, 95, 41⟩,
   ⟨InkDecimal.program, 19, 5⟩]

def studySteps : List (Repertoire.StudyStep limits) :=
  commonStudy ++ [⟨InkSubtract.program, 35, 14⟩, ⟨InkCompare.program, 67, 35⟩,
    ⟨InkPlaces.placeProgram, 29, 25⟩, ⟨InkPlaces.fractionProgram, 14, 3⟩,
    ⟨InkMultiply.unitsProductFacts, 59, 58⟩, ⟨InkMultiply.tensProductFacts, 59, 58⟩,
    ⟨InkMultiply.column, 188, 23⟩, ⟨InkMultiply.program, 71, 7⟩, ⟨InkRound.roundProgram, 39, 12⟩,
    ⟨InkCompareDecimal.program, 74, 15⟩, ⟨InkDivide.program, 403, 20⟩,
    ⟨InkGcd.program, 505, 18⟩, ⟨InkMultiply.columnFor .interleaved, 190, 23⟩,
    ⟨InkFractionCompare.program, 219, 23⟩, ⟨InkFactors.testTrial, 438, 25⟩,
    ⟨InkFactors.factorsProgram, 755, 29⟩, ⟨InkFactors.primeProgram, 755, 29⟩,
    ⟨InkLcm.addColumn, 111, 41⟩, ⟨InkLcm.compareBand, 65, 23⟩,
    ⟨InkLcm.lane true, 36, 5⟩, ⟨InkLcm.program, 223, 18⟩,
    ⟨InkFractionCompare.pairedProducts, 157, 14⟩,
    ⟨InkFractionNumerator.combine .add, 113, 43⟩,
    ⟨InkFractionNumerator.combine .subtract, 126, 43⟩,
    ⟨InkFractionArithmetic.denominatorAndHandoff, 3984, 6⟩,
    ⟨InkReduction.reduce, 8528, 16⟩,
    ⟨InkReduction.decimalToFraction, 7323, 14⟩,
    ⟨InkFractionArithmetic.addProgram, 11007, 7⟩,
    ⟨InkFractionArithmetic.subtractProgram, 11010, 7⟩,
    ⟨InkFractionArithmetic.wholeProgram, 9113, 7⟩,
    ⟨InkExpr.program, InkExpr.programCharge.1, InkExpr.programCharge.2⟩]

/-- The prescribed study charges are attainable as each preceding target becomes mastered. -/
inductive Prepared : MasteryState (Code limits) → List (Repertoire.StudyStep limits) → Prop where
  | nil (state) : Prepared state []
  | cons {state next step} :
      Preparation.Achievable InkDecimal.weights state step.target step.work step.peak →
      Prepared (gain state step.target) next → Prepared state (step :: next)

private def advance (current : MasteryState (Code limits) × SkillCost)
    (step : Repertoire.StudyStep limits) : MasteryState (Code limits) × SkillCost :=
  (gain current.1 step.target,
    SkillCost.orderedCost.add current.2 (SkillCost.studyCharge ⟨step.work, step.peak, 0⟩))

/-- Distinct supported targets turn a sequence of achievable charges into a checked study. -/
theorem study_prepared {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {repertoire : Repertoire limits} {state : MasteryState (Code limits)}
    {steps : List (Repertoire.StudyStep limits)} (prepared : Prepared state steps)
    (contained : ∀ step ∈ steps, step.target ∈ repertoire.vertices)
    (distinct : (steps.map Repertoire.StudyStep.target).Nodup)
    (supported : ∀ code, state code → code ∈ repertoire.vertices)
    (fresh : ∀ step ∈ steps, ¬ state step.target)
    (charge : SkillCost) :
    Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports) steps state charge =
      some (steps.foldl advance (state, charge)) := by
  induction prepared generalizing charge with
  | nil => rfl
  | @cons state next step achievable tail ih =>
    have member := contained step List.mem_cons_self
    have ready : Repertoire.StudyReady InkDecimal.weights repertoire state step :=
      ⟨supported, member, fresh step List.mem_cons_self, achievable⟩
    have learned := (Repertoire.learn_eq_some_iff InkDecimal.weights ports).mpr ⟨ready, rfl, rfl⟩
    have pairwise := List.nodup_cons.mp distinct
    simp only [study_cons, learned, Option.bind_some, List.foldl_cons, advance]
    apply ih (fun item inside => contained item (List.mem_cons_of_mem _ inside)) pairwise.2
    · rintro code (known | rfl)
      · exact supported code known
      · exact member
    · intro item inside gained
      rcases gained with known | equal
      · exact fresh item (List.mem_cons_of_mem _ inside) known
      · exact pairwise.1 (equal ▸ List.mem_map_of_mem inside)

/-- A single study sequence reaches the state used by all twenty-two checked calls. -/
theorem checked_study :
    Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports)
      studySteps InkDecimal.empty SkillCost.zero = some (mastered, ⟨55869 + InkExpr.programCharge.1, 58, 0, 0, 0⟩) := by
  have multiplyColumn : Preparation.Achievable InkDecimal.weights afterTens InkMultiply.column 188 23 :=
    InkMultiply.column_from_shared_facts
      (by simp [afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
        InkTriangle.threeProgramMastery, gain])
      (Or.inl (Or.inr rfl)) (Or.inr rfl)
  have rounding : Preparation.Achievable InkDecimal.weights afterMultiply InkRound.roundProgram 39 12 :=
    InkRound.round_after_addition ⟨InkDecimal.program,
      by simp [afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain],
      Procedure.Equivalent.refl _⟩
  have decimalComparison : Preparation.Achievable InkDecimal.weights afterRound InkCompareDecimal.program 74 15 :=
    InkCompareDecimal.comparison_after_whole ⟨InkCompare.program,
      by simp [afterRound, afterMultiply, afterMultiplyColumn, afterTens, afterUnits,
        afterFraction, afterPlace, afterComparison, gain],
      Procedure.Equivalent.refl _⟩
  have division : Preparation.Achievable InkDecimal.weights afterDecimalComparison InkDivide.program 403 20 :=
    InkDivide.division_after_subtraction ⟨InkSubtract.program,
      by simp [afterDecimalComparison, afterRound, afterMultiply, afterMultiplyColumn, afterTens,
        afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction, gain],
      Procedure.Equivalent.refl _⟩
  have gcd : Preparation.Achievable InkDecimal.weights afterDivision InkGcd.program 505 18 :=
    InkGcd.gcd_after_division ⟨InkDivide.program, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have interleaved : Preparation.Achievable InkDecimal.weights afterGcd
      (InkMultiply.columnFor .interleaved) 190 23 :=
    InkMultiply.interleaved_from_arithmetic.monotone (by
      intro code known
      have earlier : afterTens code := by
        rcases known with (((absent | rfl) | rfl) | rfl)
        · exact absent.elim
        · simp [afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
            InkTriangle.threeProgramMastery, gain]
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl earlier))))))
  have fractionComparison : Preparation.Achievable InkDecimal.weights afterInterleaved
      InkFractionCompare.program 219 23 :=
    InkFractionCompare.comparison_from_column ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
      (by simp [afterInterleaved, afterGcd, afterDivision, afterDecimalComparison, afterRound,
        afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain])
  have trial : Preparation.Achievable InkDecimal.weights afterFractionComparison InkFactors.testTrial 438 25 :=
    InkFactors.trial_after_division_and_addition
      ⟨InkDivide.program, by simp [afterFractionComparison, afterInterleaved, afterGcd, afterDivision, gain],
        Procedure.Equivalent.refl _⟩
      (by simp [afterFractionComparison, afterInterleaved, afterGcd, afterDivision, afterDecimalComparison,
        afterRound, afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain])
  have factors : Preparation.Achievable InkDecimal.weights afterTrial InkFactors.factorsProgram 755 29 :=
    InkFactors.factors_after_trial ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have prime : Preparation.Achievable InkDecimal.weights afterFactors InkFactors.primeProgram 755 29 :=
    InkFactors.prime_after_trial ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
  have facts : afterPrime InkTriangle.unorderedFacts := by
    simp [afterPrime, afterFactors, afterTrial, afterFractionComparison, afterInterleaved, afterGcd,
      afterDivision, afterDecimalComparison, afterRound, afterMultiply, afterMultiplyColumn,
      afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
      InkTriangle.threeProgramMastery, gain]
  have lcmColumn : Preparation.Achievable InkDecimal.weights afterPrime InkLcm.addColumn 111 41 :=
    InkLcm.add_column_from_triangular facts
  have lcmCompare : Preparation.Achievable InkDecimal.weights afterLcmColumn InkLcm.compareBand 65 23 :=
    InkLcm.comparison_from_triangular (Or.inl facts)
  have lcmLane : Preparation.Achievable InkDecimal.weights afterLcmCompare (InkLcm.lane true) 36 5 :=
    InkLcm.advancing_lane_from_column ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
  have lcm : Preparation.Achievable InkDecimal.weights afterLcmLane InkLcm.program 223 18 :=
    InkLcm.lcm_after_compare_and_lane ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
      ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have prepared : Prepared InkDecimal.empty studySteps := by
    apply Prepared.cons InkTriangle.unordered_acquirable
    apply Prepared.cons InkTriangle.column_from_unordered
    apply Prepared.cons InkTriangle.sweep_from_short_column
    apply Prepared.cons (InkSubtract.subtraction_after_addition_column
      ⟨InkDecimal.column, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩)
    apply Prepared.cons (InkCompare.comparison_after_subtraction
      ⟨InkSubtract.program, Or.inr rfl, Procedure.Equivalent.refl _⟩)
    apply Prepared.cons InkPlaces.place_cold
    apply Prepared.cons InkPlaces.fraction_cold
    apply Prepared.cons InkMultiply.units_acquirable
    apply Prepared.cons InkMultiply.tens_acquirable
    apply Prepared.cons multiplyColumn
    apply Prepared.cons (InkMultiply.program_from_mastered_column
      ⟨InkMultiply.column, Or.inr rfl, Procedure.Equivalent.refl _⟩)
    apply Prepared.cons rounding
    apply Prepared.cons decimalComparison
    apply Prepared.cons division
    apply Prepared.cons gcd
    apply Prepared.cons interleaved
    apply Prepared.cons fractionComparison
    apply Prepared.cons trial
    apply Prepared.cons factors
    apply Prepared.cons prime
    apply Prepared.cons lcmColumn
    apply Prepared.cons lcmCompare
    apply Prepared.cons lcmLane
    apply Prepared.cons lcm
    let half : FractionForm := ⟨1,2,by decide⟩
    let zero : DecimalForm := ⟨0,.tenths,⟨0,by decide⟩⟩
    obtain ⟨df,da,_,dr,_⟩ := InkReduction.decimal_to_fraction_runs zero
    obtain ⟨af,aa,_,ar,_⟩ := InkFractionArithmetic.solves_add reducer (half,half)
    let sub : SubtractFractionInput := ⟨(half,half),Nat.le_refl _⟩
    obtain ⟨sf,sa,_,sr,_⟩ := InkFractionArithmetic.solves_subtraction reducer sub
    obtain ⟨wf,wa,_,wr,_⟩ := InkFractionArithmetic.solves_times_whole reducer (half,1)
    have facts : afterLcm InkTriangle.unorderedFacts := by in_study
    apply Prepared.cons (InkFractionCompare.paired_products_from_column
      ⟨_, by in_study, Procedure.Equivalent.refl _⟩)
    apply Prepared.cons (InkFractionNumerator.combine_from_addition (Or.inl facts) .add)
    apply Prepared.cons (InkFractionNumerator.combine_from_addition (Or.inl (Or.inl facts)) .subtract)
    apply Prepared.cons (InkFractionArithmetic.denominator_after_multiply
      ⟨_, by in_study, Procedure.Equivalent.refl _⟩)
    have gcdKnown : afterDenominatorHandoff InkGcd.program := by in_study
    have divKnown : afterDenominatorHandoff InkDivide.program := by in_study
    apply Prepared.cons (InkReduction.prepared_reduction
      ⟨_,gcdKnown,Procedure.Equivalent.refl _⟩ ⟨_,divKnown,Procedure.Equivalent.refl _⟩)
    apply Prepared.cons (InkFractionArithmetic.decimal_after_reduction
      ⟨_,Or.inr rfl,Procedure.Equivalent.refl _⟩ ⟨_,df,da,dr⟩)
    apply Prepared.cons (InkFractionArithmetic.two_fraction_after_shared_procedures .add
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩ ⟨_,af,aa,ar⟩)
    apply Prepared.cons (InkFractionArithmetic.two_fraction_after_shared_procedures .subtract
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩ ⟨_,sf,sa,sr⟩)
    apply Prepared.cons (InkFractionArithmetic.whole_after_multiply_and_reduce
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_,wf,wa,wr⟩)
    have expressionCompleted (op : InkExpr.Operator) : Preparation.Completed InkExpr.program
        (InkExpr.display (InkExpr.operatorSpecimen op)) := by
      obtain ⟨out, actions, _, ran, _, _⟩ := InkExpr.solves_evalExpr (InkExpr.operatorSpecimen op)
      exact ⟨(out,true), actions, ran⟩
    apply Prepared.cons (InkExpr.expression_after_arithmetic
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_, by in_study, .refl _⟩
      ⟨_,by in_study,.refl _⟩ expressionCompleted)
    exact .nil _

  have targets : studySteps.map Repertoire.StudyStep.target = repertoire.vertices := rfl
  exact study_prepared ports prepared
    (fun step member => targets ▸ List.mem_map_of_mem member)
    (targets.symm ▸ repertoire.nodup) (fun _ impossible => impossible.elim)
    (fun _ _ impossible => impossible.elim) SkillCost.zero

/-- One prescription prepares all twenty-two tasks under a common study-peak limit. -/
theorem passes_joint :
    Repertoire.RepresentedPasses InkDecimal.weights representations repertoire demand
      (fun _ _ charge => charge.peak ≤ 58) := by
  change repertoire.Passes InkDecimal.weights ports demand (fun _ _ charge => charge.peak ≤ 58)
  apply pass_exam ports checked_study method
  intro tag board
  obtain ⟨_, _, charge, _, called, _⟩ := checked_calls tag board
  obtain ⟨_, _, _, _, _, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) InkDecimal.weights repertoire.curriculum
      (fun _ : Tag => ()) ports (fun _ : Unit => InkDecimal.empty)).mp called
  refine ⟨_, called, ?_⟩
  change max 58 0 ≤ 58
  decide

end Grade4.Joint
