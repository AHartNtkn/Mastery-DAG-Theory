import Methods
import TaskContract

/-! The full frozen arithmetic suite as a single family of typed task contracts. -/

set_option autoImplicit false

namespace Grade4.Suite

/-- The task labels offered for assessment. -/
inductive Tag
  | add
  | subtract
  | multiply
  | divmod
  | compare
  | roundToPlace
  | evalExpr
  | isPrime
  | gcd
  | lcm
  | reduceFraction
  | compareFraction
  | addFraction
  | subtractFraction
  | multiplyFractionWhole
  | improperToMixed
  | mixedToImproper
  | fractionToDecimal
  | decimalToFraction
  | compareDecimal
  | factors
  | placeValue

  deriving DecidableEq, Repr

/-- The mathematical input domain for each task. -/
def Input : Tag → Type
  | .add => Nat × Nat
  | .subtract => SubtractInput
  | .multiply => Nat × Nat
  | .divmod => DivmodInput
  | .compare => Nat × Nat
  | .roundToPlace => RoundToPlaceInput
  | .evalExpr => EvalExprInput
  | .isPrime => PrimeInput
  | .gcd => GcdLcmInput
  | .lcm => GcdLcmInput
  | .reduceFraction => FractionForm
  | .compareFraction => FractionForm × FractionForm
  | .addFraction => FractionForm × FractionForm
  | .subtractFraction => SubtractFractionInput
  | .multiplyFractionWhole => FractionForm × Nat
  | .improperToMixed => ImproperInput
  | .mixedToImproper => MixedForm
  | .fractionToDecimal => DecimalFractionInput
  | .decimalToFraction => DecimalForm
  | .compareDecimal => DecimalForm × DecimalForm
  | .factors => FactorsInput
  | .placeValue => PlaceValueInput

/-- The mathematical answer type for each task. -/
def Answer : Tag → Type
  | .add => Nat
  | .subtract => Nat
  | .multiply => Nat
  | .divmod => Nat × Nat
  | .compare => Ordering
  | .roundToPlace => Nat
  | .evalExpr => Nat
  | .isPrime => Bool
  | .gcd => Nat
  | .lcm => Nat
  | .reduceFraction => FractionForm
  | .compareFraction => Ordering
  | .addFraction => FractionForm
  | .subtractFraction => FractionForm
  | .multiplyFractionWhole => FractionForm
  | .improperToMixed => MixedForm
  | .mixedToImproper => FractionForm
  | .fractionToDecimal => DecimalForm
  | .decimalToFraction => FractionForm
  | .compareDecimal => Ordering
  | .factors => List Nat
  | .placeValue => Nat

/-- An absent answer represents a readout that could not be decoded. -/
abbrev Output (tag : Tag) := Option (Answer tag)

private def positive : PositiveNat := ⟨1, by decide⟩

private def half : FractionForm := ⟨1, 2, by decide⟩

private def zeroDecimal : DecimalForm := ⟨0, .tenths, ⟨0, by decide⟩⟩

private def taskOf {I A : Type} (sample : I) (correct : I → A → Prop)
    (method : I → A) (solves : ∀ input, correct input (method input)) :
    Contracts.Task I (Option A) :=
  ⟨⟨sample⟩, fun input result => ∃ answer, result = some answer ∧ correct input answer,
    fun input => ⟨some (method input), method input, rfl, solves input⟩⟩

/-- Each task accepts a decoded answer satisfying its mathematical correctness relation. -/
def tasks : (tag : Tag) → Contracts.Task (Input tag) (Output tag)
  | .add =>
      taskOf (0, 0) addCorrect Methods.add Methods.add_spec
  | .subtract =>
      taskOf ⟨(0, 0), by decide⟩ subtractCorrect Methods.subtract Methods.subtract_spec
  | .multiply =>
      taskOf (0, 0) multiplyCorrect Methods.multiply Methods.multiply_spec
  | .divmod =>
      taskOf (0, positive) divmodCorrect Methods.divmod Methods.divmod_spec
  | .compare =>
      taskOf (0, 0) compareCorrect Methods.compareWhole Methods.compareWhole_spec
  | .roundToPlace =>
      taskOf (0, .tens) roundToPlaceCorrect Methods.roundToPlace Methods.roundToPlace_spec
  | .evalExpr =>
      taskOf ⟨.literal 0, ⟨0, .literal 0⟩⟩ evalExprCorrect Methods.evalExpr Methods.evalExpr_spec
  | .isPrime =>
      taskOf ⟨2, by decide⟩ isPrimeCorrect Methods.isPrime Methods.isPrime_spec
  | .gcd =>
      taskOf (positive, positive) gcdCorrect Methods.gcd Methods.gcd_spec
  | .lcm =>
      taskOf (positive, positive) lcmCorrect Methods.lcm Methods.lcm_spec
  | .reduceFraction =>
      taskOf half reduceFractionCorrect Methods.reduceFraction Methods.reduceFraction_spec
  | .compareFraction =>
      taskOf (half, half) compareFractionCorrect Methods.compareFraction Methods.compareFraction_spec
  | .addFraction =>
      taskOf (half, half) addFractionCorrect Methods.addFraction Methods.addFraction_spec
  | .subtractFraction =>
      taskOf ⟨(half, half), Nat.le_refl _⟩ subtractFractionCorrect Methods.subtractFraction Methods.subtractFraction_spec
  | .multiplyFractionWhole =>
      taskOf (half, 1) multiplyFractionWholeCorrect Methods.multiplyFractionWhole Methods.multiplyFractionWhole_spec
  | .improperToMixed =>
      taskOf ⟨⟨2, 2, by decide⟩, by decide⟩ improperToMixedCorrect Methods.improperToMixed Methods.improperToMixed_spec
  | .mixedToImproper =>
      taskOf ⟨1, 0, 2, by decide, by decide, by decide⟩ mixedToImproperCorrect Methods.mixedToImproper Methods.mixedToImproper_spec
  | .fractionToDecimal =>
      taskOf (0, .tenths) fractionToDecimalCorrect Methods.fractionToDecimal Methods.fractionToDecimal_spec
  | .decimalToFraction =>
      taskOf zeroDecimal decimalToFractionCorrect Methods.decimalToFraction Methods.decimalToFraction_spec
  | .compareDecimal =>
      taskOf (zeroDecimal, zeroDecimal) compareDecimalCorrect Methods.compareDecimal Methods.compareDecimal_spec
  | .factors =>
      taskOf positive factorsCorrect Methods.factors Methods.factors_spec
  | .placeValue =>
      taskOf (0, .ones) placeValueCorrect Methods.placeValue Methods.placeValue_spec

/-- An absent readout is rejected for every task in the suite. -/
theorem rejects_none (tag : Tag) (input : Input tag) :
    ¬ (tasks tag).accepts input none := by
  cases tag <;> simp [tasks, taskOf]

end Grade4.Suite
