import Joint
import InkSharedDisplay

/-! Fraction addition and subtraction share a display in the Grade 4 joint presentation. -/

set_option autoImplicit false

namespace Grade4.Joint

open Ink Ink.Control SkillModel Contracts

/-- The joint presentation cannot be served by one standing controller.
The pair of halves looks identical for addition and subtraction, but the two
requests require different values from the same readout. -/
theorem no_standing_controller (prices : Weights) (law : Ink.Overlap.Law)
    (memory : Memory limits) : ¬ Study.Solves representations prices law memory := by
  intro solves
  let half : FractionForm := ⟨1, 2, by decide⟩
  let addInput : Suite.Input .addFraction := (half, half)
  let subtractInput : Suite.Input .subtractFraction := ⟨(half, half), Nat.le_refl _⟩
  let addDisplay : (representations .addFraction).ValidDisplay := Representation.encode addInput
  let subtractDisplay : (representations .subtractFraction).ValidDisplay :=
    Representation.encode subtractInput
  obtain ⟨_, output, _, accepts⟩ := solves.shared_display addDisplay
  obtain ⟨sum, sumReadout, sumCorrect⟩ :=
    ((representations .addFraction).accepts_readout_iff addDisplay output).mp
      (accepts .addFraction addDisplay rfl)
  obtain ⟨difference, differenceReadout, differenceCorrect⟩ :=
    ((representations .subtractFraction).accepts_readout_iff subtractDisplay output).mp
      (accepts .subtractFraction subtractDisplay rfl)
  change InkReduction.readReduced output = some sum at sumReadout
  change InkReduction.readReduced output = some difference at differenceReadout
  have sameAnswer := Option.some.inj (sumReadout.symm.trans differenceReadout)
  subst difference
  rw [show (representations .addFraction).abstractInput addDisplay = addInput
    from Representation.abstractInput_encode addInput] at sumCorrect
  rw [show (representations .subtractFraction).abstractInput subtractDisplay = subtractInput
    from Representation.abstractInput_encode subtractInput] at differenceCorrect
  have sumValue : sum.num * 4 = 4 * sum.den := sumCorrect.2
  have differenceValue : sum.num * 4 = 0 := by
    have value : sum.num * 4 = 0 * sum.den := differenceCorrect.2
    simpa only [Nat.zero_mul] using value
  have positiveDenominator := sum.den_pos
  omega

end Grade4.Joint
