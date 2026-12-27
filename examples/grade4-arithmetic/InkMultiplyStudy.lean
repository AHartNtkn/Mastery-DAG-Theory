import InkMultiply
import InkDividePreparation

/-! Preparing long multiplication by reusing the digit product and carrying column. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure Ink.Preparation SkillModel Comparison
open InkDecimal (Digit digitGlyph limits weights empty)
open InkDivide (coldCharge derives_cold)

/-- Write the elementary product in the ordinary adjacent-column layout. -/
abbrev digitProduct := writeProduct .adjacent

theorem product_acquirable {mastered : Code limits → Prop} :
    Achievable weights mastered digitProduct 208 103 :=
  ⟨_, Equivalent.refl _, .lookup (.lookup .stop)⟩

/-- An isolated worked column supplies the four decimal digits used by the operation. -/
private def exercise (spacing : ColumnSpacing) (a b acc carry : Digit) : Board limits :=
  ⟨fun site =>
    if site = (0,-4) then some (digitGlyph a) else
    if site = (0,spacing.relayY) then some (digitGlyph b) else
    if site = (0,-3) then some (digitGlyph acc) else
    if site = (0,-2) then some (digitGlyph carry) else none,
    (0,0)⟩

private theorem exercise_completes (spacing : ColumnSpacing) (a b acc carry : Digit) :
    Completed (columnFor spacing) (exercise spacing a b acc carry) := by
  have fresh : ∀ target ∈ targetsFor spacing, sample (exercise spacing a b acc carry) target = none := by
    intro target member
    have shape := target_shape_for spacing target member
    simp only [sample, exercise, shift, Int.zero_add, Prod.mk.injEq]
    have relay : spacing.relayY = 0 ∨ spacing.relayY = 2 := by cases spacing <;> decide
    have stride : 2 ≤ spacing.stride := by cases spacing <;> decide
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨out, actions, ran, _, _⟩ :=
    columnFor_runs spacing (exercise spacing a b acc carry) 0 0 a b acc carry rfl
      (by cases spacing <;> rfl) (by cases spacing <;> rfl)
      (by cases spacing <;> rfl) (by cases spacing <;> rfl) fresh
  exact ⟨(out,true), actions, ran⟩

/-- The carrying column invokes the mastered digit product before accumulating its result. -/
theorem column_from_digit_product {mastered : Code limits → Prop}
    (known : Available mastered digitProduct) : Achievable weights mastered column 380 103 :=
  ⟨column, Equivalent.refl _,
    .reuse ⟨_, exercise_completes .adjacent 0 0 0 0⟩ known
      (derives_cold (finishColumn .adjacent) _)⟩

theorem interleaved_acquirable {mastered : Code limits → Prop} :
    Achievable weights mastered (columnFor .interleaved) 582 103 :=
  ⟨_, Equivalent.refl _, derives_cold _ _⟩

private theorem column_cold {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope column 580 103 :=
  derives_cold column scope

private theorem rewind_preparation {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope nextBand 13 2 :=
  .sweep (.move (.move .stop)) (.move (.move (.move (.move (.move (.move (.move .stop)))))))

private theorem scan_preparation {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope scan 6 2 :=
  .sweep (.move (.move .stop)) .stop

theorem program_cold : Achievable weights empty program 607 107 :=
  ⟨program, Equivalent.refl _, .sweep (.sweep column_cold rewind_preparation) scan_preparation⟩

/-- The enclosing loops reuse the same mastered column, whose call really occurs. -/
theorem program_from_mastered_column {mastered : Code limits → Prop}
    (known : Available mastered column) : Achievable weights mastered program 71 7 := by
  let input := display (0,0)
  have completed : Completed program input := by
    obtain ⟨out, acts, ran, _⟩ := solves_multiplication (0,0)
    exact ⟨(out,true), acts, ran⟩
  have outer : SweepHead (Completed program) headSensor partialProduct input ∧
      sees input headSensor = true :=
    ⟨.entry completed, by decide +kernel⟩
  have active : SweepHead (fun board => SweepHead (Completed program) headSensor partialProduct board ∧
      sees board headSensor = true) hasAccumulator column input ∧
      sees input hasAccumulator = true :=
    ⟨.entry outer, by decide +kernel⟩
  refine ⟨program, Equivalent.refl _, ?_⟩
  exact .sweep (.sweep (Derives.reuse (segment := column) (rest := .stop) ⟨input, active⟩ known .stop) rewind_preparation)
    scan_preparation

end Grade4.InkMultiply
