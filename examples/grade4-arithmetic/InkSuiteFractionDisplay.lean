import InkSuiteWideDisplay
import InkFractionArithmetic

/-! Fraction worksheets retain their original numerators and denominators. -/

set_option autoImplicit false

namespace Grade4.InkSuiteDisplay

open Ink InkDecimal InkBand InkMultiply InkDisplayDigits
open InkFractionArithmetic (origin panelX panelWidth worksheetRails)
open InkFractionCompare (columns bands displayCell)

private theorem eq_of_rows_through_edge {a b l r : Nat}
    (smallA : a < 10 ^ l) (smallB : b < 10 ^ r)
    (equal : ∀ i ≤ min l r,
      (if i < l then some (digitGlyph (digitAt a i)) else none) =
      (if i < r then some (digitGlyph (digitAt b i)) else none)) :
    a = b := by
  have widths : l = r := by
    rcases Nat.lt_trichotomy l r with less | same | greater
    · have seen := equal l (by omega)
      simp [less] at seen
    · exact same
    · have seen := equal r (by omega)
      simp [greater] at seen
  subst r
  apply eq_of_digits smallA smallB
  intro i hi
  simpa [hi] using equal i (by omega)

private theorem numeratorCell (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    displayCell input (4 * (i : Int) + lane) (-4) =
      if i < columns input then
        some (digitGlyph (digitAt (if lane = 0 then input.1.num else input.2.num) i))
      else none := by
  have positive : 0 < columns input := by
    have low := width_pos input.1.num
    unfold columns; omega
  have top : (0 : Int) ≤ 7 * (bands input : Int) := by omega
  have noMark : (-4 : Int) ≠ 7 * (bands input : Int) - 2 := by omega
  rcases side with rfl | rfl <;>
    simp [displayCell, top, noMark,
      show (4 * (i : Int) = 0 ↔ i = 0) by omega,
      show 4 * (i : Int) ≠ 2 by omega,
      show 4 * (i : Int) + 2 ≠ 0 by omega,
      show (4 * (i : Int) + 2 = 2 ↔ i = 0) by omega,
      show (0 : Int) ≤ 4 * i by omega, show (0 : Int) ≤ 4 * i + 2 by omega,
      show ((4 * (i : Int) + 2) / 4).toNat = i by omega,
      show 4 * (i : Int) + 2 < 4 * (columns input : Int) ↔ i < columns input by omega] <;>
    (by_cases zero : i = 0 <;> simp [zero, positive])

private theorem denominatorCell (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    displayCell input lane (height i) =
      if i < bands input then
        some (digitGlyph (digitAt (if lane = 0 then input.1.den else input.2.den) i))
      else none := by
  rcases side with rfl | rfl <;>
    simp [displayCell, height,
      show 7 * (i : Int) ≠ -4 by omega, show 7 * (i : Int) ≠ -3 by omega,
      show (0 : Int) ≤ 7 * i by omega,
      show 7 * (i : Int) ≠ 7 * (bands input : Int) - 2 by omega]

private theorem pairedOperands
    {left right : FractionForm × FractionForm}
    (numerators : ∀ i ≤ min (columns left) (columns right), ∀ lane : Nat, lane = 0 ∨ lane = 2 →
        displayCell left (4 * (i : Int) + lane) (-4) =
        displayCell right (4 * (i : Int) + lane) (-4))
    (denominators : ∀ i ≤ min (bands left) (bands right), ∀ lane : Nat, lane = 0 ∨ lane = 2 →
        displayCell left lane (height i) = displayCell right lane (height i)) :
    left = right := by
  have numLeft (input : FractionForm × FractionForm) : width input.1.num ≤ columns input := by
    unfold columns; omega
  have numRight (input : FractionForm × FractionForm) : width input.2.num ≤ columns input := by
    unfold columns; omega
  apply Prod.ext <;> apply fraction_eq
  · apply eq_of_rows_through_edge (fits (numLeft left)) (fits (numLeft right))
    intro i hi
    have observed := numerators i hi 0 (Or.inl rfl)
    rw [numeratorCell left i 0 (Or.inl rfl), numeratorCell right i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (Nat.le_max_left (width left.1.den) (width left.2.den)))
      (fits (Nat.le_max_left (width right.1.den) (width right.2.den)))
    intro i hi
    have observed := denominators i hi 0 (Or.inl rfl)
    rw [denominatorCell left i 0 (Or.inl rfl), denominatorCell right i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (numRight left)) (fits (numRight right))
    intro i hi
    have observed := numerators i hi 2 (Or.inr rfl)
    rw [numeratorCell left i 2 (Or.inr rfl), numeratorCell right i 2 (Or.inr rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (Nat.le_max_right (width left.1.den) (width left.2.den)))
      (fits (Nat.le_max_right (width right.1.den) (width right.2.den)))
    intro i hi
    have observed := denominators i hi 2 (Or.inr rfl)
    rw [denominatorCell left i 2 (Or.inr rfl), denominatorCell right i 2 (Or.inr rfl)] at observed
    exact observed

theorem compareFraction : Function.Injective InkFractionCompare.display := by
  intro left right equal
  exact pairedOperands (fun i _ lane _ => cell_eq equal (4 * (i : Int) + lane) (-4))
    (fun i _ lane _ => cell_eq equal lane (height i))

private theorem routingNumerator (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) (within : i ≤ columns input) :
    (InkFractionArithmetic.display input).ink (4 * (i : Int) + lane, origin - 4) =
      displayCell input (4 * (i : Int) + lane) (-4) := by
  have enough : columns input + 1 ≤ panelWidth input := Nat.le_max_left ..
  have laneSmall : lane ≤ 2 := by rcases side with rfl | rfl <;> omega
  have before : 4 * (i : Int) + lane < panelX input := by unfold panelX; omega
  have high : 0 ≤ height (bands input) := by simp [height]; omega
  simp [InkFractionArithmetic.display, ge_iff_le, Int.not_le.mpr before, InkTranslate.translate,
    InkFractionCompare.display, worksheetRails, origin,
    show 4 * (i : Int) + lane ≠ -10 by omega,
    show (26 : Int) ≠ 30 + height (bands input) + 4 by omega]

private theorem routingDenominator (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    (InkFractionArithmetic.display input).ink (lane, origin + height i) =
      displayCell input lane (height i) := by
  have enough : columns input + 1 ≤ panelWidth input := Nat.le_max_left ..
  have laneSmall : lane ≤ 2 := by rcases side with rfl | rfl <;> omega
  have before : (lane : Int) < panelX input := by unfold panelX; omega
  have rail : (lane : Int) ≠ panelX input - 3 := by unfold panelX; omega
  simp [InkFractionArithmetic.display, ge_iff_le, Int.not_le.mpr before, InkTranslate.translate,
    InkFractionCompare.display, worksheetRails, origin, height, rail,
    show (lane : Int) ≠ -10 by omega, show (30 : Int) + 7 * i ≠ 20 by omega,
    show (30 : Int) + 7 * i ≠ 30 + 7 * (bands input : Int) + 4 by omega,
    show (30 : Int) + 7 * i - 30 = 7 * i by omega]

theorem fractionArithmetic : Function.Injective InkFractionArithmetic.display := by
  intro left right equal
  apply pairedOperands
  · intro i within lane side
    have observed := cell_eq equal (4 * (i : Int) + lane) (origin - 4)
    rwa [routingNumerator left i lane side (by omega),
      routingNumerator right i lane side (by omega)] at observed
  · intro i _ lane side
    have observed := cell_eq equal lane (origin + height i)
    rwa [routingDenominator left i lane side, routingDenominator right i lane side] at observed

private abbrev wholeWidth (input : FractionForm × Nat) :=
  width input.1.num + width input.2 + width input.1.den

private theorem wholeNumerator (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (2 * (i : Int), origin - 4) =
      if i < wholeWidth input then some (digitGlyph (digitAt input.1.num i)) else none := by
  have high : 0 ≤ height (width input.2) := by simp [height]; omega
  have wide : 0 < wholeWidth input := by unfold wholeWidth; have h := width_pos input.2; omega
  simp only [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, Int.sub_zero]
  have y : origin - 4 - origin = -4 := by omega
  have noDen : ¬ (origin - 4 = origin + height (width input.2) + 3) := by omega
  rw [ite_eq_right (fun condition => noDen condition.1), y, multiplication_bottom]
  have noRail : worksheetRails (origin + height (width input.2)) 0
      (2 * (i : Int)) (origin - 4) = none := by
    simp [worksheetRails, origin, show 2 * (i : Int) ≠ -10 by omega,
      show 2 * (i : Int) ≠ -3 by omega, show (26 : Int) ≠ 30 + height (width input.2) + 4 by omega]
  rw [noRail, Option.or_none]
  by_cases zero : i = 0 <;> simp [zero, wide]

private theorem wholeMultiplier (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (0, origin + height i) =
      if i < width input.2 then some (digitGlyph (digitAt input.2 i)) else none := by
  simp only [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, Int.sub_zero]
  have y : origin + height i - origin = height i := by omega
  have noDen : ¬ (origin + height i = origin + height (width input.2) + 3) := by
    simp [height]; omega
  rw [ite_eq_right (fun condition => noDen condition.1), y, multiplication_margin]
  have noRail : worksheetRails (origin + height (width input.2)) 0 0 (origin + height i) = none := by
    simp [worksheetRails, origin, height, show (30 : Int) + 7 * i ≠ 20 by omega,
      show (30 : Int) + 7 * i ≠ 30 + 7 * (width input.2 : Int) + 4 by omega]
  rw [noRail, Option.or_none]

private theorem wholeDenominator (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (4 * (i : Int), origin + height (width input.2) + 3) =
      if i < wholeWidth input then some (digitGlyph (digitAt input.1.den i)) else none := by
  have high : 0 ≤ height (width input.2) := by simp [height]; omega
  simp [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, displayOperands, wholeWidth,
    worksheetRails, origin, show (0 : Int) ≤ 4 * i by omega,
    show 4 * (i : Int) ≠ -10 by omega, show 4 * (i : Int) ≠ -3 by omega,
    show (30 : Int) + height (width input.2) + 3 ≠ 20 by omega,
    show (30 : Int) + height (width input.2) + 3 ≠ 30 + height (width input.2) + 4 by omega,
    show ¬ (30 ≤ (30 : Int) + height (width input.2) + 3 ∧
      (30 : Int) + height (width input.2) + 3 ≤ 30 + height (width input.2)) by omega,
    show (30 : Int) + height (width input.2) + 3 - 30 = height (width input.2) + 3 by omega,
    show height (width input.2) + 3 ≠ -4 by omega,
    show height (width input.2) + 3 ≠ -3 by omega,
    show ¬ (height (width input.2) + 3 + 4 ≤ height (width input.2)) by omega,
    show ¬ (height (width input.2) + 3 + 2 < height (width input.2)) by omega,
    show ¬ (height (width input.2) + 3 < height (width input.2)) by omega]
  norm_cast

theorem wholeFraction : Function.Injective InkFractionArithmetic.wholeDisplay := by
  intro a b equal
  have multiplier : a.2 = b.2 := by
    apply eq_of_padded_row (width_bound a.2) (width_bound b.2)
    intro i
    simpa only [wholeMultiplier] using cell_eq equal 0 (origin + height i)
  have num (input : FractionForm × Nat) : width input.1.num ≤ wholeWidth input := by unfold wholeWidth; omega
  have den (input : FractionForm × Nat) : width input.1.den ≤ wholeWidth input := by unfold wholeWidth; omega
  refine Prod.ext (fraction_eq ?_ ?_) multiplier
  · apply eq_of_padded_row (fits (num a)) (fits (num b))
    intro i
    simpa only [wholeNumerator] using cell_eq equal (2 * (i : Int)) (origin - 4)
  · apply eq_of_padded_row (fits (den a)) (fits (den b))
    intro i
    have observed := cell_eq equal (4 * (i : Int)) (origin + height (width a.2) + 3)
    rw [wholeDenominator a i, show origin + height (width a.2) + 3 =
      origin + height (width b.2) + 3 by rw [multiplier], wholeDenominator b i] at observed
    exact observed

end Grade4.InkSuiteDisplay
