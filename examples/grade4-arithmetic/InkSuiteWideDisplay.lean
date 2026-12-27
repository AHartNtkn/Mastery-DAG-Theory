import InkSuiteDisplay
import InkMixed
import InkLcm
import InkFractionRouting

/-! The digits on multiplication worksheets and interleaved tracks determine
the written operands, including the unchanged operands of fraction tasks. -/

set_option autoImplicit false

namespace Grade4.InkSuiteDisplay

open Ink InkDecimal InkBand InkMultiply InkDisplayDigits

theorem fits {n count : Nat} (enough : width n ≤ count) : n < 10 ^ count :=
  Nat.lt_of_lt_of_le (width_bound n) (Nat.pow_le_pow_right (by decide) enough)

theorem multiplication_bottom (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (2 * (i : Int), -4) =
      if i < w then some (digitGlyph (digitAt a i))
      else if i = 0 then some (digitGlyph 0) else none := by
  have start : 2 * (i : Int) = 0 ↔ i = 0 := by omega
  simp [displayOperands, height, start, show (0 : Int) ≤ 7 * m by omega, show (0 : Int) ≤ 2 * i by omega]

theorem multiplication_margin (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (0, height i) =
      if i < m then some (digitGlyph (digitAt b i)) else none := by
  simp [displayOperands, height,
    show 7 * (i : Int) ≠ -4 by omega, show 7 * (i : Int) ≠ -3 by omega,
    show (0 : Int) ≤ 7 * i by omega]

private theorem multiplication_initial (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (2 * (i : Int), -3) =
      if i < w then some (digitGlyph (digitAt initial i)) else none := by
  simp [displayOperands, show (0 : Int) ≤ 2 * i by omega]

private theorem sameMultiplication
    {a b initial w m a' b' initial' w' m' : Nat}
    (leftFits : width a ≤ w) (rightFits : width a' ≤ w')
    (leftHeader : width b ≤ m) (rightHeader : width b' ≤ m')
    (equal : displayOperands a b initial w m = displayOperands a' b' initial' w' m') :
    a = a' ∧ b = b' := by
  constructor
  · apply eq_of_padded_row (fits leftFits) (fits rightFits)
    intro i
    have observed := cell_eq equal (2 * (i : Int)) (-4)
    rw [multiplication_bottom, multiplication_bottom] at observed
    have leftPositive := width_pos a
    have rightPositive := width_pos a'
    by_cases zero : i = 0
    · subst i
      simpa [show 0 < w by omega, show 0 < w' by omega] using observed
    · simpa [zero] using observed
  · apply eq_of_padded_row (fits leftHeader) (fits rightHeader)
    intro i
    simpa only [multiplication_margin] using cell_eq equal 0 (height i)

theorem multiply : Function.Injective InkMultiply.display := by
  intro a b equal
  have operands := sameMultiplication (Nat.le_add_right ..) (Nat.le_add_right ..)
    (Nat.le_refl _) (Nat.le_refl _) equal
  exact Prod.ext operands.1 operands.2

theorem mixed : Function.Injective InkMixed.display := by
  intro a b equal
  have leftWidth : width a.whole ≤ (width a.whole + width a.den) := by
    omega
  have rightWidth : width b.whole ≤ (width b.whole + width b.den) := by
    omega
  have operands := sameMultiplication leftWidth rightWidth (Nat.le_refl _) (Nat.le_refl _) equal
  have remainder : a.rem = b.rem := by
    apply eq_of_padded_row
    · exact Nat.lt_trans a.rem_lt (fits (Nat.le_add_left (width a.den) (width a.whole)))
    · exact Nat.lt_trans b.rem_lt (fits (Nat.le_add_left (width b.den) (width b.whole)))
    · intro i
      have observed := cell_eq equal (2 * (i : Int)) (-3)
      change (displayOperands a.whole a.den a.rem (width a.whole + width a.den) (width a.den)).ink (2 * (i : Int), -3) =
        (displayOperands b.whole b.den b.rem (width b.whole + width b.den) (width b.den)).ink (2 * (i : Int), -3) at observed
      simpa only [multiplication_initial] using observed
  rcases a with ⟨_, _, _, _, _, _⟩
  rcases b with ⟨_, _, _, _, _, _⟩
  obtain ⟨whole, den⟩ := operands
  cases whole; cases den; cases remainder; rfl

private theorem lcmCell (a b : PositiveNat) (i offset : Nat) (lane : offset = 0 ∨ offset = 2) :
    (InkLcm.display (a,b)).ink (4 * (i : Int) + offset, -4) =
      if i < InkLcm.worksheetWidth a.val b.val
      then some (digitGlyph (digitAt (if offset = 0 then a.val else b.val) i)) else none := by
  rcases lane with rfl | rfl <;>
    simp (disch := omega) [InkLcm.display,
      show (0 : Int) ≤ 4 * i by omega,
      show (0 : Int) ≤ 4 * i + 2 by omega,
      show ((4 * (i : Int) + 2) / 4).toNat = i by omega,
      show 4 * (i : Int) + 2 < 4 * (InkLcm.worksheetWidth a.val b.val : Int) ↔
        i < InkLcm.worksheetWidth a.val b.val by omega]

theorem lcm : Function.Injective InkLcm.display := by
  intro a b equal
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  apply Prod.ext <;> apply Subtype.ext
  · apply eq_of_padded_row (fits (Nat.le_add_right (width a₁.val) (width a₂.val)))
      (fits (Nat.le_add_right (width b₁.val) (width b₂.val)))
    intro i
    have observed := cell_eq equal (4 * (i : Int) + (0 : Nat)) (-4)
    rw [lcmCell a₁ a₂ i 0 (Or.inl rfl), lcmCell b₁ b₂ i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_padded_row (fits (Nat.le_add_left (width a₂.val) (width a₁.val)))
      (fits (Nat.le_add_left (width b₂.val) (width b₁.val)))
    intro i
    have observed := cell_eq equal (4 * (i : Int) + (2 : Nat)) (-4)
    rw [lcmCell a₁ a₂ i 2 (Or.inr rfl), lcmCell b₁ b₂ i 2 (Or.inr rfl)] at observed
    exact observed

end Grade4.InkSuiteDisplay
