import InkDisplayDigits
import InkWorksheet

/-! Ordinary decimal numerals as a notation for natural numbers. -/

set_option autoImplicit false

namespace Grade4.InkDecimalNotation

open Ink InkDecimal

theorem columns_length (a b : Nat) : ∀ i, i < (decimalColumns a b).length →
    (decimalColumns a b)[i]? = some (InkMultiply.digitAt a i, InkMultiply.digitAt b i) := by
  fun_induction decimalColumns a b with
  | case1 a b small =>
    intro i less
    obtain rfl : i = 0 := by simp at less; omega
    simp [InkMultiply.digitAt_zero]
  | case2 a b large ih =>
    intro i less
    cases i with
    | zero => simp [InkMultiply.digitAt_zero]
    | succ i =>
      simp only [List.length_cons] at less
      simp [ih i (by omega), InkMultiply.digitAt_succ]

theorem width_small {n : Nat} (small : n < 10) : InkMultiply.width n = 1 := by
  unfold InkMultiply.width
  rw [decimalColumns]
  simp [small]

theorem width_large {n : Nat} (large : ¬ n < 10) :
    InkMultiply.width n = InkMultiply.width (n / 10) + 1 := by
  unfold InkMultiply.width
  rw [decimalColumns.eq_def n 0]
  simp [large]

theorem length_max (a b : Nat) :
    (decimalColumns a b).length = max (InkMultiply.width a) (InkMultiply.width b) := by
  fun_induction decimalColumns a b with
  | case1 a b small => simp [width_small small.1, width_small small.2]
  | case2 a b large ih =>
    have pa := InkMultiply.width_pos (a / 10)
    have pb := InkMultiply.width_pos (b / 10)
    rw [List.length_cons, ih]
    by_cases sa : a < 10 <;> by_cases sb : b < 10
    · exact absurd ⟨sa, sb⟩ large
    · have := width_small (show a / 10 < 10 by omega)
      rw [width_small sa, width_large sb]; omega
    · have := width_small (show b / 10 < 10 by omega)
      rw [width_large sa, width_small sb]; omega
    · rw [width_large sa, width_large sb]; omega

/-- Ordinary decimal digits, units first. -/
def decimal (n : Nat) : List (Glyph InkDecimal.limits) :=
  (decimalColumns n 0).map (digitGlyph ∘ Prod.fst)

theorem decimal_length (n : Nat) : (decimal n).length = InkMultiply.width n := by
  simp [decimal, InkMultiply.width]

theorem decimal_get (n i : Nat) (less : i < InkMultiply.width n) :
    (decimal n)[i]? = some (digitGlyph (InkMultiply.digitAt n i)) := by
  simp [decimal, columns_length n 0 i less]

theorem beyond (n i : Nat) (past : InkMultiply.width n ≤ i) : InkMultiply.digitAt n i = 0 := by
  have bound := InkMultiply.width_bound n
  have power : 10 ^ InkMultiply.width n ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) past
  simp [InkMultiply.digitAt, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bound power), units]

theorem decimal_injective {a b : Nat} (same : decimal a = decimal b) : a = b := by
  have widths : InkMultiply.width a = InkMultiply.width b := by
    rw [← decimal_length, ← decimal_length, same]
  refine InkDisplayDigits.eq_of_digits (InkMultiply.width_bound a) (widths ▸ InkMultiply.width_bound b) ?_
  intro i less
  have cells := decimal_get a i less
  rw [same, decimal_get b i (widths ▸ less)] at cells
  exact Fin.ext (congrArg Fin.val (Option.some.inj cells)).symm

/-- Decimal numerals, units first and without extra zeros. -/
def numerals : Notation InkDecimal.limits Nat where
  writes n words := words = [decimal n]
  writable _ := ⟨_, rfl⟩
  readable first second := decimal_injective (List.cons.inj (first.symm.trans second)).1

/-- One digit of a numeral, or the zero with which the sheet pads a short one. -/
def digitCell (width value place : Nat) : Cell InkDecimal.limits :=
  if place < width then .glyph value 0 place else .mark (some (digitGlyph 0))

end Grade4.InkDecimalNotation
