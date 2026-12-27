import InkMultiply

/-! Recovering decimal operands from observations of a written board. -/

set_option autoImplicit false

namespace Grade4.InkDisplayDigits

open Ink InkDecimal InkBand

theorem cell_eq {left right : Board limits} (equal : left = right) (x y : Int) :
    left.ink (x, y) = right.ink (x, y) :=
  congrArg (fun board => board.ink (x, y)) equal

@[simp] theorem digitGlyph_eq {a b : Digit} : digitGlyph a = digitGlyph b ↔ a = b :=
  ⟨fun equal => Fin.ext (congrArg (fun g : Glyph limits => g.val) equal), congrArg digitGlyph⟩

theorem mapped_digits_eq {left right : List Digit}
    (equal : ∀ i : Nat, left[i]?.map digitGlyph = right[i]?.map digitGlyph) :
    left = right := by
  apply List.ext_getElem?
  intro i
  specialize equal i
  cases hl : left[i]? <;> cases hr : right[i]? <;> simp_all

theorem digitValue_map (select : Digit × Digit → Digit) (columns : Columns) :
    digitValue (columns.map select) = inputValue select columns := by
  induction columns with
  | nil => rfl
  | cons _ rest ih => simp [digitValue, inputValue, ih]

theorem digitValue_append_zeros (digits : List Digit) (padding : Nat) :
    digitValue (digits ++ List.replicate padding 0) = digitValue digits := by
  induction digits with
  | nil =>
    simp only [List.nil_append, digitValue]
    induction padding with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, digitValue, ih]
  | cons _ _ ih => simp [digitValue, ih]

theorem columns_eq_of_rows {left right : Columns}
    (first : ∀ i : Nat, left[i]?.map (digitGlyph ∘ Prod.fst) =
      right[i]?.map (digitGlyph ∘ Prod.fst))
    (second : ∀ i : Nat, left[i]?.map (digitGlyph ∘ Prod.snd) =
      right[i]?.map (digitGlyph ∘ Prod.snd)) :
    left = right := by
  apply List.ext_getElem?
  intro i
  specialize first i
  specialize second i
  cases hl : left[i]? <;> cases hr : right[i]? <;> simp_all [Prod.ext_iff]

theorem decimalColumns_eq {a b c d : Nat} (equal : decimalColumns a b = decimalColumns c d) :
    (a, b) = (c, d) := by
  have first := congrArg (inputValue Prod.fst) equal
  have second := congrArg (inputValue Prod.snd) equal
  rw [(decimalColumns_values a b).1, (decimalColumns_values c d).1] at first
  rw [(decimalColumns_values a b).2, (decimalColumns_values c d).2] at second
  exact Prod.ext first second

theorem eq_of_digits {a b length : Nat}
    (smallA : a < 10 ^ length) (smallB : b < 10 ^ length)
    (equal : ∀ i < length, InkMultiply.digitAt a i = InkMultiply.digitAt b i) :
    a = b := by
  induction length generalizing a b with
  | zero => simp at smallA smallB; omega
  | succ n ih =>
    have power : 10 ^ (n + 1) = 10 ^ n * 10 := Nat.pow_succ ..
    have head := congrArg Fin.val (equal 0 (by omega))
    simp [InkMultiply.digitAt, units] at head
    have tail : a / 10 = b / 10 := by
      apply ih (by rw [power] at smallA; omega) (by rw [power] at smallB; omega)
      intro i hi
      simpa only [InkMultiply.digitAt_succ] using equal (i + 1) (by omega)
    omega

/-- Equal worksheet rows of decimal digits with sufficient width encode equal values. -/
theorem eq_of_padded_row {a b leftWidth rightWidth : Nat}
    (smallA : a < 10 ^ leftWidth) (smallB : b < 10 ^ rightWidth)
    (equal : ∀ i : Nat,
      (if i < leftWidth then some (digitGlyph (InkMultiply.digitAt a i)) else none) =
      (if i < rightWidth then some (digitGlyph (InkMultiply.digitAt b i)) else none)) :
    a = b := by
  have widths : leftWidth = rightWidth := by
    rcases Nat.lt_trichotomy leftWidth rightWidth with less | equalWidth | greater
    · simpa [less] using equal leftWidth
    · exact equalWidth
    · simpa [greater] using equal rightWidth
  subst rightWidth
  apply eq_of_digits smallA smallB
  intro i hi
  simpa [hi] using equal i

end Grade4.InkDisplayDigits
