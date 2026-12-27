import InkExprSyntax

/-! The decimal rows used in proofs of the expression worksheet. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open InkDecimal InkBand InkMultiply

/-- This proof representation agrees with the literal cells printed by the display. -/
def paddedDigits (n : Nat) : Nat → List Digit
  | 0 => []
  | width+1 => units n :: paddedDigits (n/10) width

@[simp] theorem paddedDigits_length (n width : Nat) : (paddedDigits n width).length = width := by
  induction width generalizing n <;> simp [paddedDigits, *]

theorem paddedDigits_get (n width i : Nat) :
    (paddedDigits n width)[i]? = if i < width then some (digitAt n i) else none := by
  induction width generalizing i n with
  | zero => simp [paddedDigits]
  | succ width ih =>
    cases i with
    | zero => simp [paddedDigits, digitAt_zero]
    | succ i => simp [paddedDigits, ih, digitAt_succ, Nat.succ_lt_succ_iff]

theorem paddedDigits_value (n width : Nat) :
    digitValue (paddedDigits n width) = n % 10^width := by
  induction width generalizing n with
  | zero => simp [paddedDigits, digitValue, Nat.mod_one]
  | succ width ih =>
    simp only [paddedDigits, digitValue, ih, units, Nat.pow_succ]
    rw [Nat.mul_comm (10^width) 10, Nat.mod_mul]

theorem fold_reverse (digits : List Digit) (seed : Nat) :
    digits.reverse.foldl (fun value d => 10*value+d.val) seed =
      seed*10^digits.length + digitValue digits := by
  induction digits with
  | nil => simp [digitValue]
  | cons digit rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons, digitValue, ih, Nat.pow_succ, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm 10 seed, Nat.mul_assoc, Nat.mul_comm 10 (10^rest.length)]
    omega

theorem paddedDigits_reverse_value (n width : Nat) (small : n < 10^width) :
    (paddedDigits n width).reverse.foldl (fun value d => 10*value+d.val) 0 = n := by
  rw [fold_reverse, paddedDigits_value, Nat.mod_eq_of_lt small]
  simp

theorem paddedDigits_digitValue (digits : List Digit) :
    paddedDigits (digitValue digits) digits.length = digits := by
  induction digits with
  | nil => rfl
  | cons digit tail ih =>
    have small := digit.isLt
    simp only [List.length_cons, digitValue, paddedDigits]
    congr 1
    · apply Fin.ext
      simp [units, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    · have carry : (digit.val + 10*digitValue tail)/10 = digitValue tail := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small, Nat.zero_add]
      rw [carry, ih]

def paddedColumns (left right width : Nat) : Columns :=
  (paddedDigits left width).zip (paddedDigits right width)

@[simp] theorem paddedColumns_length (left right width : Nat) :
    (paddedColumns left right width).length = width := by
  simp [paddedColumns, List.length_zip]

theorem paddedColumns_left (left right width : Nat) :
    (paddedColumns left right width).map Prod.fst = paddedDigits left width := by
  simp [paddedColumns, List.map_fst_zip]

theorem paddedColumns_right (left right width : Nat) :
    (paddedColumns left right width).map Prod.snd = paddedDigits right width := by
  simp [paddedColumns, List.map_snd_zip]

theorem paddedColumns_leftValue (left right width : Nat) :
    inputValue Prod.fst (paddedColumns left right width) = left % 10^width := by
  induction width generalizing left right with
  | zero => simp [paddedColumns, paddedDigits, inputValue, Nat.mod_one]
  | succ width ih =>
    simp only [paddedColumns, paddedDigits, List.zip_cons_cons, inputValue]
    change _ + 10 * inputValue Prod.fst (paddedColumns (left/10) (right/10) width) = _
    rw [ih, Nat.pow_succ, Nat.mul_comm (10^width) 10, Nat.mod_mul]
    rfl

theorem paddedColumns_rightValue (left right width : Nat) :
    inputValue Prod.snd (paddedColumns left right width) = right % 10^width := by
  induction width generalizing left right with
  | zero => simp [paddedColumns, paddedDigits, inputValue, Nat.mod_one]
  | succ width ih =>
    simp only [paddedColumns, paddedDigits, List.zip_cons_cons, inputValue]
    change _ + 10 * inputValue Prod.snd (paddedColumns (left/10) (right/10) width) = _
    rw [ih, Nat.pow_succ, Nat.mul_comm (10^width) 10, Nat.mod_mul]
    rfl

end Grade4.InkExpr
