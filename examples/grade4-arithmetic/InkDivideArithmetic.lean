import InkDivide

/-! Arithmetic invariants for the bring-down and trial steps of decimal long division. -/

set_option autoImplicit false

namespace Grade4.InkDivide
open InkDecimal

/-- A trial subtracts the divisor if and only if its complement addition carries. -/
theorem trial_carry_correct (remainder divisor difference width : Nat) (carry : Carry)
    (differenceFits : difference < 10 ^ width)
    (equation : divisor + difference + 10 ^ width * carry.val = remainder + 10 ^ width) :
    (carry = 1 ↔ divisor ≤ remainder) ∧ (carry = 1 → difference = remainder - divisor) := by
  have casesCarry : carry.val = 0 ∨ carry.val = 1 := by omega
  rcases casesCarry with h | h
  · have zero : carry = 0 := Fin.ext h
    simp only [h, Nat.mul_zero, Nat.add_zero] at equation
    have order : remainder < divisor := by omega
    simp [zero, show ¬ divisor ≤ remainder by omega]
  · have one : carry = 1 := Fin.ext h
    simp only [h, Nat.mul_one] at equation
    have order : divisor ≤ remainder := by omega
    simp [one, order, show difference = remainder - divisor by omega]

/-- Bringing down a digit creates a subtotal dividend strictly below ten divisors. -/
theorem bring_down_bound (divisor remainder : Nat) (digit : Digit) (small : remainder < divisor) :
    digit.val + 10 * remainder < 10 * divisor := by
  have fits := digit.isLt
  omega

/-- Each successful subtraction decreases the remainder and increases the current quotient digit. -/
theorem successful_trial (divisor subtotal current remainder : Nat)
    (bound : subtotal < 10 * divisor)
    (invariant : subtotal = current * divisor + remainder)
    (succeeds : divisor ≤ remainder) :
    current + 1 < 10 ∧
      subtotal = (current + 1) * divisor + (remainder - divisor) ∧ remainder - divisor < remainder := by
  have nextBound : (current + 1) * divisor ≤ subtotal := by
    rw [Nat.add_mul, Nat.one_mul, invariant]
    omega
  refine ⟨?_, ?_, by omega⟩
  · apply Nat.lt_of_not_ge
    intro overflow
    have := Nat.mul_le_mul_right divisor overflow
    omega
  · rw [Nat.add_mul, Nat.one_mul, invariant]
    omega

/-- Bring-down and local trials extend a correct processed by one digit. -/
theorem extend_prefix (processed quotient remainder divisor digit nextDigit nextRemainder : Nat)
    (prior : processed = quotient * divisor + remainder)
    (trials : digit + 10 * remainder = nextDigit * divisor + nextRemainder)
    (done : nextRemainder < divisor) :
    digit + 10 * processed = (nextDigit + 10 * quotient) * divisor + nextRemainder ∧
      nextRemainder < divisor := by
  refine ⟨?_, done⟩
  rw [prior, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega


theorem bringColumns_divisor (digit : Digit) (columns : Columns) :
    inputValue Prod.snd (bringColumns digit columns) = inputValue Prod.snd columns := by
  induction columns generalizing digit <;> simp_all [inputValue, bringColumns]

private theorem bringColumns_overflow (digit : Digit) (columns : Columns) :
    ∃ overflow : Nat, inputValue Prod.fst (bringColumns digit columns) +
      10 ^ columns.length * overflow = digit.val + 10 * inputValue Prod.fst columns := by
  induction columns generalizing digit with
  | nil => exact ⟨digit.val, by simp [inputValue, bringColumns]⟩
  | cons head tail ih =>
    obtain ⟨overflow, shifted⟩ := ih head.1
    refine ⟨overflow, ?_⟩
    simp only [bringColumns, inputValue, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (10 ^ tail.length) 10, Nat.mul_assoc]
    omega

theorem bringColumns_remainder (digit : Digit) (columns : Columns)
    (fits : digit.val + 10 * inputValue Prod.fst columns < 10 ^ columns.length) :
    inputValue Prod.fst (bringColumns digit columns) = digit.val + 10 * inputValue Prod.fst columns := by
  obtain ⟨overflow, value⟩ := bringColumns_overflow digit columns
  cases overflow with
  | zero => simpa using value
  | succ overflow =>
    rw [Nat.mul_succ] at value
    omega

/-- Folding incoming big-endian digits is equivalent to reading their reverse. -/
theorem fold_big_endian (digits : List Digit) (prefixValue : Nat) :
    digits.foldl (fun value digit => digit.val + 10 * value) prefixValue =
      InkBand.digitValue digits.reverse + 10 ^ digits.length * prefixValue := by
  have concatenate (a b : List Digit) :
      InkBand.digitValue (a ++ b) = InkBand.digitValue a + 10 ^ a.length * InkBand.digitValue b := by
    induction a with
    | nil => simp [InkBand.digitValue]
    | cons digit tail ih =>
      simp only [List.cons_append, InkBand.digitValue, ih, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (10 ^ tail.length) 10, Nat.mul_assoc, Nat.mul_add]
      omega
  induction digits generalizing prefixValue with
  | nil => simp [InkBand.digitValue]
  | cons digit rest ih =>
    simp only [List.foldl_cons, ih, List.reverse_cons, concatenate, List.length_cons,
      List.length_reverse, InkBand.digitValue, Nat.mul_zero, Nat.add_zero, Nat.pow_succ,
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

end Grade4.InkDivide
