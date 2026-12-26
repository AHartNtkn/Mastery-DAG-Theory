import Std

namespace Grade4.Methods

/-- Split off the units digit. -/
abbrev splitDigit (n : Nat) : Nat × Nat := (n / 10, n % 10)

/-- Put a units digit below the already written higher columns. -/
def appendDigit (higher digit : Nat) : Nat := 10 * higher + digit

/-- Add two digits and the incoming carry, producing the new carry and digit. -/
def addDigitColumn (left right carry : Nat) : Nat × Nat :=
  splitDigit (left + right + carry)

/-- Add from the units column upwards, carrying into the next column. -/
def addColumns (a b carry : Nat) : Nat :=
  if _h : a = 0 ∧ b = 0 then carry
  else
    let ah := (splitDigit a).1
    let al := (splitDigit a).2
    let bh := (splitDigit b).1
    let bl := (splitDigit b).2
    let (nextCarry, digit) := addDigitColumn al bl carry
    appendDigit (addColumns ah bh nextCarry) digit
termination_by a + b
decreasing_by
  omega

theorem addColumns_eq (a b carry : Nat) : addColumns a b carry = a + b + carry := by
  rw [addColumns]
  split
  · omega
  · simp only [appendDigit, addDigitColumn]
    rw [addColumns_eq]
    omega
termination_by a + b
decreasing_by omega

/-- Subtract from the units column upwards, borrowing from the next column. -/
def subtractColumns (a b borrow : Nat) : Nat :=
  if _h : a = 0 ∧ b = 0 then 0
  else
    let ah := (splitDigit a).1
    let al := (splitDigit a).2
    let bh := (splitDigit b).1
    let bl := (splitDigit b).2
    let need := bl + borrow
    if al < need then
      appendDigit (subtractColumns ah bh 1) (al + 10 - need)
    else
      appendDigit (subtractColumns ah bh 0) (al - need)
termination_by a + b
decreasing_by all_goals omega

theorem subtractColumns_eq (a b borrow : Nat) (small : borrow ≤ 1)
    (valid : b + borrow ≤ a) : subtractColumns a b borrow = a - (b + borrow) := by
  rw [subtractColumns]
  split
  · omega
  · simp only [appendDigit]
    by_cases h : a % 10 < b % 10 + borrow
    · rw [ite_eq_left h]
      rw [subtractColumns_eq _ _ 1 (by decide) (by omega)]
      omega
    · rw [ite_eq_right h, subtractColumns_eq _ _ 0 (by decide) (by omega)]
      omega
termination_by a + b
decreasing_by all_goals omega

/-- Multiply one column and split the result into its carry and units digit. -/
def multiplyDigitColumn (digit multiplier carry : Nat) : Nat × Nat :=
  splitDigit (digit * multiplier + carry)

/-- Multiply by one digit, propagating carry from each column to the next. -/
def multiplyByDigit (a digit carry : Nat) : Nat :=
  if _h : a = 0 then carry
  else
    let column := multiplyDigitColumn (splitDigit a).2 digit carry
    appendDigit (multiplyByDigit (splitDigit a).1 digit column.1) column.2
termination_by a
decreasing_by omega

theorem multiplyByDigit_eq (a digit carry : Nat) :
    multiplyByDigit a digit carry = a * digit + carry := by
  rw [multiplyByDigit]
  split
  · simp_all
  · simp only [multiplyDigitColumn, appendDigit]
    rw [multiplyByDigit_eq, Nat.mul_add, ← Nat.mul_assoc]
    have place : a * digit =
        (10 * (a / 10)) * digit + (a % 10) * digit := by
      conv => lhs; rw [← Nat.div_add_mod a 10, Nat.add_mul]
    rw [place]
    omega
termination_by a
decreasing_by omega

/-- Write the shifted partial products and add them. -/
def multiplyColumns (a b : Nat) : Nat :=
  if _h : b = 0 then 0
  else
    let higher := (splitDigit b).1
    let digit := (splitDigit b).2
    addColumns (appendDigit (multiplyColumns a higher) 0) (multiplyByDigit a digit 0) 0
termination_by b
decreasing_by omega

theorem multiplyColumns_eq (a b : Nat) : multiplyColumns a b = a * b := by
  rw [multiplyColumns]
  split
  · simp_all
  · simp only [addColumns_eq, appendDigit, multiplyByDigit_eq, Nat.add_zero]
    rw [multiplyColumns_eq]
    conv => rhs; rw [← Nat.div_add_mod b 10, Nat.mul_add]
    rw [Nat.mul_left_comm]
termination_by b
decreasing_by omega

/-- Compare higher columns first, then compare the units digits on a tie. -/
def compareColumns (a b : Nat) : Ordering :=
  if _h : a < 10 ∧ b < 10 then compare a b
  else
    let ah := (splitDigit a).1
    let al := (splitDigit a).2
    let bh := (splitDigit b).1
    let bl := (splitDigit b).2
    match compareColumns ah bh with
    | .eq => compare al bl
    | order => order
termination_by a + b
decreasing_by all_goals omega

theorem compareColumns_eq (a b : Nat) : compareColumns a b = compare a b := by
  rw [compareColumns]
  split
  · rfl
  · dsimp only
    rw [compareColumns_eq, Nat.compare_eq_ite_lt (a / 10) (b / 10)]
    by_cases low : a / 10 < b / 10
    · simp [low, Nat.compare_eq_ite_lt, show a < b by omega]
    · by_cases high : b / 10 < a / 10
      · simp [low, high, Nat.compare_eq_ite_lt, show b < a by omega, show ¬a < b by omega]
      · simp [low, high, Nat.compare_eq_ite_lt, show a < b ↔ a % 10 < b % 10 by omega,
          show b < a ↔ b % 10 < a % 10 by omega]
termination_by a + b
decreasing_by all_goals omega

/-- Fit one quotient digit by subtracting the divisor at most nine times. -/
def divideDigit (divisor : Nat) : Nat → Nat → Nat × Nat
  | 0, incoming => (0, incoming)
  | room + 1, incoming =>
    if compareColumns incoming divisor = .lt then (0, incoming)
    else
      let next := divideDigit divisor room (subtractColumns incoming divisor 0)
      (next.1 + 1, next.2)

theorem divideDigit_spec (divisor room incoming : Nat) (fits : incoming < (room + 1) * divisor) :
    incoming = (divideDigit divisor room incoming).1 * divisor +
      (divideDigit divisor room incoming).2 ∧
    (divideDigit divisor room incoming).2 < divisor ∧ (divideDigit divisor room incoming).1 ≤ room := by
  induction room generalizing incoming with
  | zero => simpa [divideDigit] using fits
  | succ room ih =>
      rw [divideDigit]
      by_cases h : incoming < divisor
      · simp [compareColumns_eq, Nat.compare_eq_ite_lt, h]
      · have order : compareColumns incoming divisor ≠ .lt := by
          simp only [compareColumns_eq, Nat.compare_eq_ite_lt, ite_eq_right h]
          split <;> decide
        rw [ite_eq_right order, subtractColumns_eq _ _ 0 (by decide) (by omega), Nat.add_zero]
        have prior := ih (incoming - divisor) (by rw [Nat.succ_mul] at fits; omega)
        simp only [Nat.succ_mul]
        omega

/-- Bring down one decimal column at a time, from the highest column to the units. -/
def longDivision (dividend divisor : Nat) : Nat × Nat :=
  if _h : dividend = 0 then (0, 0)
  else
    let previous := longDivision (splitDigit dividend).1 divisor
    let column := divideDigit divisor 9 (appendDigit previous.2 (splitDigit dividend).2)
    (appendDigit previous.1 column.1, column.2)
termination_by dividend
decreasing_by omega

theorem longDivision_spec (a b : Nat) (hb : 0 < b) :
    a = (longDivision a b).1 * b + (longDivision a b).2 ∧ (longDivision a b).2 < b := by
  rw [longDivision]
  split
  · simp_all
  · dsimp only
    have prior := longDivision_spec (a / 10) b hb
    have digit := divideDigit_spec b 9 (appendDigit (longDivision (a / 10) b).2 (a % 10))
      (by simp only [appendDigit]; omega)
    refine ⟨?_, digit.2.1⟩
    simp only [appendDigit, Nat.add_mul, Nat.mul_assoc] at *
    omega
termination_by a
decreasing_by omega

theorem longDivision_eq (a b : Nat) (hb : 0 < b) :
    longDivision a b = (a / b, a % b) := by
  cases h : longDivision a b with
  | mk q r =>
    obtain ⟨eqn, rem⟩ := longDivision_spec a b hb
    simp only [h] at eqn rem
    rw [eqn, Nat.mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt rem, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt rem]

end Grade4.Methods
