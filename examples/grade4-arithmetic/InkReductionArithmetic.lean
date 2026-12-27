import Tasks

/-! Arithmetic correctness of reduction by two exact quotient divisions. -/

set_option autoImplicit false

namespace Grade4.InkReduction

/-- Exact quotients by the gcd give a positive denominator and represent the
same value in lowest terms. -/
theorem quotients_reduced (num den gcd upper lower : Nat) (positive : 0 < den)
    (greatest : gcd = num.gcd den) (upperExact : upper * gcd = num)
    (lowerExact : lower * gcd = den) :
    ∃ result : FractionForm, result.num = upper ∧ result.den = lower ∧
      result.ReducedValue num den := by
  have gcdPos : 0 < gcd := greatest ▸ Nat.gcd_pos_of_pos_right num positive
  have lowerPos : 0 < lower := by
    cases lower with
    | zero => simp [← lowerExact] at positive
    | succ n => omega
  refine ⟨⟨upper,lower,lowerPos⟩, rfl, rfl, ?_, ?_⟩
  · have factor := Nat.gcd_mul_right upper gcd lower
    rw [upperExact, lowerExact, ← greatest] at factor
    apply Nat.mul_right_cancel gcdPos
    simpa using factor.symm
  · change upper * den = num * lower
    rw [← upperExact, ← lowerExact]
    ac_rfl

end Grade4.InkReduction
