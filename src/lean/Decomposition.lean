import Std

/-!
Draft. A comparison of two complete, feasible curricula for the same tasks,
learner preparation and exercise mix. Each entry is the residual burden of
one taught lesson, including its practice, in common nonnegative integer units.
The same assessor must account for the work in *all* lessons on each side,
including newly taught prerequisites. These are assumptions on measurement.
The arithmetic below cannot establish them or infer a price for a lesson.
-/

namespace Decomposition

/-- A fixed cost per separately taught lesson plus the work left to learn. -/
def burden (fee : Nat) (lessons : List Nat) : Nat :=
  fee * lessons.length + lessons.sum

/-- Aggregate savings must strictly exceed the cost of the extra lessons.
This form avoids truncated subtraction when the proposed work increases. -/
theorem break_even (fee k : Nat) (before after : List Nat)
    (added : after.length = before.length + k) :
    burden fee after < burden fee before ↔
      after.sum + fee * k < before.sum := by
  unfold burden
  rw [added, Nat.mul_add]
  omega

/-- Renaming or partitioning work with no real savings cannot buy a win. -/
theorem no_free_split (fee : Nat) (before after : List Nat)
    (more : before.length ≤ after.length) (work : before.sum ≤ after.sum) :
    burden fee before ≤ burden fee after :=
  Nat.add_le_add (Nat.mul_le_mul_left fee more) work

/-- Even across many edits, keeping the original budget bounds the final
lesson count. The bound applies to arbitrary rewrites, including merges. -/
theorem lesson_bound (fee : Nat) (positive : 0 < fee) (before after : List Nat)
    (within : burden fee after ≤ burden fee before) :
    after.length ≤ burden fee before / fee := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ _) within

/-- A positive fee alone does not protect an assessor who scores a convex
function of each reported chunk. With unit fee and squared loads, drawing
a boundary halfway through four units of work wins without saving any work. -/
theorem paper_split :
    ([2, 2] : List Nat).sum = [4].sum ∧
    burden 1 ([2, 2].map (fun n => n * n)) < burden 1 ([4].map (fun n => n * n)) ∧
    burden 1 [4] < burden 1 [2, 2] := by
  decide

/-- The converse hazard: hiding two lessons inside one label earns a discount
under the linear rule whenever the assessor takes labels at face value. -/
theorem hidden_boundary (fee a b : Nat) (positive : 0 < fee) :
    burden fee [a + b] < burden fee [a, b] := by
  simp [burden, Nat.mul_succ]
  omega

end Decomposition
