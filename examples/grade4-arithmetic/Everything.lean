import Adding
import Dividing

/-! Every skill still comes out right for a learner who knows all of them.

A skill is added here with its rules. Then each of the others is checked again: a new rule must look for a mark that never comes up in their problems. A rule
that doesn't can start in the middle of another calculation. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Everything

open Columns Together

/-- Everything that the learner knows. -/
def known : List (Step Mark) := places ++ (sums ++ columns) ++ Subtracting.inSteps ++ Multiplying.inSteps ++ Dividing.dividing

/-- The learner knows the same if the rules are listed in another order, with those of one skill first. -/
theorem same_known {first others : List (Step Mark)} (same : ∀ step, step ∈ first ++ others ↔ step ∈ known) {right : Page Mark → Bool} {count : Nat} {work : Work Mark}
    (ends : EndsRight (steps (first ++ others)) right count work) : EndsRight (steps known) right count work :=
  endsRight_same (fun entry => by simp only [steps, List.mem_map, same]) ends

theorem addition_right (problem : ColumnAddition.Problem) : ∃ count, EndsRight (steps known) (Adding.added problem) count ⟨Adding.page problem, []⟩ :=
  let ⟨count, ends⟩ := Adding.addition_right (others := places ++ Subtracting.inSteps ++ Multiplying.inSteps ++ Dividing.dividing) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, List.mem_append]; grind) ends⟩

theorem subtraction_right (problem : Subtracting.Problem) : ∃ count, EndsRight (steps known) (Subtracting.subject.right problem) count ⟨Subtracting.page problem, []⟩ :=
  ⟨_, same_known (first := Subtracting.inSteps) (others := places ++ (sums ++ columns) ++ Multiplying.inSteps ++ Dividing.dividing) (fun step => by simp only [known, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.subtraction_right (looks_of (by decide +kernel)) problem)⟩

theorem multiplication_right (problem : Multiplying.Problem) : ∃ count, EndsRight (steps known) (Multiplying.subject.right problem) count ⟨Multiplying.page problem, []⟩ :=
  ⟨_, same_known (first := Multiplying.inSteps) (others := places ++ (sums ++ columns) ++ Subtracting.inSteps ++ Dividing.dividing) (fun step => by simp only [known, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.multiplication_right (looks_of (by decide +kernel)) problem)⟩

theorem division_right (problem : Dividing.Problem) : ∃ count, EndsRight (steps known) (Dividing.divided problem) count ⟨Dividing.page problem, []⟩ :=
  let ⟨count, ends⟩ := Dividing.division_right (others := places ++ (sums ++ columns) ++ Multiplying.inSteps) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, Dividing.all, List.mem_append]; grind) ends⟩

end Ink.Everything
