import Decimals

/-! Every task comes out right for a learner who knows all the rules.

Most tasks are written on pages with several calculations, and one proof shows that all rules together do what the phases say (`Following.lean`). Column addition and column subtraction are also asked
on pages of their own. There, every other rule looks for a mark that never comes up. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Everything

open Columns Together Ledger

/-- Everything that the learner knows. -/
def known : List (Step Mark) := Ledger.rules phases

/-- The learner knows the same if the rules are listed in another order, with those of one skill first. -/
theorem same_known {first others : List (Step Mark)} (same : ∀ step, step ∈ first ++ others ↔ step ∈ known) {right : Page Mark → Bool} {count : Nat} {work : Work Mark}
    (ends : EndsRight (steps (first ++ others)) right count work) : EndsRight (steps known) right count work :=
  endsRight_same (fun entry => by simp only [steps, List.mem_map, same]) ends

theorem addition_right (problem : ColumnAddition.Problem) : ∃ count, EndsRight (steps known) (Adding.added problem) count ⟨Adding.page problem, []⟩ :=
  let ⟨count, ends⟩ := Adding.addition_right (others := working phases ++ Dividing.comparing ++ Subtracting.inSteps ++ OneDigit.all) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, Ledger.rules, calculating, List.mem_append]; grind) ends⟩

theorem subtraction_right (problem : Subtracting.Problem) : ∃ count, EndsRight (steps known) (Subtracting.subject.right problem) count ⟨Subtracting.page problem, []⟩ :=
  ⟨_, same_known (first := Subtracting.inSteps) (others := working phases ++ Dividing.comparing ++ (sums ++ columns) ++ OneDigit.all) (fun step => by simp only [known, Ledger.rules, calculating, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.subtraction_right (looks_of (by decide +kernel)) problem)⟩

/-- A task with several calculations comes out right with everything known. -/
theorem several_right {Input Output : Type} {written : Notation Input Output Mark} {input : Input} {output : Output} (comes : ComesTo phases written input output) {right : Page Mark → Bool}
    (good : ∀ last : Page Mark, last.Shows (written.toLayout.answer input output) → right last) : ∃ count, EndsRight (steps known) right count ⟨written.question input, []⟩ := by
  obtain ⟨run, follows, question, settles, ends⟩ := comes
  exact settles.ends fun last is_ => good last (ends last is_)

end Ink.Everything
