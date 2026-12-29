import Divisibility
import Effort

/-! Draft: the digit-sum test for 3 helps with testing whether one number divides another. This takes about a minute to check, and
`build.sh` leaves it out. -/

set_option autoImplicit false

namespace Ink.DivisibilityEffort

open Divisibility

/-- Does this divisor go into this number? -/
def subject : Subject Mark Problem where
  page := page
  right problem last := last.at (0, 2) = some (.verdict (problem.2 % problem.1.val = 0))

/-- 3 into 51. -/
def question : Problem := (⟨3, by decide⟩, 51)

/-- Every mark that long division, or the digit sum, writes for this question. -/
def written : Page Mark := page question ++ [false, true].flatMap fun bySum =>
  (blanks bySum question).filterMap fun place => (finished bySum question place).map (place, ·)

def few (steps : List (Step Mark)) : List (Step Mark) := steps.filter (·.canCome (page question) written)

theorem inside : Stays (page question) written (subject.start question) := stays_start subject (by decide +kernel)

/-- With long division mastered, seeing whether 3 goes into 51 takes 10 while the test is new. -/
theorem without : EndsRight (division ++ test) (subject.right question) 12 (subject.start question) ∧
    mean (division ++ test) (fun way => (total (division ++ test) test (subject.start question) way : Nat)) 12 (subject.start question) = 10 := by
  have closed : Closed (division ++ test) (page question) written := by decide +kernel
  rw [work_within closed _ inside]
  exact ⟨(ends_within closed _ _ inside).mpr (by change EndsRight (few (division ++ test)) _ _ _; decide +kernel),
    by change mean (few (division ++ test)) (fun way => (total (few (division ++ test)) (few test) _ way : Nat)) _ _ = 10; decide +kernel⟩

/-- With the digit-sum test mastered as well, it takes 8 on average. The learner may use either way. -/
theorem withTrick : EndsRight ((division ++ trick) ++ test) (subject.right question) 12 (subject.start question) ∧
    mean ((division ++ trick) ++ test) (fun way => (total ((division ++ trick) ++ test) test (subject.start question) way : Nat)) 12
      (subject.start question) = 8 := by
  have closed : Closed ((division ++ trick) ++ test) (page question) written := by decide +kernel
  rw [work_within closed _ inside]
  exact ⟨(ends_within closed _ _ inside).mpr (by change EndsRight (few ((division ++ trick) ++ test)) _ _ _; decide +kernel),
    by change mean (few ((division ++ trick) ++ test)) (fun way => (total (few ((division ++ trick) ++ test)) (few test) _ way : Nat)) _ _ = 8; decide +kernel⟩

/-- The digit-sum test helps with testing a divisor, for a learner who has mastered long division. -/
theorem trick_helps : Helps subject division trick test := by
  refine .inl ⟨question, 8, ⟨run (few (division ++ test)) 7 (subject.start question), ?_, ?_⟩, ⟨10, ?_⟩, ?_, ?_⟩
  · have closed : Closed (division ++ test) (page question) written := by decide +kernel
    exact reaches_within closed inside (run_reaches _ _ _)
  · have : ∃ step ∈ few test, step.acts (run (few (division ++ test)) 7 (subject.start question)) ≠ [] := by decide +kernel
    obtain ⟨step, member, offers⟩ := this
    exact ⟨step, (List.mem_filter.mp member).1, offers⟩
  · exact (answers_iff subject _ without.1).mpr (by rw [without.2]; exact Rat.le_refl)
  · exact (answers_iff subject _ withTrick.1).mpr (by rw [withTrick.2]; exact Rat.le_refl)
  · rw [answers_iff subject _ without.1, without.2]; decide

#print axioms trick_helps

end Ink.DivisibilityEffort
