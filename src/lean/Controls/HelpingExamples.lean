import Helping
import Filling

/-! Small examples of what helps and what doesn't. -/

set_option autoImplicit false

namespace Ink.HelpingExamples

/-! A slow method and quick ones. The learner gets from mark 100 to mark 99, and the next rule goes on from there. -/

def subject : Subject Nat Bool where
  page _ := [((0, 0), 100)]
  right last page := page.any (·.2 = if last then 98 else 99)

/-- From 100 over 11, 12, 13 and 14 to 99, always one place further. -/
def slow : List (Step Nat) := [(100, 11), (11, 12), (12, 13), (13, 14), (14, 99)].map fun (old, new) => see [((0, 0), some old), ((1, 0), none)] (1, 0) new
/-- From 100 to 99 in one move. -/
def quick : List (Step Nat) := [see [((0, 0), some 100), ((1, 0), none)] (1, 0) 99]
/-- The same, but with a mark in the middle. -/
def copy : List (Step Nat) := [see [((0, 0), some 100), ((1, 0), none)] (1, 0) 21, see [((0, 0), some 21), ((1, 0), none)] (1, 0) 99]
def next : List (Entry Nat) := steps [see [((0, 0), some 99)] (0, 1) 98]

/-- A quick method helps with what comes next, if the learner only has a slow one. -/
theorem quick_helps : Helps subject (steps slow) (steps quick) next [(true, 1)] :=
  (helps_iff subject (count := 7) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

/-- Another method that is no better than the quick one doesn't help. -/
theorem copy_no_help : ¬ Helps subject (steps slow ++ steps quick) (steps copy) next [(true, 1)] :=
  mt (helps_iff subject (count := 7) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mp (by decide +kernel)

/-! A second method. The learner can already get from 100 to 99 the slow way. The new skill finishes a shorter way that another skill starts.
The questions can be answered without either, but the new skill can't be practised without the other one. -/

def start : List (Entry Nat) := steps [see [((0, 0), some 100)] (0, 2) 50]
def finish : List (Entry Nat) := steps [see [((0, 0), some 50)] (0, 1) 99]

theorem second_method : Helps subject (steps slow) start finish [(false, 1)] :=
  (helps_iff subject (count := 10) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

/-! Review. The questions of a skill can mix in some that belong to an earlier skill. That alone doesn't make the earlier skill a help. -/

/-- 7 above 8 has to become 15. The other question has a 200 that has to become 201. The last one has both. -/
def mixed : Subject Nat Nat where
  page question := (if question ≠ 1 then [((0, 0), 7), ((0, 1), 8)] else []) ++ if question ≠ 0 then [((3, 0), 200)] else []
  right question page := (question = 1 || page.at (0, 2) = some 15) && (question = 0 || page.at (3, 1) = some 201)

def fifteen : List (Entry Nat) := steps [see [((0, 0), some 7), ((0, 1), some 8)] (0, 2) 15]
def other : List (Entry Nat) := steps [see [((0, 0), some 200)] (0, 1) 201]

theorem review_no_help : ¬ Helps mixed [] other fifteen [(0, 1), (1, 1)] :=
  mt (helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mp (by decide +kernel)

/-- When both are on one page, the skill can't be practised on it without the other one. -/
theorem together_helps : Helps mixed [] other fifteen [(0, 1), (2, 1)] :=
  (helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

/-- A skill that puts earlier ones together has to list what is practised in it. Listing a rule that is mastered already costs nothing. If it
lists nothing, then nothing helps with it. -/
theorem listed_helps : Helps mixed fifteen other (fifteen ++ other) [(2, 1)] ∧ ¬ Helps mixed fifteen other [] [(2, 1)] :=
  ⟨(helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel), fun ⟨_, _, none_, _⟩ => by cases none_⟩

#print axioms quick_helps
#print axioms copy_no_help
#print axioms second_method
#print axioms review_no_help
end Ink.HelpingExamples
