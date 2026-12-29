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
/-- The same with a shorter cue, so it is another rule. -/
def copy : List (Step Nat) := [see [((0, 0), some 100)] (1, 0) 99]
def next : List (Entry Nat) := steps [see [((0, 0), some 99)] (0, 1) 98]

/-- A quick method helps with what comes next, if the learner only has a slow one. -/
theorem quick_helps : Helps subject (steps slow) (steps quick) next [(true, 1)] :=
  (helps_iff subject (count := 7) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

/-- Another rule that does the same doesn't help. -/
theorem copy_no_help : ¬ Helps subject (steps slow ++ steps quick) (steps copy) next [(true, 1)] :=
  mt (helps_iff subject (count := 7) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mp (by decide +kernel)

/-! Going wrong. The learner has the quick method and also a habit that ends at 21, where they don't know how to go on. -/

def habit : List (Step Nat) := [see [((0, 0), some 100), ((1, 0), none)] (1, 0) 21]
def goOn : List (Step Nat) := [see [((0, 0), some 21), ((1, 0), none)] (1, 0) 99]

/-- If they are lucky, they get through without knowing how to go on, with no more effort. But they can't be sure, so knowing it helps. -/
theorem stuck_helps : Helps subject (steps quick ++ steps habit) (steps goOn) next [(true, 1)] :=
  (helps_iff subject (count := 4) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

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

/-- The two rules have nothing to do with each other, so each helps with the other on that page. The test shows that the later skill can't do without
the earlier one there, and not that the other order would be worse. -/
theorem either_order : Helps mixed [] other fifteen [(2, 1)] ∧ Helps mixed [] fifteen other [(2, 1)] :=
  ⟨(helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel),
    (helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)⟩

/-- If the later skill also lists the rule for the other question, it teaches that too. Then the earlier skill makes that part easier. -/
theorem listed_review_helps : Helps mixed [] other (fifteen ++ other) [(0, 1), (1, 1)] :=
  (helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)

/-- A slow way from 200 to 201, by way of 11 and 12. -/
def detour : List (Entry Nat) := steps [see [((0, 0), some 200), ((0, 1), none)] (1, 0) 11, see [((0, 0), some 11)] (1, 0) 12, see [((0, 0), some 12), ((-2, 1), none)] (-2, 1) 201]

/-- The effort is that of the whole question. The learner always gets the last question right the slow way. A quicker way to 201 makes it easier,
although 7 + 8 has nothing to do with it. -/
theorem unrelated_helps : Masters mixed detour fifteen 6 [(2, 1)] ∧ Helps mixed detour other fifteen [(2, 1)] :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩,
    (helps_iff mixed (count := 6) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel)⟩

/-- A skill that puts earlier ones together has to list what is practised in it. Listing a rule that is mastered already costs nothing. If it
lists nothing, then nothing helps with it. -/
theorem listed_helps : Helps mixed fifteen other (fifteen ++ other) [(2, 1)] ∧ ¬ Helps mixed fifteen other [] [(2, 1)] :=
  ⟨(helps_iff mixed (count := 3) ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)).mpr (by decide +kernel), fun ⟨_, _, none_, _⟩ => by cases none_⟩

#print axioms quick_helps
#print axioms copy_no_help
#print axioms stuck_helps
#print axioms second_method
#print axioms unrelated_helps
#print axioms review_no_help
#print axioms either_order
end Ink.HelpingExamples
