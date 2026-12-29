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

theorem right_at (bySum : Bool) {problem : Problem} {last : Page Mark} (ends : last.at = finished bySum problem) : subject.right problem last := by
  simp only [subject, ends, at_verdict, decide_true]

/-- With both ways mastered, every question is still always answered correctly. -/
theorem safe : Safe subject division trick test := fun problem _ => by
  have any : ∀ step ∈ (division ++ trick) ++ test, Any step := fun step member => by
    simp only [List.mem_append] at member; unfold Any; grind
  have every : ∀ step, Any step → step ∈ (division ++ trick) ++ test := fun step belongs => by
    simp only [List.mem_append]; unfold Any at belongs; grind
  by_cases three : problem.1.val = 3
  · obtain ⟨count, over⟩ := both_over any every three
    refine ⟨count, ends_of_over over fun last reaches done => ?_⟩
    have starts := two_starts any every three
    cases reaches with
    | refl =>
      have none_ : options ((division ++ trick) ++ test) ⟨page problem, []⟩ = [] := done
      rw [none_] at starts
      cases starts.length_eq
    | step can rest =>
      have := starts.mem_iff.mp can
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact right_at false ((after_fills any every three false).ends rest done)
      · exact right_at true ((after_fills any every three true).ends rest done)
  · have fills := division_fills any ⟨fun step member => every step (.inl member), fun step member => every step (.inr (.inl member))⟩ fun _ => three
    exact ⟨_, ends_of_over fills.over_within fun last reaches done => right_at false (fills.ends reaches done)⟩

/-- The digit-sum test helps with testing a divisor, for a learner who has mastered long division. -/
theorem trick_helps : Helps subject division trick test := by
  refine ⟨safe, .inl ⟨question, 8, ⟨run (few (division ++ test)) 7 (subject.start question), ?_, ?_⟩, ⟨12, without.1⟩, ?_, ?_⟩⟩
  · have closed : Closed (division ++ test) (page question) written := by decide +kernel
    exact reaches_within closed inside (run_reaches _ _ _)
  · have : ∃ step ∈ few test, step.acts (run (few (division ++ test)) 7 (subject.start question)) ≠ [] := by decide +kernel
    obtain ⟨step, member, offers⟩ := this
    exact ⟨step, (List.mem_filter.mp member).1, offers⟩
  · exact (answers_iff subject _ withTrick.1).mpr (by rw [withTrick.2]; exact Rat.le_refl)
  · rw [answers_iff subject _ without.1, without.2]; decide

theorem reorder {one two three : List (Step Mark)} {work last : Work Mark} (reaches : Reaches ((one ++ two) ++ three) work last) :
    Reaches ((two ++ one) ++ three) work last :=
  reaches.congr fun step => by simp only [List.mem_append, or_comm]

/-- A false rule: a number that ends in 1 can be divided. -/
def lie : List (Step Mark) := [see [((0, 0), some (.digit 1)), ((1, 0), none)] (1, 2) (.verdict true)]

/-- 2 into 1. -/
def odd : Problem := (⟨2, by decide⟩, 1)

/-- The end of the work when the learner uses the false rule. -/
def misled : Work Mark := run ((lie ++ division) ++ test) 8 (subject.start odd)

theorem misled_over : options ((division ++ lie) ++ test) misled = [] := by decide +kernel
theorem misled_wrong : ¬ subject.right odd misled.page := by decide +kernel

/-- The false rule doesn't help, although it gives a quick right answer for 3 into 51. It spoils 2 into 1. -/
theorem lie_spoils : ¬ Helps subject division lie test := fun helps =>
  have ⟨_, ends⟩ := helps.1 odd ⟨8, by decide +kernel⟩
  misled_wrong (right_of_ends ends (reorder (run_reaches _ _ _)) misled_over)

#print axioms trick_helps
#print axioms lie_spoils

end Ink.DivisibilityEffort
