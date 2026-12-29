import Divisibility
import Effort

/-! Draft: the digit-sum test for 3 helps with testing whether one number divides another. Testing costs the same to learn, and is
quicker to use. This takes some minutes to check, and `build.sh` leaves it out. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ink.DivisibilityEffort

open Divisibility

/-- Does this divisor go into this number? -/
def subject : Subject Mark Problem where
  page := page
  right problem last := last.at (0, 2) = some (.verdict (problem.2 % problem.1.val = 0))

def ask (divisor : {divisor : Nat // divisor ∈ divisors}) (left : Nat) : Problem := (divisor, 10 + (left + 9 * divisor.val - 10) % divisor.val)

/-- For each divisor and each remainder, a number from 10 to 18 that leaves it. All are equally common. -/
def questions : Weights Problem := divisors.attach.flatMap fun divisor => (List.range divisor.val).map fun left => (ask divisor left, 1)

/-- Every mark that long division, or the digit sum, writes for a question. -/
def written (question : Problem) : Page Mark := page question ++ (if question.1.val = 3 then [false, true] else [false]).flatMap fun bySum =>
  (blanks bySum question).filterMap fun place => (finished bySum question place).map (place, ·)

theorem without_fresh : fresh division test = test := by decide +kernel

/-- With long division mastered, the learner gets the question right, each new rule costs 12 to learn and the work once mastered is 8,
whichever way they take. -/
def withoutFine (question : Problem) : Prop :=
  Checked subject division test 12 written question ∧
    (∀ step ∈ few subject written (fresh division test) question, ∀ way ∈ waysWith subject (few subject written (division ++ test) question) [] step 12 question,
      charge (few subject written (division ++ test) question) (few subject written (fresh division test) question) step (subject.start question) way.1 = 12) ∧
    ∀ way ∈ ways (few subject written (division ++ test) question) [] 12 (subject.start question),
      using_ (few subject written (division ++ test) question) (subject.start question) way.1 = 8

instance (question : Problem) : Decidable (withoutFine question) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem without_2_0 : withoutFine (ask ⟨2, by decide⟩ 0) := by decide +kernel
theorem without_2_1 : withoutFine (ask ⟨2, by decide⟩ 1) := by decide +kernel
theorem without_3_0 : withoutFine (ask ⟨3, by decide⟩ 0) := by decide +kernel
theorem without_3_1 : withoutFine (ask ⟨3, by decide⟩ 1) := by decide +kernel
theorem without_3_2 : withoutFine (ask ⟨3, by decide⟩ 2) := by decide +kernel
theorem without_4_0 : withoutFine (ask ⟨4, by decide⟩ 0) := by decide +kernel
theorem without_4_1 : withoutFine (ask ⟨4, by decide⟩ 1) := by decide +kernel
theorem without_4_2 : withoutFine (ask ⟨4, by decide⟩ 2) := by decide +kernel
theorem without_4_3 : withoutFine (ask ⟨4, by decide⟩ 3) := by decide +kernel
theorem without_5_0 : withoutFine (ask ⟨5, by decide⟩ 0) := by decide +kernel
theorem without_5_1 : withoutFine (ask ⟨5, by decide⟩ 1) := by decide +kernel
theorem without_5_2 : withoutFine (ask ⟨5, by decide⟩ 2) := by decide +kernel
theorem without_5_3 : withoutFine (ask ⟨5, by decide⟩ 3) := by decide +kernel
theorem without_5_4 : withoutFine (ask ⟨5, by decide⟩ 4) := by decide +kernel
theorem without_6_0 : withoutFine (ask ⟨6, by decide⟩ 0) := by decide +kernel
theorem without_6_1 : withoutFine (ask ⟨6, by decide⟩ 1) := by decide +kernel
theorem without_6_2 : withoutFine (ask ⟨6, by decide⟩ 2) := by decide +kernel
theorem without_6_3 : withoutFine (ask ⟨6, by decide⟩ 3) := by decide +kernel
theorem without_6_4 : withoutFine (ask ⟨6, by decide⟩ 4) := by decide +kernel
theorem without_6_5 : withoutFine (ask ⟨6, by decide⟩ 5) := by decide +kernel
theorem without_7_0 : withoutFine (ask ⟨7, by decide⟩ 0) := by decide +kernel
theorem without_7_1 : withoutFine (ask ⟨7, by decide⟩ 1) := by decide +kernel
theorem without_7_2 : withoutFine (ask ⟨7, by decide⟩ 2) := by decide +kernel
theorem without_7_3 : withoutFine (ask ⟨7, by decide⟩ 3) := by decide +kernel
theorem without_7_4 : withoutFine (ask ⟨7, by decide⟩ 4) := by decide +kernel
theorem without_7_5 : withoutFine (ask ⟨7, by decide⟩ 5) := by decide +kernel
theorem without_7_6 : withoutFine (ask ⟨7, by decide⟩ 6) := by decide +kernel
theorem without_8_0 : withoutFine (ask ⟨8, by decide⟩ 0) := by decide +kernel
theorem without_8_1 : withoutFine (ask ⟨8, by decide⟩ 1) := by decide +kernel
theorem without_8_2 : withoutFine (ask ⟨8, by decide⟩ 2) := by decide +kernel
theorem without_8_3 : withoutFine (ask ⟨8, by decide⟩ 3) := by decide +kernel
theorem without_8_4 : withoutFine (ask ⟨8, by decide⟩ 4) := by decide +kernel
theorem without_8_5 : withoutFine (ask ⟨8, by decide⟩ 5) := by decide +kernel
theorem without_8_6 : withoutFine (ask ⟨8, by decide⟩ 6) := by decide +kernel
theorem without_8_7 : withoutFine (ask ⟨8, by decide⟩ 7) := by decide +kernel
theorem without_9_0 : withoutFine (ask ⟨9, by decide⟩ 0) := by decide +kernel
theorem without_9_1 : withoutFine (ask ⟨9, by decide⟩ 1) := by decide +kernel
theorem without_9_2 : withoutFine (ask ⟨9, by decide⟩ 2) := by decide +kernel
theorem without_9_3 : withoutFine (ask ⟨9, by decide⟩ 3) := by decide +kernel
theorem without_9_4 : withoutFine (ask ⟨9, by decide⟩ 4) := by decide +kernel
theorem without_9_5 : withoutFine (ask ⟨9, by decide⟩ 5) := by decide +kernel
theorem without_9_6 : withoutFine (ask ⟨9, by decide⟩ 6) := by decide +kernel
theorem without_9_7 : withoutFine (ask ⟨9, by decide⟩ 7) := by decide +kernel
theorem without_9_8 : withoutFine (ask ⟨9, by decide⟩ 8) := by decide +kernel

theorem without : ∀ pair ∈ questions, withoutFine pair.1 := by
  intro pair member
  obtain ⟨⟨divisor, belongs⟩, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨left, small, rfl⟩ := List.mem_map.mp member
  have small := List.mem_range.mp small
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · match left, small with
    | 0, _ => exact without_2_0
    | 1, _ => exact without_2_1
    | left + 2, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_3_0
    | 1, _ => exact without_3_1
    | 2, _ => exact without_3_2
    | left + 3, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_4_0
    | 1, _ => exact without_4_1
    | 2, _ => exact without_4_2
    | 3, _ => exact without_4_3
    | left + 4, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_5_0
    | 1, _ => exact without_5_1
    | 2, _ => exact without_5_2
    | 3, _ => exact without_5_3
    | 4, _ => exact without_5_4
    | left + 5, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_6_0
    | 1, _ => exact without_6_1
    | 2, _ => exact without_6_2
    | 3, _ => exact without_6_3
    | 4, _ => exact without_6_4
    | 5, _ => exact without_6_5
    | left + 6, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_7_0
    | 1, _ => exact without_7_1
    | 2, _ => exact without_7_2
    | 3, _ => exact without_7_3
    | 4, _ => exact without_7_4
    | 5, _ => exact without_7_5
    | 6, _ => exact without_7_6
    | left + 7, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_8_0
    | 1, _ => exact without_8_1
    | 2, _ => exact without_8_2
    | 3, _ => exact without_8_3
    | 4, _ => exact without_8_4
    | 5, _ => exact without_8_5
    | 6, _ => exact without_8_6
    | 7, _ => exact without_8_7
    | left + 8, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact without_9_0
    | 1, _ => exact without_9_1
    | 2, _ => exact without_9_2
    | 3, _ => exact without_9_3
    | 4, _ => exact without_9_4
    | 5, _ => exact without_9_5
    | 6, _ => exact without_9_6
    | 7, _ => exact without_9_7
    | 8, _ => exact without_9_8
    | left + 9, small => exact absurd small (by simp)

theorem without_masters : Masters subject division test 12 questions := .of subject (by decide +kernel) (fun pair member => (without pair member).1) (by decide +kernel)

theorem without_learning (habit : Habit Mark) (practises : Practises subject division test habit 12 questions) :
    learning subject division test habit 12 questions = 528 := by
  rw [learning_is subject (Known.of subject fun pair member => (without pair member).1) without_masters practises (fun _ => 12) fun pair member => (without pair member).2.1, without_fresh]
  decide +kernel

theorem without_use (habit : Habit Mark) : use subject division test habit 12 questions = weighted questions fun _ => 8 :=
  use_is subject (Known.of subject fun pair member => (without pair member).1) (fun _ => 8) fun pair member => (without pair member).2.2

theorem withTrick_fresh : fresh (division ++ trick) test = test := by decide +kernel

/-- With the digit-sum test mastered too, the learner gets the question right, each new rule costs 12 to learn, whichever way they
take. By the habit of using the digit-sum test when it fits, the work once mastered is 5 for 3 and 8 otherwise. -/
def withTrickFine (question : Problem) : Prop :=
  Checked subject (division ++ trick) test 12 written question ∧
    (∀ step ∈ few subject written (fresh (division ++ trick) test) question,
      ∀ way ∈ waysWith subject (few subject written ((division ++ trick) ++ test) question) [] step 12 question,
        charge (few subject written ((division ++ trick) ++ test) question) (few subject written (fresh (division ++ trick) test) question) step (subject.start question) way.1 = 12) ∧
    ∀ way ∈ ways (few subject written ((division ++ trick) ++ test) question) trick 12 (subject.start question),
      using_ (few subject written ((division ++ trick) ++ test) question) (subject.start question) way.1 = if question.1.val = 3 then 5 else 8

instance (question : Problem) : Decidable (withTrickFine question) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem withTrick_2_0 : withTrickFine (ask ⟨2, by decide⟩ 0) := by decide +kernel
theorem withTrick_2_1 : withTrickFine (ask ⟨2, by decide⟩ 1) := by decide +kernel
theorem withTrick_3_0 : withTrickFine (ask ⟨3, by decide⟩ 0) := by decide +kernel
theorem withTrick_3_1 : withTrickFine (ask ⟨3, by decide⟩ 1) := by decide +kernel
theorem withTrick_3_2 : withTrickFine (ask ⟨3, by decide⟩ 2) := by decide +kernel
theorem withTrick_4_0 : withTrickFine (ask ⟨4, by decide⟩ 0) := by decide +kernel
theorem withTrick_4_1 : withTrickFine (ask ⟨4, by decide⟩ 1) := by decide +kernel
theorem withTrick_4_2 : withTrickFine (ask ⟨4, by decide⟩ 2) := by decide +kernel
theorem withTrick_4_3 : withTrickFine (ask ⟨4, by decide⟩ 3) := by decide +kernel
theorem withTrick_5_0 : withTrickFine (ask ⟨5, by decide⟩ 0) := by decide +kernel
theorem withTrick_5_1 : withTrickFine (ask ⟨5, by decide⟩ 1) := by decide +kernel
theorem withTrick_5_2 : withTrickFine (ask ⟨5, by decide⟩ 2) := by decide +kernel
theorem withTrick_5_3 : withTrickFine (ask ⟨5, by decide⟩ 3) := by decide +kernel
theorem withTrick_5_4 : withTrickFine (ask ⟨5, by decide⟩ 4) := by decide +kernel
theorem withTrick_6_0 : withTrickFine (ask ⟨6, by decide⟩ 0) := by decide +kernel
theorem withTrick_6_1 : withTrickFine (ask ⟨6, by decide⟩ 1) := by decide +kernel
theorem withTrick_6_2 : withTrickFine (ask ⟨6, by decide⟩ 2) := by decide +kernel
theorem withTrick_6_3 : withTrickFine (ask ⟨6, by decide⟩ 3) := by decide +kernel
theorem withTrick_6_4 : withTrickFine (ask ⟨6, by decide⟩ 4) := by decide +kernel
theorem withTrick_6_5 : withTrickFine (ask ⟨6, by decide⟩ 5) := by decide +kernel
theorem withTrick_7_0 : withTrickFine (ask ⟨7, by decide⟩ 0) := by decide +kernel
theorem withTrick_7_1 : withTrickFine (ask ⟨7, by decide⟩ 1) := by decide +kernel
theorem withTrick_7_2 : withTrickFine (ask ⟨7, by decide⟩ 2) := by decide +kernel
theorem withTrick_7_3 : withTrickFine (ask ⟨7, by decide⟩ 3) := by decide +kernel
theorem withTrick_7_4 : withTrickFine (ask ⟨7, by decide⟩ 4) := by decide +kernel
theorem withTrick_7_5 : withTrickFine (ask ⟨7, by decide⟩ 5) := by decide +kernel
theorem withTrick_7_6 : withTrickFine (ask ⟨7, by decide⟩ 6) := by decide +kernel
theorem withTrick_8_0 : withTrickFine (ask ⟨8, by decide⟩ 0) := by decide +kernel
theorem withTrick_8_1 : withTrickFine (ask ⟨8, by decide⟩ 1) := by decide +kernel
theorem withTrick_8_2 : withTrickFine (ask ⟨8, by decide⟩ 2) := by decide +kernel
theorem withTrick_8_3 : withTrickFine (ask ⟨8, by decide⟩ 3) := by decide +kernel
theorem withTrick_8_4 : withTrickFine (ask ⟨8, by decide⟩ 4) := by decide +kernel
theorem withTrick_8_5 : withTrickFine (ask ⟨8, by decide⟩ 5) := by decide +kernel
theorem withTrick_8_6 : withTrickFine (ask ⟨8, by decide⟩ 6) := by decide +kernel
theorem withTrick_8_7 : withTrickFine (ask ⟨8, by decide⟩ 7) := by decide +kernel
theorem withTrick_9_0 : withTrickFine (ask ⟨9, by decide⟩ 0) := by decide +kernel
theorem withTrick_9_1 : withTrickFine (ask ⟨9, by decide⟩ 1) := by decide +kernel
theorem withTrick_9_2 : withTrickFine (ask ⟨9, by decide⟩ 2) := by decide +kernel
theorem withTrick_9_3 : withTrickFine (ask ⟨9, by decide⟩ 3) := by decide +kernel
theorem withTrick_9_4 : withTrickFine (ask ⟨9, by decide⟩ 4) := by decide +kernel
theorem withTrick_9_5 : withTrickFine (ask ⟨9, by decide⟩ 5) := by decide +kernel
theorem withTrick_9_6 : withTrickFine (ask ⟨9, by decide⟩ 6) := by decide +kernel
theorem withTrick_9_7 : withTrickFine (ask ⟨9, by decide⟩ 7) := by decide +kernel
theorem withTrick_9_8 : withTrickFine (ask ⟨9, by decide⟩ 8) := by decide +kernel

theorem withTrick : ∀ pair ∈ questions, withTrickFine pair.1 := by
  intro pair member
  obtain ⟨⟨divisor, belongs⟩, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨left, small, rfl⟩ := List.mem_map.mp member
  have small := List.mem_range.mp small
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · match left, small with
    | 0, _ => exact withTrick_2_0
    | 1, _ => exact withTrick_2_1
    | left + 2, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_3_0
    | 1, _ => exact withTrick_3_1
    | 2, _ => exact withTrick_3_2
    | left + 3, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_4_0
    | 1, _ => exact withTrick_4_1
    | 2, _ => exact withTrick_4_2
    | 3, _ => exact withTrick_4_3
    | left + 4, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_5_0
    | 1, _ => exact withTrick_5_1
    | 2, _ => exact withTrick_5_2
    | 3, _ => exact withTrick_5_3
    | 4, _ => exact withTrick_5_4
    | left + 5, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_6_0
    | 1, _ => exact withTrick_6_1
    | 2, _ => exact withTrick_6_2
    | 3, _ => exact withTrick_6_3
    | 4, _ => exact withTrick_6_4
    | 5, _ => exact withTrick_6_5
    | left + 6, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_7_0
    | 1, _ => exact withTrick_7_1
    | 2, _ => exact withTrick_7_2
    | 3, _ => exact withTrick_7_3
    | 4, _ => exact withTrick_7_4
    | 5, _ => exact withTrick_7_5
    | 6, _ => exact withTrick_7_6
    | left + 7, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_8_0
    | 1, _ => exact withTrick_8_1
    | 2, _ => exact withTrick_8_2
    | 3, _ => exact withTrick_8_3
    | 4, _ => exact withTrick_8_4
    | 5, _ => exact withTrick_8_5
    | 6, _ => exact withTrick_8_6
    | 7, _ => exact withTrick_8_7
    | left + 8, small => exact absurd small (by simp)
  · match left, small with
    | 0, _ => exact withTrick_9_0
    | 1, _ => exact withTrick_9_1
    | 2, _ => exact withTrick_9_2
    | 3, _ => exact withTrick_9_3
    | 4, _ => exact withTrick_9_4
    | 5, _ => exact withTrick_9_5
    | 6, _ => exact withTrick_9_6
    | 7, _ => exact withTrick_9_7
    | 8, _ => exact withTrick_9_8
    | left + 9, small => exact absurd small (by simp)

theorem withTrick_masters : Masters subject (division ++ trick) test 12 questions := .of subject (by decide +kernel) (fun pair member => (withTrick pair member).1) (by decide +kernel)

theorem withTrick_learning (habit : Habit Mark) (practises : Practises subject (division ++ trick) test habit 12 questions) :
    learning subject (division ++ trick) test habit 12 questions = 528 := by
  rw [learning_is subject (Known.of subject fun pair member => (withTrick pair member).1) withTrick_masters practises (fun _ => 12) fun pair member => (withTrick pair member).2.1, withTrick_fresh]
  decide +kernel

theorem withTrick_use : use subject (division ++ trick) test trick 12 questions = weighted questions fun question => ((if question.1.val = 3 then 5 else 8 : Nat) : Rat) := by
  rw [use_within (Known.of subject fun pair member => (withTrick pair member).1)]
  refine weighted_congr fun pair member => ?_
  refine Eq.trans (weighted_congr fun way here => congrArg Nat.cast ((withTrick pair member).2.2 way here)) ?_
  exact weighted_const (fun way here => (mem_ways here).2) ways_some _

/-- Someone who uses the digit-sum test when it fits has less work than anyone who only knows long division, whatever their habits. -/
theorem quicker (other : Habit Mark) : use subject (division ++ trick) test trick 12 questions < use subject division test other 12 questions := by
  rw [withTrick_use, without_use]; decide +kernel

/-- The digit-sum test helps with testing a divisor, once long division is mastered. It makes the test quicker to use. -/
theorem trick_helps : Helps subject division trick test questions := .inr (.inr ⟨12, withTrick_masters, without_masters, trick, quicker⟩)

/-- It doesn't make the test cheaper to learn, because its new rules are only for reading off what long division leaves. This holds
whatever the habits are. -/
theorem same_learning (one other : Habit Mark) (practises : Practises subject (division ++ trick) test one 12 questions)
    (practises' : Practises subject division test other 12 questions) :
    learning subject (division ++ trick) test one 12 questions = learning subject division test other 12 questions := by
  rw [withTrick_learning one practises, without_learning other practises']

/-- A false rule: a number that ends in 1 can be divided. -/
def lie : List (Step Mark) := [see [((0, 0), some (.digit 1)), ((1, 0), none)] (1, 2) (.verdict true)]

/-- The false rule doesn't help. The questions have 2 into 11, and the learner may answer that it goes. -/
theorem lie_spoils : ¬ Helps subject division lie test questions := by
  have wrong := not_masters subject (known := division ++ lie) (skill := test) (weights := questions) ((⟨2, by decide⟩, 11), 1) (by decide +kernel)
    (1 :: List.replicate 10 0) (by decide +kernel) (by decide +kernel)
  rintro (⟨⟨count, masters⟩, _⟩ | ⟨count, masters, _⟩ | ⟨count, masters, _⟩) <;> exact wrong count masters

#print axioms trick_helps
#print axioms same_learning
end Ink.DivisibilityEffort
