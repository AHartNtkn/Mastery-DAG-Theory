import Divisibility
import Helping

/-! Draft: the digit-sum test for 3 doesn't help with testing whether one number divides another by dividing. The learner is quicker with it,
but only because they skip the division. No rule of testing gets easier to practise. The digit-sum test does help with a skill that teaches the
learner not to divide by 3 any more. This takes some minutes to check, and `build.sh` leaves it out. -/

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

/-- Long division, testing a divisor by dividing, and the digit-sum test for 3. -/
def long : List (Entry Mark) := steps division
def testing : List (Entry Mark) := steps test
def sums : List (Entry Mark) := steps trick

/-- Every mark that long division, or the digit sum, writes for a question. -/
def written (question : Problem) : Page Mark := page question ++ (if question.1.val = 3 then [false, true] else [false]).flatMap fun bySum =>
  (blanks bySum question).filterMap fun place => (finished bySum question place).map (place, ·)

/-- What there is to check for a question when this is known already. The learner gets it right, each new rule costs 12 to learn whichever
way they take, and this is the average work once testing is mastered. -/
def Fine (known : List (Entry Mark)) (work : Rat) (question : Problem) : Prop :=
  Checked subject known testing 12 written question ∧
    (∀ entry ∈ few subject written (fresh known testing) question, ∀ way ∈ waysWith subject (few subject written (known ++ testing) question) entry 12 question,
      charge (few subject written (fresh known testing) question) entry
        (timeline (few subject written (known ++ testing) question) (few subject written (fresh known testing) question) [] (subject.start question) way.1) = 12) ∧
    weighted (ways (few subject written (known ++ testing) question) 12 (subject.start question)) (fun way =>
      ((((timeline (few subject written (known ++ testing) question) [] [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)) = work

instance (known : List (Entry Mark)) (work : Rat) (question : Problem) : Decidable (Fine known work question) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! With long division mastered, and nothing else. -/

theorem without_fresh : fresh long testing = testing := by decide +kernel

theorem without_2_0 : Fine long 8 (ask ⟨2, by decide⟩ 0) := by decide +kernel
theorem without_2_1 : Fine long 8 (ask ⟨2, by decide⟩ 1) := by decide +kernel
theorem without_3_0 : Fine long 8 (ask ⟨3, by decide⟩ 0) := by decide +kernel
theorem without_3_1 : Fine long 8 (ask ⟨3, by decide⟩ 1) := by decide +kernel
theorem without_3_2 : Fine long 8 (ask ⟨3, by decide⟩ 2) := by decide +kernel
theorem without_4_0 : Fine long 8 (ask ⟨4, by decide⟩ 0) := by decide +kernel
theorem without_4_1 : Fine long 8 (ask ⟨4, by decide⟩ 1) := by decide +kernel
theorem without_4_2 : Fine long 8 (ask ⟨4, by decide⟩ 2) := by decide +kernel
theorem without_4_3 : Fine long 8 (ask ⟨4, by decide⟩ 3) := by decide +kernel
theorem without_5_0 : Fine long 8 (ask ⟨5, by decide⟩ 0) := by decide +kernel
theorem without_5_1 : Fine long 8 (ask ⟨5, by decide⟩ 1) := by decide +kernel
theorem without_5_2 : Fine long 8 (ask ⟨5, by decide⟩ 2) := by decide +kernel
theorem without_5_3 : Fine long 8 (ask ⟨5, by decide⟩ 3) := by decide +kernel
theorem without_5_4 : Fine long 8 (ask ⟨5, by decide⟩ 4) := by decide +kernel
theorem without_6_0 : Fine long 8 (ask ⟨6, by decide⟩ 0) := by decide +kernel
theorem without_6_1 : Fine long 8 (ask ⟨6, by decide⟩ 1) := by decide +kernel
theorem without_6_2 : Fine long 8 (ask ⟨6, by decide⟩ 2) := by decide +kernel
theorem without_6_3 : Fine long 8 (ask ⟨6, by decide⟩ 3) := by decide +kernel
theorem without_6_4 : Fine long 8 (ask ⟨6, by decide⟩ 4) := by decide +kernel
theorem without_6_5 : Fine long 8 (ask ⟨6, by decide⟩ 5) := by decide +kernel
theorem without_7_0 : Fine long 8 (ask ⟨7, by decide⟩ 0) := by decide +kernel
theorem without_7_1 : Fine long 8 (ask ⟨7, by decide⟩ 1) := by decide +kernel
theorem without_7_2 : Fine long 8 (ask ⟨7, by decide⟩ 2) := by decide +kernel
theorem without_7_3 : Fine long 8 (ask ⟨7, by decide⟩ 3) := by decide +kernel
theorem without_7_4 : Fine long 8 (ask ⟨7, by decide⟩ 4) := by decide +kernel
theorem without_7_5 : Fine long 8 (ask ⟨7, by decide⟩ 5) := by decide +kernel
theorem without_7_6 : Fine long 8 (ask ⟨7, by decide⟩ 6) := by decide +kernel
theorem without_8_0 : Fine long 8 (ask ⟨8, by decide⟩ 0) := by decide +kernel
theorem without_8_1 : Fine long 8 (ask ⟨8, by decide⟩ 1) := by decide +kernel
theorem without_8_2 : Fine long 8 (ask ⟨8, by decide⟩ 2) := by decide +kernel
theorem without_8_3 : Fine long 8 (ask ⟨8, by decide⟩ 3) := by decide +kernel
theorem without_8_4 : Fine long 8 (ask ⟨8, by decide⟩ 4) := by decide +kernel
theorem without_8_5 : Fine long 8 (ask ⟨8, by decide⟩ 5) := by decide +kernel
theorem without_8_6 : Fine long 8 (ask ⟨8, by decide⟩ 6) := by decide +kernel
theorem without_8_7 : Fine long 8 (ask ⟨8, by decide⟩ 7) := by decide +kernel
theorem without_9_0 : Fine long 8 (ask ⟨9, by decide⟩ 0) := by decide +kernel
theorem without_9_1 : Fine long 8 (ask ⟨9, by decide⟩ 1) := by decide +kernel
theorem without_9_2 : Fine long 8 (ask ⟨9, by decide⟩ 2) := by decide +kernel
theorem without_9_3 : Fine long 8 (ask ⟨9, by decide⟩ 3) := by decide +kernel
theorem without_9_4 : Fine long 8 (ask ⟨9, by decide⟩ 4) := by decide +kernel
theorem without_9_5 : Fine long 8 (ask ⟨9, by decide⟩ 5) := by decide +kernel
theorem without_9_6 : Fine long 8 (ask ⟨9, by decide⟩ 6) := by decide +kernel
theorem without_9_7 : Fine long 8 (ask ⟨9, by decide⟩ 7) := by decide +kernel
theorem without_9_8 : Fine long 8 (ask ⟨9, by decide⟩ 8) := by decide +kernel

theorem without : ∀ pair ∈ questions, Fine long 8 pair.1 := by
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

theorem without_masters : Masters subject long testing 12 questions := .of subject (by decide +kernel) (fun pair member => (without pair member).1) (by decide +kernel)

theorem without_learning : learning subject long testing 12 questions = 528 := by
  rw [learning_is subject (Known.of subject fun pair member => (without pair member).1) without_masters (fun _ => 12) fun pair member => (without pair member).2.1, without_fresh]
  decide +kernel

theorem without_use : use subject long testing 12 questions = weighted questions fun _ => 8 :=
  use_is subject (Known.of subject fun pair member => (without pair member).1) (fun _ => 8) fun pair member => (without pair member).2.2

/-! With the digit-sum test mastered too. For the divisor 3, the learner either adds up the digits, which takes 5, or divides, which takes 9.
Dividing has to rule out the digit sums. -/

theorem withTrick_fresh : fresh (long ++ sums) testing = testing := by decide +kernel

theorem withTrick_2_0 : Fine (long ++ sums) 8 (ask ⟨2, by decide⟩ 0) := by decide +kernel
theorem withTrick_2_1 : Fine (long ++ sums) 8 (ask ⟨2, by decide⟩ 1) := by decide +kernel
theorem withTrick_3_0 : Fine (long ++ sums) 7 (ask ⟨3, by decide⟩ 0) := by decide +kernel
theorem withTrick_3_1 : Fine (long ++ sums) 7 (ask ⟨3, by decide⟩ 1) := by decide +kernel
theorem withTrick_3_2 : Fine (long ++ sums) 7 (ask ⟨3, by decide⟩ 2) := by decide +kernel
theorem withTrick_4_0 : Fine (long ++ sums) 8 (ask ⟨4, by decide⟩ 0) := by decide +kernel
theorem withTrick_4_1 : Fine (long ++ sums) 8 (ask ⟨4, by decide⟩ 1) := by decide +kernel
theorem withTrick_4_2 : Fine (long ++ sums) 8 (ask ⟨4, by decide⟩ 2) := by decide +kernel
theorem withTrick_4_3 : Fine (long ++ sums) 8 (ask ⟨4, by decide⟩ 3) := by decide +kernel
theorem withTrick_5_0 : Fine (long ++ sums) 8 (ask ⟨5, by decide⟩ 0) := by decide +kernel
theorem withTrick_5_1 : Fine (long ++ sums) 8 (ask ⟨5, by decide⟩ 1) := by decide +kernel
theorem withTrick_5_2 : Fine (long ++ sums) 8 (ask ⟨5, by decide⟩ 2) := by decide +kernel
theorem withTrick_5_3 : Fine (long ++ sums) 8 (ask ⟨5, by decide⟩ 3) := by decide +kernel
theorem withTrick_5_4 : Fine (long ++ sums) 8 (ask ⟨5, by decide⟩ 4) := by decide +kernel
theorem withTrick_6_0 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 0) := by decide +kernel
theorem withTrick_6_1 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 1) := by decide +kernel
theorem withTrick_6_2 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 2) := by decide +kernel
theorem withTrick_6_3 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 3) := by decide +kernel
theorem withTrick_6_4 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 4) := by decide +kernel
theorem withTrick_6_5 : Fine (long ++ sums) 8 (ask ⟨6, by decide⟩ 5) := by decide +kernel
theorem withTrick_7_0 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 0) := by decide +kernel
theorem withTrick_7_1 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 1) := by decide +kernel
theorem withTrick_7_2 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 2) := by decide +kernel
theorem withTrick_7_3 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 3) := by decide +kernel
theorem withTrick_7_4 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 4) := by decide +kernel
theorem withTrick_7_5 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 5) := by decide +kernel
theorem withTrick_7_6 : Fine (long ++ sums) 8 (ask ⟨7, by decide⟩ 6) := by decide +kernel
theorem withTrick_8_0 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 0) := by decide +kernel
theorem withTrick_8_1 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 1) := by decide +kernel
theorem withTrick_8_2 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 2) := by decide +kernel
theorem withTrick_8_3 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 3) := by decide +kernel
theorem withTrick_8_4 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 4) := by decide +kernel
theorem withTrick_8_5 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 5) := by decide +kernel
theorem withTrick_8_6 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 6) := by decide +kernel
theorem withTrick_8_7 : Fine (long ++ sums) 8 (ask ⟨8, by decide⟩ 7) := by decide +kernel
theorem withTrick_9_0 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 0) := by decide +kernel
theorem withTrick_9_1 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 1) := by decide +kernel
theorem withTrick_9_2 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 2) := by decide +kernel
theorem withTrick_9_3 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 3) := by decide +kernel
theorem withTrick_9_4 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 4) := by decide +kernel
theorem withTrick_9_5 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 5) := by decide +kernel
theorem withTrick_9_6 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 6) := by decide +kernel
theorem withTrick_9_7 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 7) := by decide +kernel
theorem withTrick_9_8 : Fine (long ++ sums) 8 (ask ⟨9, by decide⟩ 8) := by decide +kernel

theorem withTrick : ∀ pair ∈ questions, Fine (long ++ sums) (if pair.1.1.val = 3 then 7 else 8) pair.1 := by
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

theorem withTrick_masters : Masters subject (long ++ sums) testing 12 questions := .of subject (by decide +kernel) (fun pair member => (withTrick pair member).1) (by decide +kernel)

theorem withTrick_learning : learning subject (long ++ sums) testing 12 questions = 528 := by
  rw [learning_is subject (Known.of subject fun pair member => (withTrick pair member).1) withTrick_masters (fun _ => 12) fun pair member => (withTrick pair member).2.1, withTrick_fresh]
  decide +kernel

theorem withTrick_use : use subject (long ++ sums) testing 12 questions = weighted questions fun question => if question.1.val = 3 then 7 else 8 :=
  use_is subject (Known.of subject fun pair member => (withTrick pair member).1) (fun question => if question.1.val = 3 then 7 else 8) fun pair member => (withTrick pair member).2.2

/-- With the digit-sum test, the learner answers these questions with less work. -/
theorem quicker : use subject (long ++ sums) testing 12 questions < use subject long testing 12 questions := by rw [withTrick_use, without_use]; decide +kernel

/-- But it doesn't make testing cheaper to learn, because its new rules are only for reading off what long division leaves. -/
theorem same_learning : learning subject (long ++ sums) testing 12 questions = learning subject long testing 12 questions := by
  rw [withTrick_learning, without_learning]

/-- In this question, whatever is practised with the digit-sum test mastered can be practised without it for no more effort. -/
def NoEasier (question : Problem) : Prop :=
  ∀ entry ∈ few subject written testing question, ∀ way ∈ waysWith subject (few subject written (long ++ sums ++ testing) question) entry 12 question,
    ∃ other ∈ waysWith subject (few subject written (long ++ testing) question) entry 12 question,
      effortWithin subject written (long ++ testing) (fresh long testing) question other.1 ≤ effortWithin subject written (long ++ sums ++ testing) (fresh (long ++ sums) testing) question way.1

instance (question : Problem) : Decidable (NoEasier question) := inferInstanceAs (Decidable (∀ entry ∈ _, _))

theorem no_easier : ∀ pair ∈ questions, NoEasier pair.1 := fun pair member => by
  have others : ∀ pair ∈ questions, pair.1.1.val = 3 ∨ few subject written (long ++ sums ++ testing) pair.1 = few subject written (long ++ testing) pair.1 := by decide +kernel
  rcases others pair member with three | same
  · exact (by decide +kernel : ∀ pair ∈ questions.filter (·.1.1.val = 3), NoEasier pair.1) pair (List.mem_filter.mpr ⟨member, by simpa using three⟩)
  · intro entry _ way there
    refine ⟨way, same ▸ there, Nat.le_of_eq ?_⟩
    unfold effortWithin
    rw [same, without_fresh, withTrick_fresh]

/-- So it doesn't help with testing a divisor. -/
theorem trick_no_help : ¬ Helps subject long sums testing questions :=
  not_helps_of subject fun pair member _ taught => not_eases_few subject (withTrick pair member).1 (without pair member).1 (no_easier pair member) taught

/-! Later, a skill can teach the learner not to divide by 3 any more, because they know something better. -/

def threes : Weights Problem := (List.range 3).map fun left => (ask ⟨3, by decide⟩ left, 1)
def dontDivide : List (Entry Mark) := [.limit ⟨begin_ 3, []⟩]
def everything : List (Entry Mark) := long ++ testing ++ sums

/-- This costs 2 to learn, and then every question about 3 takes 4, because there is nothing left to rule out. -/
def Dropped (question : Problem) : Prop :=
  Checked subject everything dontDivide 12 written question ∧
    (∀ entry ∈ few subject written (fresh everything dontDivide) question, ∀ way ∈ waysWith subject (few subject written (everything ++ dontDivide) question) entry 12 question,
      charge (few subject written (fresh everything dontDivide) question) entry
        (timeline (few subject written (everything ++ dontDivide) question) (few subject written (fresh everything dontDivide) question) [] (subject.start question) way.1) = 2) ∧
    weighted (ways (few subject written (everything ++ dontDivide) question) 12 (subject.start question)) (fun way =>
      ((((timeline (few subject written (everything ++ dontDivide) question) [] [] (subject.start question) way).map (·.busy)).sum : Nat) : Rat)) = 4

instance (question : Problem) : Decidable (Dropped question) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem dropped : ∀ pair ∈ threes, Dropped pair.1 := by decide +kernel
theorem dropped_masters : Masters subject everything dontDivide 12 threes := .of subject (by decide +kernel) (fun pair member => (dropped pair member).1) (by decide +kernel)

theorem dropped_costs : learning subject everything dontDivide 12 threes = 2 ∧ use subject everything dontDivide 12 threes = 4 := by
  refine ⟨?_, ?_⟩
  · rw [learning_is subject (Known.of subject fun pair member => (dropped pair member).1) dropped_masters (fun _ => 2) fun pair member => (dropped pair member).2.1]
    decide +kernel
  · rw [use_is subject (Known.of subject fun pair member => (dropped pair member).1) (fun _ => 4) fun pair member => (dropped pair member).2.2]
    decide +kernel

/-- Without the digit-sum test, a learner who doesn't divide by 3 can't start. So the test helps with this skill. -/
theorem trick_first : Helps subject (long ++ testing) sums dontDivide threes := by
  have none_ : choices (long ++ testing ++ dontDivide) (subject.start (ask ⟨3, by decide⟩ 0)) = [] := by decide +kernel
  obtain ⟨entry, member, pair, there, eases⟩ : ∃ entry ∈ dontDivide, ∃ pair ∈ threes, pair.1 = ask ⟨3, by decide⟩ 0 := ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl⟩
  obtain ⟨way, here⟩ := List.exists_mem_of_ne_nil _ ((dropped pair there).1.uses entry (by rw [eases]; revert entry; decide +kernel))
  rw [← waysWith_few (Known.of subject fun pair member => (dropped pair member).1) there] at here
  refine ⟨⟨12, dropped_masters⟩, entry, member, pair, there, _, practises_of_ways subject (dropped_masters.ends pair there) here, fun other does => ?_⟩
  rw [eases] at does
  cases other with
  | nil => exact absurd does.right (by decide +kernel)
  | cons move _ => have := does.can.1; rw [none_] at this; cases this

/-- A false rule: a number that ends in 1 can be divided. -/
def lie : List (Entry Mark) := steps [see [((0, 0), some (.digit 1)), ((1, 0), none)] (1, 2) (.verdict true)]

/-- The false rule doesn't help. The questions have 2 into 11, and the learner may answer that it goes. -/
theorem lie_spoils : ¬ Helps subject long lie testing questions := by
  have wrong := not_masters subject (known := long ++ lie) (skill := testing) (weights := questions) ((⟨2, by decide⟩, 11), 1) (by decide +kernel)
    (1 :: List.replicate 10 0) (by decide +kernel) (by decide +kernel)
  exact fun ⟨⟨count, masters⟩, _⟩ => wrong count masters

#print axioms trick_no_help
#print axioms trick_first
#print axioms same_learning
#print axioms dropped_costs
end Ink.DivisibilityEffort
