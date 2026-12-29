import Divisibility
import Quick

/-! Draft: the digit-sum test for 3 doesn't help with testing whether one number divides another by dividing. The learner is quicker with it,
but only because they skip the division. No rule of testing gets easier to practise. The digit-sum test does help with a skill that teaches the
learner not to divide by 3 any more. -/

set_option autoImplicit false

namespace Ink.DivisibilityEffort

open Divisibility

/-- Does this divisor go into this number? -/
def subject : Subject Mark Problem where
  page := page
  right problem last := last.at (0, 2) = some (.verdict (problem.2 % problem.1.val = 0))

instance : subject.Reads := ⟨fun _ _ _ alike => by simp only [subject, alike.seen]⟩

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

theorem marks : Known subject (long ++ testing) questions written := by decide +kernel

/-- The digit-sum test only comes up for the divisor 3. -/
theorem sums_idle : Known subject sums questions written ∧ ∀ pair ∈ questions, pair.1.1.val = 3 ∨ few subject written sums pair.1 = [] := by decide +kernel

theorem marks' : Known subject (long ++ sums ++ testing) questions written := fun pair member => by
  refine ⟨fun step there => ?_, (marks pair member).2⟩
  simp only [rules, List.filterMap_append, List.mem_append] at there
  rcases there with (there | there) | there
  · exact (marks pair member).1 step (by simp only [rules, List.filterMap_append, List.mem_append]; exact .inl there)
  · exact (sums_idle.1 pair member).1 step there
  · exact (marks pair member).1 step (by simp only [rules, List.filterMap_append, List.mem_append]; exact .inr there)

/-- Only these rules give an answer after dividing. -/
def reads : Entry Mark → Bool
  | .step rule => match rule.sees with
    | (_, some (.mark (.rem _ _))) :: (_, none) :: _ => true
    | _ => false
  | .limit _ => false

theorem testing_new {known : List (Entry Mark)} (none_ : ∀ entry ∈ known, reads entry = false) : fresh known testing = testing :=
  fresh_all_new (by decide +kernel) fun entry member old => by
    have := (by decide +kernel : ∀ entry ∈ testing, reads entry = true) entry member
    rw [none_ entry old] at this; cases this
theorem without_fresh : fresh long testing = testing := testing_new (by decide +kernel)
theorem withTrick_fresh : fresh (long ++ sums) testing = testing := testing_new (by decide +kernel)

/-- With long division mastered, and nothing else. -/
theorem without : Masters subject long testing 12 questions ∧ learning subject long testing 12 questions = 396 ∧ load subject long testing 12 questions = 3 ∧
    use subject long testing 12 questions = 8 := numbers_few marks without_fresh (by decide +kernel)

/-- With the digit-sum test mastered too. For the divisor 3, the learner either adds up the digits, which takes 5, or divides, which takes 9.
Dividing has to rule out the digit sums. -/
theorem withTrick : Masters subject (long ++ sums) testing 12 questions ∧ learning subject (long ++ sums) testing 12 questions = 396 ∧
    load subject (long ++ sums) testing 12 questions = 3 ∧ use subject (long ++ sums) testing 12 questions = 349 / 44 := numbers_few marks' withTrick_fresh (by decide +kernel)

theorem withTrick_threes : use subject (long ++ sums) testing 12 (questions.filter (·.1.1.val = 3)) = 7 :=
  (use_few (fun pair member => marks' pair (List.mem_filter.mp member).1) testing).trans (by decide +kernel)

/-- With the digit-sum test, the learner answers these questions with less work. -/
theorem quicker : use subject (long ++ sums) testing 12 questions < use subject long testing 12 questions := by
  rw [withTrick.2.2.2, without.2.2.2]; decide +kernel

/-- But it doesn't make testing cheaper to learn, because its new rules are only for reading off what long division leaves. -/
theorem same_learning : learning subject (long ++ sums) testing 12 questions = learning subject long testing 12 questions := by
  rw [withTrick.2.1, without.2.1]

/-- In this question, whatever is practised with the digit-sum test mastered can be practised without it for no more effort. -/
def NoEasier (question : Problem) : Prop :=
  ∀ entry ∈ few subject written testing question, ∀ way ∈ waysWith subject (few subject written (long ++ sums ++ testing) question) entry 12 question,
    ∃ other ∈ waysWith subject (few subject written (long ++ testing) question) entry 12 question,
      effort (few subject written (long ++ testing) question) testing (subject.start question) other.1 ≤
        effort (few subject written (long ++ sums ++ testing) question) testing (subject.start question) way.1

instance (question : Problem) : Decidable (NoEasier question) := inferInstanceAs (Decidable (∀ entry ∈ _, _))

theorem no_easier : ∀ pair ∈ questions, NoEasier pair.1 := fun pair member => by
  rcases sums_idle.2 pair member with three | idle
  · exact (by decide +kernel : ∀ pair ∈ questions.filter (·.1.1.val = 3), NoEasier pair.1) pair (List.mem_filter.mpr ⟨member, by simpa using three⟩)
  · have same : few subject written (long ++ sums ++ testing) pair.1 = few subject written (long ++ testing) pair.1 := by
      simp only [few, List.filter_append] at idle ⊢; rw [idle, List.append_nil]
    intro entry _ way there
    exact ⟨way, same ▸ there, by rw [same]; exact Nat.le_refl _⟩

/-- So it doesn't help with testing a divisor. -/
theorem trick_no_help : ¬ Helps subject long sums testing questions :=
  not_helps_of subject fun pair member _ taught => not_eases_few subject marks' marks withTrick.1.ends without.1.ends member (by rw [without_fresh, withTrick_fresh]; exact no_easier pair member) taught

/-! Later, a skill can teach the learner not to divide by 3 any more, because they know something better. -/

def threes : Weights Problem := (List.range 3).map fun left => (ask ⟨3, by decide⟩ left, 1)
def dontDivide : List (Entry Mark) := [.limit ⟨begin_ 3, []⟩]
def everything : List (Entry Mark) := long ++ testing ++ sums

/-- This costs 1 to learn, and then every question about 3 takes 4, because there is nothing left to rule out. -/
theorem dropped : Masters subject everything dontDivide 12 threes ∧ learning subject everything dontDivide 12 threes = 1 ∧
    load subject everything dontDivide 12 threes = 2 ∧ use subject everything dontDivide 12 threes = 4 := numbers_few (final := written) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Without the digit-sum test, a learner who doesn't divide by 3 can't start. So the test helps with this skill. -/
theorem trick_first : Helps subject (long ++ testing) sums dontDivide threes := by
  have member : .limit ⟨begin_ 3, []⟩ ∈ dontDivide := List.mem_cons_self
  obtain ⟨pair, there, up⟩ := dropped.1.used _ member
  have stuck : ∀ pair ∈ threes, let last := follow (long ++ testing ++ dontDivide) [] (subject.start pair.1)
      choices (long ++ testing ++ dontDivide) last = [] ∧ ¬ subject.right pair.1 last.page := by decide +kernel
  exact .of_wrong subject dropped.1 pair there member up [] (stuck pair there).1 (stuck pair there).2

/-- A false rule: a number that ends in 1 can be divided. -/
def lie : List (Entry Mark) := steps [see [((0, 0), some (.digit 1)), ((1, 0), none)] (1, 2) (.verdict true)]

/-- The false rule doesn't help. The questions have 2 into 11, and the learner may answer that it goes. -/
theorem lie_spoils : ¬ Helps subject long lie testing questions := by
  let asked := ask ⟨2, by decide⟩ 1
  have there : (asked, 1) ∈ questions := by decide +kernel
  have wrong : let last := follow (long ++ lie ++ testing) (1 :: List.replicate 10 0) (subject.start asked)
      choices (long ++ lie ++ testing) last = [] ∧ ¬ subject.right asked last.page := by decide +kernel
  exact fun ⟨⟨count, masters⟩, _⟩ => not_masters subject _ there _ wrong.1 wrong.2 count masters

end Ink.DivisibilityEffort
