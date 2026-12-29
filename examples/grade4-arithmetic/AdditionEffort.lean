import ColumnAddition

/-! Draft: learning digit sums before column addition takes less effort than learning to add both digits and the carry in one go.

The questions are checked one by one, which takes a while. Only `make everything` includes this file. -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ink.AdditionEffort

open ColumnAddition

/-- Knowing the sums of two digits, and the rules for the columns. -/
def sums : List (Entry Mark) := steps digitSums
def rest : List (Entry Mark) := steps columns

/-- The finished page of an addition. -/
def final (problem : Problem) : Page Mark := (givenSites problem ++ blanks problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

/-! Learning the column rules, with the digit sums mastered. -/

theorem small {number count : Nat} (some_ : 0 < count) (less : number < 10 ^ count) : Decimal.width number ≤ count := Decimal.width_le some_ less

/-- Two digits with this sum, for a sum up to 18. -/
def pair (value : Nat) : Nat × Nat := (min value 9, min (value - 9) 9)

theorem pair_small (value : Nat) : (pair value).1 ≤ 9 ∧ (pair value).2 ≤ 9 := ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- Two digits with this sum, and nothing is carried into their column. -/
def plain (value : Nat) : Problem := ⟨(pair value).1, (pair value).2, 1, by have := pair_small value; exact ⟨small (by decide) (by omega), small (by decide) (by omega)⟩⟩

/-- Two digits with this sum, and a 1 is carried into their column from 5 + 5. -/
def carried (value : Nat) : Problem :=
  ⟨10 * (pair value).1 + 5, 10 * (pair value).2 + 5, 2, by have := pair_small value; exact ⟨small (by decide) (by omega), small (by decide) (by omega)⟩⟩

/-- For every sum, a question where no carry comes in and one where it comes in from 5 + 5. -/
def additions : List Problem := (List.range 19).flatMap fun value => [plain value, carried value]

/-- All of these are equally common. -/
def questions : Weights Question := additions.map (.add ·, 1)

def marksOf : Question → Page Mark
  | .sum first second => ((0, 2), .sum (first + second)) :: subject.page (.sum first second)
  | .add problem => final problem

def all (problem : Problem) : List (Entry Mark) := few subject marksOf (sums ++ rest) (.add problem)
def new (problem : Problem) : List (Entry Mark) := few subject marksOf (fresh sums rest) (.add problem)

/-- What has to be checked for each question. The learner always gets it right, and the load is at most 10. -/
def Fine (numbers : Problem) : Prop :=
  Checked subject sums rest 9 marksOf (.add numbers) ∧
    ∀ way ∈ ways (all numbers) 9 (subject.start (.add numbers)),
      peak (new numbers) (timeline (all numbers) [] (subject.start (.add numbers)) way.1) ≤ 10

instance (numbers : Problem) : Decidable (Fine numbers) := inferInstanceAs (Decidable (_ ∧ ∀ way ∈ _, _))

theorem plain_0 : Fine (plain 0) := by decide +kernel
theorem plain_1 : Fine (plain 1) := by decide +kernel
theorem plain_2 : Fine (plain 2) := by decide +kernel
theorem plain_3 : Fine (plain 3) := by decide +kernel
theorem plain_4 : Fine (plain 4) := by decide +kernel
theorem plain_5 : Fine (plain 5) := by decide +kernel
theorem plain_6 : Fine (plain 6) := by decide +kernel
theorem plain_7 : Fine (plain 7) := by decide +kernel
theorem plain_8 : Fine (plain 8) := by decide +kernel
theorem plain_9 : Fine (plain 9) := by decide +kernel
theorem plain_10 : Fine (plain 10) := by decide +kernel
theorem plain_11 : Fine (plain 11) := by decide +kernel
theorem plain_12 : Fine (plain 12) := by decide +kernel
theorem plain_13 : Fine (plain 13) := by decide +kernel
theorem plain_14 : Fine (plain 14) := by decide +kernel
theorem plain_15 : Fine (plain 15) := by decide +kernel
theorem plain_16 : Fine (plain 16) := by decide +kernel
theorem plain_17 : Fine (plain 17) := by decide +kernel
theorem plain_18 : Fine (plain 18) := by decide +kernel
theorem carried_0 : Fine (carried 0) := by decide +kernel
theorem carried_1 : Fine (carried 1) := by decide +kernel
theorem carried_2 : Fine (carried 2) := by decide +kernel
theorem carried_3 : Fine (carried 3) := by decide +kernel
theorem carried_4 : Fine (carried 4) := by decide +kernel
theorem carried_5 : Fine (carried 5) := by decide +kernel
theorem carried_6 : Fine (carried 6) := by decide +kernel
theorem carried_7 : Fine (carried 7) := by decide +kernel
theorem carried_8 : Fine (carried 8) := by decide +kernel
theorem carried_9 : Fine (carried 9) := by decide +kernel
theorem carried_10 : Fine (carried 10) := by decide +kernel
theorem carried_11 : Fine (carried 11) := by decide +kernel
theorem carried_12 : Fine (carried 12) := by decide +kernel
theorem carried_13 : Fine (carried 13) := by decide +kernel
theorem carried_14 : Fine (carried 14) := by decide +kernel
theorem carried_15 : Fine (carried 15) := by decide +kernel
theorem carried_16 : Fine (carried 16) := by decide +kernel
theorem carried_17 : Fine (carried 17) := by decide +kernel
theorem carried_18 : Fine (carried 18) := by decide +kernel

theorem fine : ∀ numbers ∈ additions, Fine numbers := by
  simp only [additions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ ⟨value, small, rfl | rfl⟩
  · match value, small with
    | 0, _ => exact plain_0
    | 1, _ => exact plain_1
    | 2, _ => exact plain_2
    | 3, _ => exact plain_3
    | 4, _ => exact plain_4
    | 5, _ => exact plain_5
    | 6, _ => exact plain_6
    | 7, _ => exact plain_7
    | 8, _ => exact plain_8
    | 9, _ => exact plain_9
    | 10, _ => exact plain_10
    | 11, _ => exact plain_11
    | 12, _ => exact plain_12
    | 13, _ => exact plain_13
    | 14, _ => exact plain_14
    | 15, _ => exact plain_15
    | 16, _ => exact plain_16
    | 17, _ => exact plain_17
    | 18, _ => exact plain_18
    | value + 19, small => omega
  · match value, small with
    | 0, _ => exact carried_0
    | 1, _ => exact carried_1
    | 2, _ => exact carried_2
    | 3, _ => exact carried_3
    | 4, _ => exact carried_4
    | 5, _ => exact carried_5
    | 6, _ => exact carried_6
    | 7, _ => exact carried_7
    | 8, _ => exact carried_8
    | 9, _ => exact carried_9
    | 10, _ => exact carried_10
    | 11, _ => exact carried_11
    | 12, _ => exact carried_12
    | 13, _ => exact carried_13
    | 14, _ => exact carried_14
    | 15, _ => exact carried_15
    | 16, _ => exact carried_16
    | 17, _ => exact carried_17
    | 18, _ => exact carried_18
    | value + 19, small => omega

theorem each : ∀ pair ∈ questions, Checked subject sums rest 9 marksOf pair.1 := fun _ member => by
  obtain ⟨numbers, there, rfl⟩ := List.mem_map.mp member
  exact (fine numbers there).1

theorem columns_masters : Masters subject sums rest 9 questions :=
  .of subject (fun _ member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact (by decide : (0 : Rat) < 1)) each (by decide +kernel)

theorem columns_load : load subject sums rest 9 questions ≤ 10 := load_most subject (Known.of subject each) fun _ member => by
  obtain ⟨numbers, there, rfl⟩ := List.mem_map.mp member
  exact (fine numbers there).2

/-! Learning the digit sums. -/

def sumQuestions : Weights Question := (List.range 10).flatMap fun first => (List.range 10).map fun second => (.sum first second, 1)

theorem easy : ∀ pair ∈ sumQuestions, Checked subject [] sums 2 marksOf pair.1 := by decide +kernel
theorem sums_masters : Masters subject [] sums 2 sumQuestions := .of subject (by decide +kernel) easy (by decide +kernel)
/-! The comparison. -/

/-- Learning the digit sums and then the columns costs 300 + 387 = 687 in total. Learning to add in one go, as a single skill, costs 1807. Both
DAGs cover addition, by `sumsFirst_valid` and `withoutSums_valid`. -/
theorem sums_first_cheaper :
    Masters subject [] (sumsFirst.part .digitSums) 2 sumQuestions ∧ learning [] (sumsFirst.part .digitSums) = 300 ∧
      Masters subject (sumsFirst.part .digitSums) (sumsFirst.part .columns) 9 questions ∧
      learning (sumsFirst.part .digitSums) (sumsFirst.part .columns) = 387 ∧ learning [] (withoutSums.part ()) = 1807 :=
  ⟨sums_masters, by decide +kernel, columns_masters, by decide +kernel, by decide +kernel⟩


end Ink.AdditionEffort
