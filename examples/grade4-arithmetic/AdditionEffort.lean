import ColumnAddition
import Effort
import Apart

/-! Draft: learning digit sums before column addition takes less effort than learning to add both digits and the carry in one go.

The questions are checked one by one, which takes a while. `build.sh` leaves this file out. -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ink.AdditionEffort

open ColumnAddition

/-- Knowing the sums of two digits, and the rules for the columns. -/
def sums : List (Entry Mark) := steps digitSums
def rest : List (Entry Mark) := steps columns

/-- Questions about addition: the sum of two digits, or two numbers with the same number of digits, units first. Zeros can stand in
front. -/
inductive Question where
  | sum (first second : Nat)
  | add (columns : List (Nat × Nat))

def number (digits : List Nat) : Nat := digits.foldr (fun digit rest => digit + 10 * rest) 0

def subject : Subject Mark Question where
  page
    | .sum first second => [((0, 0), .digit first), ((0, 1), .digit second)]
    | .add columns => ((0, 0), .plus) :: (List.range columns.length).flatMap fun column =>
        let here := columns.getD column (0, 0)
        [(site column 0, .digit here.1), (site column 1, .digit here.2)]
  right
    | .sum first second, page => page.at (0, 2) = some (.sum (first + second))
    | .add columns, page =>
      let answer := number (columns.map (·.1)) + number (columns.map (·.2))
      (List.range (columns.length + 1)).all fun column => page.at (site column 3) =
        if column < columns.length ∨ answer / 10 ^ column ≠ 0 then some (.digit (answer / 10 ^ column % 10)) else none

/-- The finished page of an addition. -/
def final (columns : List (Nat × Nat)) : Page Mark :=
  let first := number (columns.map (·.1))
  let second := number (columns.map (·.2))
  let answer := first + second
  let carried := fun column => (first % 10 ^ column + second % 10 ^ column) / 10 ^ column
  subject.page (.add columns) ++ (List.range (columns.length + 1)).map (fun column => (site column (-1), .carry (carried column))) ++
    (List.range columns.length).flatMap (fun column =>
      let here := columns.getD column (0, 0)
      [(site column 2, .sum (here.1 + here.2)), (site column 3, .digit (answer / 10 ^ column % 10))]) ++
    if carried columns.length = 1 then [(site columns.length 3, .digit 1)] else []

/-! Learning the column rules, with the digit sums mastered. -/

/-- Two digits with this sum. -/
def pair (value : Nat) : Nat × Nat := (min value 9, value - min value 9)

/-- For every sum, a question where no carry comes in and one where it comes in from 5 + 5. -/
def additions : List (List (Nat × Nat)) := (List.range 19).flatMap fun value => [[pair value], [(5, 5), pair value]]

/-- All of these are equally common. -/
def questions : Weights Question := additions.map (.add ·, 1)

def marksOf : Question → Page Mark
  | .sum first second => ((0, 2), .sum (first + second)) :: subject.page (.sum first second)
  | .add columns => final columns

def all (columns_ : List (Nat × Nat)) : List (Entry Mark) := few subject marksOf (sums ++ rest) (.add columns_)
def new (columns_ : List (Nat × Nat)) : List (Entry Mark) := few subject marksOf (fresh sums rest) (.add columns_)

/-- What has to be checked for each question. The learner always gets it right, nothing new costs more than 25, and the load is at most 7. -/
def Fine (numbers : List (Nat × Nat)) : Prop :=
  Checked subject sums rest 9 marksOf (.add numbers) ∧
    ∀ way ∈ ways (all numbers) 9 (subject.start (.add numbers)), (∀ entry ∈ new numbers, charge (new numbers) entry (timeline (all numbers) (new numbers) [] (subject.start (.add numbers)) way.1) ≤ 25) ∧
      peak (new numbers) (timeline (all numbers) (new numbers) [] (subject.start (.add numbers)) way.1) ≤ 7

instance (numbers : List (Nat × Nat)) : Decidable (Fine numbers) := inferInstanceAs (Decidable (_ ∧ ∀ way ∈ _, _ ∧ _))

theorem plain_0 : Fine [pair 0] := by decide +kernel
theorem plain_1 : Fine [pair 1] := by decide +kernel
theorem plain_2 : Fine [pair 2] := by decide +kernel
theorem plain_3 : Fine [pair 3] := by decide +kernel
theorem plain_4 : Fine [pair 4] := by decide +kernel
theorem plain_5 : Fine [pair 5] := by decide +kernel
theorem plain_6 : Fine [pair 6] := by decide +kernel
theorem plain_7 : Fine [pair 7] := by decide +kernel
theorem plain_8 : Fine [pair 8] := by decide +kernel
theorem plain_9 : Fine [pair 9] := by decide +kernel
theorem plain_10 : Fine [pair 10] := by decide +kernel
theorem plain_11 : Fine [pair 11] := by decide +kernel
theorem plain_12 : Fine [pair 12] := by decide +kernel
theorem plain_13 : Fine [pair 13] := by decide +kernel
theorem plain_14 : Fine [pair 14] := by decide +kernel
theorem plain_15 : Fine [pair 15] := by decide +kernel
theorem plain_16 : Fine [pair 16] := by decide +kernel
theorem plain_17 : Fine [pair 17] := by decide +kernel
theorem plain_18 : Fine [pair 18] := by decide +kernel
theorem carried_0 : Fine [(5, 5), pair 0] := by decide +kernel
theorem carried_1 : Fine [(5, 5), pair 1] := by decide +kernel
theorem carried_2 : Fine [(5, 5), pair 2] := by decide +kernel
theorem carried_3 : Fine [(5, 5), pair 3] := by decide +kernel
theorem carried_4 : Fine [(5, 5), pair 4] := by decide +kernel
theorem carried_5 : Fine [(5, 5), pair 5] := by decide +kernel
theorem carried_6 : Fine [(5, 5), pair 6] := by decide +kernel
theorem carried_7 : Fine [(5, 5), pair 7] := by decide +kernel
theorem carried_8 : Fine [(5, 5), pair 8] := by decide +kernel
theorem carried_9 : Fine [(5, 5), pair 9] := by decide +kernel
theorem carried_10 : Fine [(5, 5), pair 10] := by decide +kernel
theorem carried_11 : Fine [(5, 5), pair 11] := by decide +kernel
theorem carried_12 : Fine [(5, 5), pair 12] := by decide +kernel
theorem carried_13 : Fine [(5, 5), pair 13] := by decide +kernel
theorem carried_14 : Fine [(5, 5), pair 14] := by decide +kernel
theorem carried_15 : Fine [(5, 5), pair 15] := by decide +kernel
theorem carried_16 : Fine [(5, 5), pair 16] := by decide +kernel
theorem carried_17 : Fine [(5, 5), pair 17] := by decide +kernel
theorem carried_18 : Fine [(5, 5), pair 18] := by decide +kernel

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

/-- With the digit sums mastered, the columns cost at most 1950. -/
theorem columns_cost : learning subject sums rest 9 questions ≤ 1950 := by
  have := learning_most subject columns_masters (most := 25) fun pair member => charge_few subject (Known.of subject each) member (by
    obtain ⟨numbers, there, rfl⟩ := List.mem_map.mp member
    exact fun way here entry new => ((fine numbers there).2 way here).1 entry new)
  rwa [show (fresh sums rest).length * 25 = 1950 by decide +kernel] at this

theorem columns_load : load subject sums rest 9 questions ≤ 7 := load_most subject (Known.of subject each) fun _ member => by
  obtain ⟨numbers, there, rfl⟩ := List.mem_map.mp member
  exact fun way here => ((fine numbers there).2 way here).2

/-! Learning the digit sums. -/

def sumQuestions : Weights Question := (List.range 10).flatMap fun first => (List.range 10).map fun second => (.sum first second, 1)

/-- The learner gets each of these right, and nothing new costs more than 5. -/
def Easy (question : Question) : Prop :=
  Checked subject [] sums 2 marksOf question ∧ ∀ way ∈ ways (few subject marksOf ([] ++ sums) question) 2 (subject.start question),
    ∀ entry ∈ few subject marksOf (fresh [] sums) question,
      charge (few subject marksOf (fresh [] sums) question) entry
        (timeline (few subject marksOf ([] ++ sums) question) (few subject marksOf (fresh [] sums) question) [] (subject.start question) way.1) ≤ 5

instance (question : Question) : Decidable (Easy question) := inferInstanceAs (Decidable (_ ∧ _))

theorem easy : ∀ pair ∈ sumQuestions, Easy pair.1 := by decide +kernel
theorem sums_masters : Masters subject [] sums 2 sumQuestions := .of subject (by decide +kernel) (fun pair member => (easy pair member).1) (by decide +kernel)
theorem sums_cost : learning subject [] sums 2 sumQuestions ≤ 500 := by
  have := learning_most subject sums_masters (most := 5) fun pair member => charge_few subject (Known.of subject fun pair member => (easy pair member).1) member (easy pair member).2
  rwa [show (fresh [] sums).length * 5 = 500 by decide +kernel] at this

/-! The comparison. -/

/-- Learning the digit sums and then the columns costs at most 500 + 1950 = 2450 in total. Learning to add in one go, as a single skill,
costs at least 3607 on any questions at all. Both DAGs cover addition, by `sumsFirst_valid` and `withoutSums_valid`. -/
theorem sums_first_better :
    (Masters subject [] (steps (sumsFirst.part .digitSums)) 2 sumQuestions ∧ learning subject [] (steps (sumsFirst.part .digitSums)) 2 sumQuestions ≤ 500) ∧
      (Masters subject (steps (sumsFirst.part .digitSums)) (steps (sumsFirst.part .columns)) 9 questions ∧
        learning subject (steps (sumsFirst.part .digitSums)) (steps (sumsFirst.part .columns)) 9 questions ≤ 1950) ∧
      ∀ {AnyQuestion : Type} (other : Subject Mark AnyQuestion) (count : Nat) (weights : Weights AnyQuestion),
        Masters other [] (steps (withoutSums.part ())) count weights → 3607 ≤ learning other [] (steps (withoutSums.part ())) count weights := by
  refine ⟨⟨sums_masters, sums_cost⟩, ⟨columns_masters, columns_cost⟩, fun other count weights masters => ?_⟩
  have := learning_least other masters
  rwa [show ((fresh [] (steps (withoutSums.part ()))).map Entry.least).sum = 3607 by decide +kernel] at this

/-- Telling the rules apart adds 308 to the first and 3804 to the second. Mostly these are the
rules for writing the digit and for writing the carry, which go by the same marks. In one go there are 200 of each instead of 38. -/
theorem to_tell_apart : apartCost (clashes (sumsFirst.part .digitSums ++ sumsFirst.part .columns)) = 308 ∧ apartCost (clashes (withoutSums.part ())) = 3804 := by
  constructor <;> decide +kernel

#print axioms sums_first_better
#print axioms to_tell_apart

end Ink.AdditionEffort
