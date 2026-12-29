import ColumnAddition
import Quick

/-! Draft: learning digit sums before column addition takes less effort than learning to add both digits and the carry in one go. -/

set_option autoImplicit false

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

instance : subject.Reads := ⟨fun question _ _ alike => by cases question <;> simp only [subject, alike.seen]⟩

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

theorem columns_known : Known subject (sums ++ rest) questions marksOf := by decide +kernel
theorem columns_fresh : fresh sums rest = rest := by decide +kernel

/-- With the digit sums mastered, the columns cost about 463, with a load of 7. -/
theorem columns_cost : Masters subject sums rest 9 questions ∧ learning subject sums rest 9 questions = 6335887 / 13680 ∧ load subject sums rest 9 questions = 7 := by
  rw [← masters_few columns_known, learning_few columns_known, load_few columns_known, columns_fresh]; decide +kernel

/-! Learning the digit sums. -/

def sumQuestions : Weights Question := (List.range 10).flatMap fun first => (List.range 10).map fun second => (.sum first second, 1)

theorem sums_known : Known subject ([] ++ sums) sumQuestions marksOf := by decide +kernel
theorem sums_fresh : fresh [] sums = sums := by decide +kernel
theorem sums_cost : Masters subject [] sums 2 sumQuestions ∧ learning subject [] sums 2 sumQuestions = 200 ∧ load subject [] sums 2 sumQuestions = 3 := by
  rw [← masters_few sums_known, learning_few sums_known, load_few sums_known, sums_fresh]; decide +kernel

/-! The comparison. -/

/-- Learning the digit sums and then the columns costs 200 + 463 = 663 in total. Learning to add in one go, as a single skill,
costs at least 1203 on any questions at all. Both DAGs cover addition, by `sumsFirst_valid` and `withoutSums_valid`. -/
theorem sums_first_better :
    (Masters subject [] (steps (sumsFirst.part .digitSums)) 2 sumQuestions ∧ learning subject [] (steps (sumsFirst.part .digitSums)) 2 sumQuestions = 200) ∧
      (Masters subject (steps (sumsFirst.part .digitSums)) (steps (sumsFirst.part .columns)) 9 questions ∧
        learning subject (steps (sumsFirst.part .digitSums)) (steps (sumsFirst.part .columns)) 9 questions = 6335887 / 13680) ∧
      ∀ {AnyQuestion : Type} (other : Subject Mark AnyQuestion) (count : Nat) (weights : Weights AnyQuestion),
        Masters other [] (steps (withoutSums.part ())) count weights → 1203 ≤ learning other [] (steps (withoutSums.part ())) count weights := by
  refine ⟨⟨sums_cost.1, sums_cost.2.1⟩, ⟨columns_cost.1, columns_cost.2.1⟩, fun other count weights masters => ?_⟩
  have := learning_least other masters
  rwa [show ((fresh [] (steps (withoutSums.part ()))).map Entry.parts).sum = 1203 by decide +kernel] at this

end Ink.AdditionEffort
