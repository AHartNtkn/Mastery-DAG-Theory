import ColumnAddition
import Effort

/-! Draft: learning digit sums before column addition takes less effort than learning to add both digits and the carry in one go.

The exercises are checked one by one, which takes about a quarter of an hour. `build.sh` leaves this file out. -/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Ink.AdditionEffort

open ColumnAddition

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

/-! Practising the column rules, with the digit sums mastered. -/

/-- One exercise, the rules that it is there for, and a limit for its work. -/
structure Plan where
  numbers : List (Nat × Nat)
  steps : List (Step Mark)
  most : Rat

/-- Two digits with this sum. -/
def pair (value : Nat) : Nat × Nat := (min value 9, value - min value 9)

/-- A sum with no carry coming in. -/
def single (value : Nat) : Plan :=
  ⟨[pair value], [writeDigit value 0, writeCarry value 0, firstCarry] ++ (if value < 10 then [] else [lastCarry]), if value < 10 then 20 else 23⟩

/-- The same sum with a carry coming in from 5 + 5. -/
def carrying (value : Nat) : Plan := ⟨[(5, 5), pair value], [writeDigit value 1, writeCarry value 1], if value < 9 then 42 else 48⟩

abbrev Practice (plan : Plan) : Prop := Exercise subject digitSums columns 9 (.add plan.numbers) plan.steps plan.most

/-- The steps that can come up in this exercise. -/
def few (steps : List (Step Mark)) (columns : List (Nat × Nat)) : List (Step Mark) :=
  steps.filter (·.canCome (subject.page (.add columns)) (final columns))

theorem Plan.works (plan : Plan) (closed : Closed (digitSums ++ columns) (subject.page (.add plan.numbers)) (final plan.numbers))
    (start : ∀ mark ∈ subject.page (.add plan.numbers), mark ∈ final plan.numbers)
    (sure : Sure (few (digitSums ++ columns) plan.numbers) (subject.right (.add plan.numbers)) 9 (subject.start (.add plan.numbers)) plan.steps = true)
    (work : mean (few (digitSums ++ columns) plan.numbers) (fun way =>
      (total (few (digitSums ++ columns) plan.numbers) (few columns plan.numbers) (subject.start (.add plan.numbers)) way : Nat)) 9
        (subject.start (.add plan.numbers)) ≤ plan.most) : Practice plan :=
  Exercise.of subject closed start rfl rfl sure work

macro "check" : tactic => `(tactic| exact Plan.works _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem plain_0 : Practice (single 0) := by check
theorem plain_1 : Practice (single 1) := by check
theorem plain_2 : Practice (single 2) := by check
theorem plain_3 : Practice (single 3) := by check
theorem plain_4 : Practice (single 4) := by check
theorem plain_5 : Practice (single 5) := by check
theorem plain_6 : Practice (single 6) := by check
theorem plain_7 : Practice (single 7) := by check
theorem plain_8 : Practice (single 8) := by check
theorem plain_9 : Practice (single 9) := by check
theorem plain_10 : Practice (single 10) := by check
theorem plain_11 : Practice (single 11) := by check
theorem plain_12 : Practice (single 12) := by check
theorem plain_13 : Practice (single 13) := by check
theorem plain_14 : Practice (single 14) := by check
theorem plain_15 : Practice (single 15) := by check
theorem plain_16 : Practice (single 16) := by check
theorem plain_17 : Practice (single 17) := by check
theorem plain_18 : Practice (single 18) := by check
theorem carried_0 : Practice (carrying 0) := by check
theorem carried_1 : Practice (carrying 1) := by check
theorem carried_2 : Practice (carrying 2) := by check
theorem carried_3 : Practice (carrying 3) := by check
theorem carried_4 : Practice (carrying 4) := by check
theorem carried_5 : Practice (carrying 5) := by check
theorem carried_6 : Practice (carrying 6) := by check
theorem carried_7 : Practice (carrying 7) := by check
theorem carried_8 : Practice (carrying 8) := by check
theorem carried_9 : Practice (carrying 9) := by check
theorem carried_10 : Practice (carrying 10) := by check
theorem carried_11 : Practice (carrying 11) := by check
theorem carried_12 : Practice (carrying 12) := by check
theorem carried_13 : Practice (carrying 13) := by check
theorem carried_14 : Practice (carrying 14) := by check
theorem carried_15 : Practice (carrying 15) := by check
theorem carried_16 : Practice (carrying 16) := by check
theorem carried_17 : Practice (carrying 17) := by check
theorem carried_18 : Practice (carrying 18) := by check

def plans : List Plan := (List.range 19).map single ++ (List.range 19).map carrying

theorem practised : ∀ plan ∈ plans, Practice plan := by
  simp only [plans, List.mem_append, List.mem_map, List.mem_range]
  rintro _ (⟨value, small, rfl⟩ | ⟨value, small, rfl⟩)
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

/-- With the digit sums mastered, 1265 is enough to learn the columns. -/
theorem columns_learnable : Learnable subject digitSums columns 1265 := by
  have := Learnable.of subject (known := digitSums) (new := columns) (count := 9) (plans.map fun plan => (.add plan.numbers, plan.steps, plan.most))
    (fun part member => by obtain ⟨plan, there, rfl⟩ := List.mem_map.mp member; exact practised plan there) (by
      have : ∀ step ∈ columns, ∃ plan ∈ plans, step ∈ plan.steps := by decide +kernel
      intro step member
      obtain ⟨plan, there, practised⟩ := this step member
      exact ⟨_, List.mem_map.mpr ⟨plan, there, rfl⟩, practised⟩)
  rwa [show ((plans.map fun plan => ((.add plan.numbers : Question), plan.steps, plan.most)).map (·.2.2)).sum = 1265 by decide +kernel] at this

/-! Practising the digit sums, one at a time. -/

def digitPairs : List (Nat × Nat) := (List.range 10).flatMap fun first => (List.range 10).map (first, ·)

def summed (pair : Nat × Nat) : Page Mark := ((0, 2), .sum (pair.1 + pair.2)) :: subject.page (.sum pair.1 pair.2)

def sumStep (pair : Nat × Nat) : Step Mark := see [((0, 0), some (.digit pair.1)), ((0, 1), some (.digit pair.2))] (0, 2) (.sum (pair.1 + pair.2))

/-- 300 is enough to learn the digit sums. -/
theorem sums_learnable : Learnable subject [] digitSums 300 := by
  have each : ∀ pair ∈ digitPairs, Exercise subject [] digitSums 2 (.sum pair.1 pair.2) [sumStep pair] 3 := by
    have facts : ∀ pair ∈ digitPairs, Closed ([] ++ digitSums) (subject.page (.sum pair.1 pair.2)) (summed pair) ∧
        (∀ mark ∈ subject.page (.sum pair.1 pair.2), mark ∈ summed pair) ∧
        digitSums.filter (·.canCome (subject.page (.sum pair.1 pair.2)) (summed pair)) = [sumStep pair] ∧
        Sure [sumStep pair] (subject.right (.sum pair.1 pair.2)) 2 (subject.start (.sum pair.1 pair.2)) [sumStep pair] = true ∧
        mean [sumStep pair] (fun way => (total [sumStep pair] [sumStep pair] (subject.start (.sum pair.1 pair.2)) way : Nat)) 2
          (subject.start (.sum pair.1 pair.2)) ≤ 3 := by decide +kernel
    intro pair member
    obtain ⟨closed, start, few, sure, work⟩ := facts pair member
    exact Exercise.of subject closed start few few sure work
  have := Learnable.of subject (known := []) (new := digitSums) (count := 2) (digitPairs.map fun pair => (.sum pair.1 pair.2, [sumStep pair], 3))
    (fun part member => by obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member; exact each pair there) (by
      have : ∀ step ∈ digitSums, ∃ pair ∈ digitPairs, step ∈ [sumStep pair] := by decide +kernel
      intro step member
      obtain ⟨pair, there, practised⟩ := this step member
      exact ⟨_, List.mem_map.mpr ⟨pair, there, rfl⟩, practised⟩)
  rwa [show ((digitPairs.map fun pair => ((.sum pair.1 pair.2 : Question), [sumStep pair], (3 : Rat))).map (·.2.2)).sum = 300 by decide +kernel] at this

/-! The comparison. -/

/-- Learning the digit sums and then the columns takes at most 300 + 1265 = 1565, with 1265 for the harder skill. Learning to add in one
go, as a single skill, takes at least 1605 on any questions at all. So the first DAG is better both in total and for its hardest skill.
Both DAGs cover addition, by `sumsFirst_valid` and `withoutSums_valid`. -/
theorem sums_first_better :
    Learnable subject [] (sumsFirst.part .digitSums) 300 ∧ Learnable subject (sumsFirst.part .digitSums) (sumsFirst.part .columns) 1265 ∧
      ∀ {AnyQuestion : Type} (questions : Subject Mark AnyQuestion) (most : Rat), Learnable questions [] (withoutSums.part ()) most → 1605 ≤ most := by
  refine ⟨sums_learnable, columns_learnable, fun questions most learnable => ?_⟩
  have once : (inOneGo).Nodup := by decide +kernel
  have := Learnable.least once learnable
  rwa [show (inOneGo.map fun step => 1 + step.cue).sum = 1605 by decide +kernel] at this

#print axioms sums_first_better

end Ink.AdditionEffort
