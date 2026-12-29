import Effort
import Filling

/-! Knowing several ways to do the same thing. A learner gets from mark 100 to mark 99, one mark at a time, and then has a new rule to
use. There is a slow way and a quick way. The learner who knows both may prefer the quick one, so the slow one costs little. -/

set_option autoImplicit false

namespace Ink.Habits

/-- A way of so many moves. The marks in between are its own. -/
def way (own length : Nat) : List (Step Nat) :=
  [see [((0, 0), some 100), ((1, 0), none)] (1, 0) own] ++
    ((List.range (length - 2)).map fun next => see [((0, 0), some (own + next)), ((1, 0), none)] (1, 0) (own + next + 1)) ++
    [see [((0, 0), some (own + length - 2)), ((1, 0), none)] (1, 0) 99]

def slow : List (Step Nat) := way 200 12
def quick : List (Step Nat) := way 10 2
/-- The quick way three times more, with other marks. -/
def copies : List (Step Nat) := way 20 2 ++ way 30 2 ++ way 40 2
/-- Twenty ways of different lengths. The first is as quick as `quick`. -/
def twenty : List (Step Nat) := (List.range 20).flatMap fun each => way (300 + 20 * each) (2 + each % 5)

/-- What is learned next. -/
def next : List (Step Nat) := [see [((0, 0), some 99)] (0, 1) 98]

def subject : Subject Nat Unit where
  page _ := [((0, 0), 100)]
  right _ page := page.any (·.2 = 98)

/-- By this habit: what `next` costs to learn, what it takes to use, and the load. -/
def numbers (known : List (Step Nat)) (habit : Habit Nat) : Rat × Rat × Nat :=
  (learning subject known next habit 14 [((), 1)], use subject known next habit 14 [((), 1)], load subject known next habit 14 [((), 1)])

theorem quick_only : numbers quick [] = (4, 3, 2) := by decide +kernel
theorem slow_only : numbers slow [] = (14, 13, 2) := by decide +kernel

/-- After the slow way and then the quick way, the next rule costs as little as after the quick way alone. There is only one more thing
to rule out. -/
theorem slow_then_quick : numbers (slow ++ quick) quick = (4, 4, 3) := by decide +kernel

/-- Learning the quick way again with other marks gains nothing. There is more to rule out. -/
theorem copies_gain_nothing : numbers (slow ++ quick ++ copies) quick = (4, 7, 6) := by decide +kernel

/-- Twenty ways get in each other's way at the moment when one is chosen. -/
theorem twenty_ways : numbers twenty (way 300 2) = (4, 22, 21) := by decide +kernel

/-- Without a preference, the slow way would count as much as the quick one. -/
theorem no_preference : numbers (slow ++ quick) [] = (9, 9, 3) := by decide +kernel

/-- With both ways known, the learner can always reach the end, whichever way they take. -/
theorem either_way : Masters subject (slow ++ quick) next 14 [((), 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩

#print axioms slow_then_quick
end Ink.Habits
