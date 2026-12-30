import Subtracting
import Multiplying
import Carrying

/-! Column addition, column subtraction and multiplying by one digit, all known at once, don't get in each other's way.

A learner who knows the digit places, the digit sums and the rules for all three gets every column subtraction right, and every multiplication by one
digit (`subtraction_right` with `subtraction_apart`, and `multiplication_right` with `multiplication_apart`). The same holds with any other rules that look for marks
of their own. The numbers can have any length, in the notations of `Subtracting.lean` and `Multiplying.lean`. `Adding.lean` proves the same for addition, and
`Covering.lean` does this for a whole DAG with 35 skills. It has other rules for multiplying by one digit (`OneDigit.lean`).

Knowing addition doesn't change how a subtraction goes, either (`subtraction_same`). So with these rules, column addition doesn't help with subtraction.

The digit sums go by a note over each column that it is to be added. Without it, a learner who sees 8 over 3 in a subtraction can start to add them
(`loose_adds`). A borrowed ten and a carried ten are different marks. If they looked the same, the learner would have to tell them apart in some
other way. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Together

open Decimal Columns Columns.Mark

/-- Point to the digit in the named place, up to the millions, by writing it below. A place to the left of the number has a 0. -/
def places : List (Step Mark) := (List.range 7).flatMap fun place : Nat =>
  see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), none)] (0, 1) (digit 0) ::
    (List.range 10).map fun value => see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), some (digit value))] (0, 1) (digit value)

/-- In a column with a note that it is to be added, 7 over 8 gives 15, and so on, for a lower digit below this limit. -/
def sumsBelow (limit : Nat) : List (Step Mark) := (List.range 10).flatMap fun first => (List.range limit).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -2), some adding)] (0, 2) (both (first + second))

/-- The sums of every two digits. -/
def sums : List (Step Mark) := sumsBelow 10

/-- The learner sees the plus sign and notes over each column that it is to be added. Then they work from the right, as in `ColumnAddition.lean`.
The last carried 1 is written in front only if the column before it was added. A multiplication can end with a carried 1 too.
These are the rules for sums of two digits below this limit. -/
def columnsBelow (limit : Nat) : List (Step Mark) :=
  [see [((0, 0), some plus)] (-1, -2) adding, see [((0, 0), some plus)] (-1, -1) (carry 0),
    see [((0, 0), some (carry 1)), ((0, 1), none), ((1, -1), some adding)] (0, 4) (digit 1)] ++
  (List.range 10).map (fun value => see [((0, 0), some adding), ((-1, 2), some (digit value))] (-1, 0) adding) ++
  (List.range limit).flatMap fun value => (List.range 2).flatMap fun carried =>
    [see [((0, 0), some (both value)), ((0, -3), some (carry carried))] (0, 1) (digit ((value + carried) % 10)),
      see [((0, 0), some (both value)), ((0, -3), some (carry carried))] (-1, -3) (carry ((value + carried) / 10))]

def columns : List (Step Mark) := columnsBelow 19

/-- Adding a number that has only the digits 0 and 1, such as 1 or 100. No sum of two digits is more than 10. -/
def addingOne : List (Step Mark) := sumsBelow 2 ++ columnsBelow 11

/-- What the learner knows in addition. -/
def extra : List (Step Mark) := places ++ sums ++ columns

/-- A mark that never comes up in a column subtraction. -/
def NotSubtracting : Mark → Prop
  | digit _ | minus | lent _ | left _ | nine | now _ => False
  | _ => True

/-- A mark that never comes up in a multiplication. -/
def NotMultiplying : Mark → Prop
  | digit _ | cross | line | carry _ | times _ | product _ | sum _ => False
  | _ => True

instance : DecidablePred NotSubtracting := fun mark => by cases mark <;> simp only [NotSubtracting] <;> infer_instance
instance : DecidablePred NotMultiplying := fun mark => by cases mark <;> simp only [NotMultiplying] <;> infer_instance

/-- Each of these steps looks for such a mark, checked by going through the cues. -/
theorem looks_of {strange : Mark → Prop} [DecidablePred strange] {all : List (Step Mark)}
    (checked : ∀ step ∈ all, ∃ look ∈ step.sees, (match look.2 with | some (.mark mark) => decide (strange mark) | _ => false) = true) : ∀ step ∈ all, Looks strange step := by
  intro step member
  obtain ⟨look, seen, there⟩ := checked step member
  split at there
  · rename_i mark same; exact ⟨look, seen, mark, same, of_decide_eq_true there⟩
  · cases there

theorem plain_of {strange : Mark → Prop} [DecidablePred strange] {all : List (Step Mark)}
    (checked : ∀ step ∈ all, (match step.does with | .write _ (.mark mark) => decide (¬ strange mark) | _ => false) = true) : ∀ step ∈ all, Plain strange step := by
  intro step member mark writes
  have checked := checked step member
  rcases writes with ⟨_, does⟩ | does <;> rw [does] at checked
  · exact of_decide_eq_true checked
  · cases checked

/-- Every rule for places, addition or multiplication looks for a mark that a subtraction never has. -/
theorem subtraction_apart : ∀ step ∈ extra ++ Multiplying.inSteps, Looks NotSubtracting step := looks_of (by decide +kernel)
/-- Every rule for places, addition or subtraction looks for a mark that a multiplication never has. -/
theorem multiplication_apart : ∀ step ∈ extra ++ Subtracting.inSteps, Looks NotMultiplying step := looks_of (by decide +kernel)

/-- No rule for subtraction writes such a mark, and no rule for multiplication does. -/
theorem subtraction_plain : ∀ step ∈ Subtracting.inSteps, Plain NotSubtracting step := plain_of (by decide +kernel)
theorem multiplication_plain : ∀ step ∈ Multiplying.inSteps, Plain NotMultiplying step := plain_of (by decide +kernel)

/-- A column subtraction shows only digits and a minus sign. -/
theorem subtraction_clean (problem : Subtracting.Problem) : ∀ item ∈ Subtracting.page problem, ¬ NotSubtracting item.2 := by
  intro item member
  simp only [Subtracting.page, Subtracting.givenSites, List.mem_filterMap, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Option.map_eq_some_iff] at member
  obtain ⟨place, rfl | ⟨column, few, rfl | rfl⟩, mark, here, rfl⟩ := member
  · cases (show some minus = some mark from here); exact id
  · cases (Subtracting.top_cell few).symm.trans here; exact id
  · cases (Subtracting.bottom_cell few).symm.trans here; exact id

/-- A multiplication shows only digits, a cross and a line. -/
theorem multiplication_clean (problem : Multiplying.Problem) : ∀ item ∈ Multiplying.page problem, ¬ NotMultiplying item.2 := by
  intro item member
  obtain ⟨place, _, here⟩ := List.mem_filterMap.mp member
  obtain ⟨mark, here, rfl⟩ := Option.map_eq_some_iff.mp here
  simp only [Multiplying.finished] at here
  repeat' split at here
  all_goals first | (cases here; exact id) | cases here

/-! Every problem still comes out right, whatever else is known that looks for other marks. -/

theorem subtraction_right {others : List (Step Mark)} (apart : ∀ step ∈ others, Looks NotSubtracting step) (problem : Subtracting.Problem) :
    EndsRight (steps Subtracting.inSteps ++ steps others) (Subtracting.subject.right problem) (Subtracting.blanks problem).length ⟨Subtracting.page problem, []⟩ := by
  refine (right_more apart (fun step member => subtraction_plain step (by simpa [steps] using member)) ⟨subtraction_clean problem, by simp⟩ _ _).mpr ?_
  refine ends_of_over (Subtracting.all_fill problem).over_within fun _ reaches over => ?_
  exact Subtracting.finished_right ((Subtracting.all_fill problem).ends reaches over)

/-- Knowing addition and multiplication as well changes nothing about how a subtraction goes: at every step the learner thinks about the same. -/
theorem subtraction_same (problem : Subtracting.Problem) {way : List (Move Mark)}
    (can : Way (steps Subtracting.inSteps ++ steps (extra ++ Multiplying.inSteps)) ⟨Subtracting.page problem, []⟩ way) :
    busys (steps Subtracting.inSteps ++ steps (extra ++ Multiplying.inSteps)) ⟨Subtracting.page problem, []⟩ way =
      busys (steps Subtracting.inSteps) ⟨Subtracting.page problem, []⟩ way :=
  busys_more subtraction_apart (fun step member => subtraction_plain step (by simpa [steps] using member)) ⟨subtraction_clean problem, by simp⟩ can

section Multiplication

open Multiplying

theorem multiplication_right {others : List (Step Mark)} (apart : ∀ step ∈ others, Looks NotMultiplying step) (problem : Problem) :
    EndsRight (steps inSteps ++ steps others) (subject.right problem) (blanks true problem).length ⟨page problem, []⟩ := by
  refine (right_more apart (fun step member => multiplication_plain step (by simpa [steps] using member)) ⟨multiplication_clean problem, by simp⟩ _ _).mpr ?_
  exact ends_of_over (fills inSteps_enough problem).over_within fun _ reaches over => finished_right ((fills inSteps_enough problem).ends reaches over)

end Multiplication

/-- Digit sums that only look at the two digits, as in `ColumnAddition.lean`. -/
def loose : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second))] (0, 2) (both (first + second))

/-- With those, a learner who sees 8 − 3 can write 11 under it. -/
theorem loose_adds : ∃ move ∈ choices (steps (loose ++ Subtracting.inSteps)) ⟨Subtracting.page (Subtracting.shortest ⟨(8, 3), by decide⟩), []⟩,
    move.act = ⟨[], .written (-1, 2) (both 11)⟩ := by decide +kernel


end Ink.Together
