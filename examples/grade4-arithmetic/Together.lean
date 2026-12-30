import Subtracting
import Multiplying
import Carrying

/-! Column addition, column subtraction and multiplying by one digit, learned one after the other, don't get in each other's way.

A learner who also knows the digit places, the digit sums and column addition still gets every column subtraction right, and every multiplication by one
digit (`subtraction_right`, `multiplication_right`). After learning to subtract and to multiply, they do every addition just as before (`additions_still`). That holds
for numbers of any length.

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

/-- In a column with a note that it is to be added, 7 over 8 gives 15, and so on for every two digits. -/
def sums : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -2), some adding)] (0, 2) (both (first + second))

/-- The learner sees the plus sign and notes over each column that it is to be added. Then they work from the right, as in `ColumnAddition.lean`.
The last carried 1 is written in front only if the column before it was added. A multiplication can end with a carried 1 too. -/
def columns : List (Step Mark) :=
  [see [((0, 0), some plus)] (-1, -2) adding, see [((0, 0), some plus)] (-1, -1) (carry 0),
    see [((0, -1), some (carry 1)), ((0, 0), none), ((1, -2), some adding)] (0, 3) (digit 1)] ++
  (List.range 10).map (fun value => see [((0, 0), some adding), ((-1, 2), some (digit value))] (-1, 0) adding) ++
  (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (0, 3) (digit ((value + carried) % 10)),
      see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (-1, -1) (carry ((value + carried) / 10))]

/-- What the learner knows in addition. -/
def extra : List (Step Mark) := places ++ sums ++ columns

/-- A mark that only comes with a question about places or addition. A carry isn't one, because it comes with multiplications too. -/
def Added : Mark → Prop
  | plus | adding | both _ | asked _ => True
  | _ => False

instance : DecidablePred Added := fun mark => by cases mark <;> simp only [Added] <;> infer_instance

/-- Every rule for places or addition looks for such a mark. -/
theorem extra_looks : ∀ step ∈ extra, Looks Added step := by
  intro step member
  simp only [extra, places, sums, columns, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (⟨place, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩) | ((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl | rfl⟩ <;> simp [Looks, see, Added]

/-- The rule neither writes nor looks for such a mark. -/
def Other (step : Step Mark) : Prop := (match step.does with | .write _ (.mark mark) => ¬ Added mark | _ => False) ∧
  ∀ look ∈ step.sees, match look.2 with | some (.mark mark) => ¬ Added mark | _ => True

instance (step : Step Mark) : Decidable (Other step) := by
  unfold Other
  refine @instDecidableAnd _ _ (by split <;> infer_instance) (@List.decidableBAll _ _ (fun look => by split <;> infer_instance) _)

theorem Other.plain {step : Step Mark} (other : Other step) : Plain Added step := by
  rintro mark (⟨place, does⟩ | does) <;> have := other.1 <;> rw [does] at this
  · exact this
  · exact this.elim

theorem Other.apart {step : Step Mark} (other : Other step) : step ∉ extra := fun member => by
  obtain ⟨look, seen, mark, same, added⟩ := extra_looks step member
  have := other.2 look seen
  rw [same] at this; exact this added

/-- That holds for every rule for subtraction and for multiplication. -/
theorem subtraction_other : ∀ step ∈ Subtracting.inSteps, Other step := by decide +kernel
theorem multiplication_other : ∀ step ∈ Multiplying.inSteps, Other step := by decide +kernel

/-- A column subtraction shows only digits and a minus sign. -/
theorem subtraction_clean (problem : Subtracting.Problem) : ∀ item ∈ Subtracting.page problem, ¬ Added item.2 := by
  intro item member
  simp only [Subtracting.page, Subtracting.givenSites, List.mem_filterMap, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Option.map_eq_some_iff] at member
  obtain ⟨place, rfl | ⟨column, few, rfl | rfl⟩, mark, here, rfl⟩ := member
  · cases (show some minus = some mark from here); exact id
  · cases (Subtracting.top_cell few).symm.trans here; exact id
  · cases (Subtracting.bottom_cell few).symm.trans here; exact id

/-- A multiplication shows only digits, a cross and a line. -/
theorem multiplication_clean (problem : Multiplying.Problem) : ∀ item ∈ Multiplying.page problem, ¬ Added item.2 := by
  intro item member
  obtain ⟨place, _, here⟩ := List.mem_filterMap.mp member
  obtain ⟨mark, here, rfl⟩ := Option.map_eq_some_iff.mp here
  simp only [Multiplying.finished] at here
  repeat' split at here
  all_goals first | (cases here; exact id) | cases here

/-! Every problem still comes out right. -/

/-- The digits of the difference are in the answer row. -/
def subtracted (problem : Subtracting.Problem) (page : Page Mark) : Bool := (List.range (Subtracting.size problem)).all fun column =>
  page.at (Subtracting.site column 3) = some (digit (digitOf (problem.val.1 - problem.val.2) column))

theorem subtraction_right (problem : Subtracting.Problem) :
    EndsRight (steps Subtracting.inSteps ++ steps extra) (subtracted problem) (Subtracting.blanks problem).length ⟨Subtracting.page problem, []⟩ := by
  refine (right_more extra_looks (fun step member => (subtraction_other step (by simpa [steps] using member)).plain) ⟨subtraction_clean problem, by simp⟩ _ _).mpr ?_
  refine ends_of_over (Subtracting.all_fill problem).over_within fun _ reaches over => ?_
  have ends := (Subtracting.all_fill problem).ends reaches over
  simp only [subtracted, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  exact fun column few => Subtracting.answer_right problem few

section Multiplication

open Multiplying

/-- The digits of the product are in the answer row, without a 0 in front. -/
def multiplied (problem : Problem) (page : Page Mark) : Bool :=
  let answer := problem.1 * problem.2.val
  (List.range (size problem + 1)).all fun column => page.at (site column 5) =
    if column < size problem ∨ answer / 10 ^ column ≠ 0 then some (digit (answer / 10 ^ column % 10)) else none

theorem carry_is (problem : Problem) (count : Nat) : carryInto problem count = problem.1 % 10 ^ count * problem.2.val / 10 ^ count := by
  have small : value (answerDigits problem count) < 10 ^ count := by
    have := value_lt (digits := answerDigits problem count) (by intro digit member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact Nat.mod_lt _ (by decide))
    simpa [answerDigits] using this
  rw [← value_answer, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small, Nat.zero_add]

theorem digit_is (problem : Problem) (column : Nat) : columnSum problem column % 10 = problem.1 * problem.2.val / 10 ^ column % 10 := by
  have power : 0 < 10 ^ column := Nat.pow_pos (by decide)
  have whole : problem.1 * problem.2.val = problem.1 % 10 ^ column * problem.2.val + 10 ^ column * (problem.1 / 10 ^ column * problem.2.val) := by
    conv => lhs; rw [← Nat.mod_add_div problem.1 (10 ^ column)]
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [whole, Nat.add_mul_div_left _ _ power, ← carry_is, columnSum, digitOf, Nat.add_comm, Nat.add_mod, Nat.add_mod (carryInto _ _), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem multiplied_right {sums : Bool} {problem : Problem} {page : Page Mark} (ends : page.at = finished sums problem) :
    multiplied problem page = true := by
  simp only [multiplied, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  intro column few
  by_cases inside : column < size problem
  · rw [ite_eq_left (.inl inside), ← digit_is]
    exact (at_answer (by omega) (by omega)).trans (by rw [show (-1 - (-1 - (column : Int))).toNat = column by omega])
  · obtain rfl : column = size problem := by omega
    have over := carry_is problem (size problem)
    rw [show problem.1 % 10 ^ size problem = problem.1 from Nat.mod_eq_of_lt (lt_width problem.1)] at over
    have := carry_lt problem (size problem)
    have := (multiplier_bounds problem).2
    refine (at_last (by omega) (by omega)).trans ?_
    rw [← over, Nat.mod_eq_of_lt (by omega)]
    simp

theorem multiplication_right (problem : Problem) :
    EndsRight (steps inSteps ++ steps extra) (multiplied problem) (blanks true problem).length ⟨page problem, []⟩ := by
  refine (right_more extra_looks (fun step member => (multiplication_other step (by simpa [steps] using member)).plain) ⟨multiplication_clean problem, by simp⟩ _ _).mpr ?_
  exact ends_of_over (fills inSteps_enough problem).over_within fun _ reaches over => multiplied_right ((fills inSteps_enough problem).ends reaches over)

end Multiplication

/-- A mark that only comes with a subtraction or a multiplication. -/
def Foreign : Mark → Prop
  | digit _ | plus | carry _ | adding | both _ | asked _ => False
  | _ => True

instance : DecidablePred Foreign := fun mark => by cases mark <;> simp only [Foreign] <;> infer_instance

/-- Every rule for subtraction and for multiplication looks for such a mark. -/
theorem later_looks : ∀ step ∈ Subtracting.inSteps ++ Multiplying.inSteps, Looks Foreign step := by
  have checked : ∀ step ∈ Subtracting.inSteps ++ Multiplying.inSteps, ∃ look ∈ step.sees, (match look.2 with | some (.mark mark) => decide (Foreign mark) | _ => false) = true := by
    decide +kernel
  intro step member
  obtain ⟨look, seen, foreign⟩ := checked step member
  split at foreign
  · rename_i mark same; exact ⟨look, seen, mark, same, of_decide_eq_true foreign⟩
  · cases foreign

/-- The page of an addition, with the units first. -/
def addition (columns : List (Nat × Nat)) : Page Mark := ((0, 0), plus) ::
  (columns.mapIdx fun column (first, second) => [(Subtracting.site column 0, digit first), (Subtracting.site column 1, digit second)]).flatten

/-- After learning to subtract and to multiply, a learner gets an addition right exactly when they did before, whatever counts as right. -/
theorem additions_still (columns : List (Nat × Nat)) (right : Page Mark → Bool) (count : Nat) :
    EndsRight (steps extra ++ steps (Subtracting.inSteps ++ Multiplying.inSteps)) right count ⟨addition columns, []⟩ ↔ EndsRight (steps extra) right count ⟨addition columns, []⟩ := by
  have checked : ∀ step ∈ extra, (match step.does with | .write _ (.mark mark) => decide (¬ Foreign mark) | _ => false) = true := by decide +kernel
  refine right_more later_looks (fun step member mark writes => ?_) ⟨fun item member => ?_, by simp⟩ _ _
  · have := checked step (by simpa [steps] using member)
    rcases writes with ⟨_, does⟩ | does <;> rw [does] at this
    · exact of_decide_eq_true this
    · cases this
  · simp only [addition, List.mem_cons, List.mem_flatten, List.mem_mapIdx] at member
    rcases member with rfl | ⟨_, ⟨_, _, rfl⟩, inside⟩
    · exact id
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> exact id

/-- Digit sums that only look at the two digits, as in `ColumnAddition.lean`. -/
def loose : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second))] (0, 2) (both (first + second))

/-- With those, a learner who sees 8 − 3 can write 11 under it. -/
theorem loose_adds : ∃ move ∈ choices (steps (loose ++ Subtracting.inSteps)) ⟨Subtracting.page ⟨(8, 3), by decide⟩, []⟩,
    move.act = ⟨[], .written (-1, 2) (both 11)⟩ := by decide +kernel


end Ink.Together
