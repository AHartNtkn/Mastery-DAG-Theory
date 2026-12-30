import Together
import ColumnAddition
import Settling

/-! Column addition comes out right when a learner also knows how to subtract and to multiply, for numbers of any length. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Adding

open Decimal Columns Columns.Mark Together
open ColumnAddition (Problem size carryInto carry_le)

/-- What is on the finished page, column by column. Column 0 has the units. -/
def cell (problem : Problem) (column : Nat) (row : Int) : Option Mark :=
  if row = -1 then if column ≤ size problem then some (carry (carryInto problem.1 problem.2 column)) else none
  else if column < size problem then
    if row = -2 then some adding
    else if row = 0 then some (digit (digitOf problem.1 column))
    else if row = 1 then some (digit (digitOf problem.2 column))
    else if row = 2 then some (both (digitOf problem.1 column + digitOf problem.2 column))
    else if row = 3 then some (digit ((digitOf problem.1 column + digitOf problem.2 column + carryInto problem.1 problem.2 column) % 10))
    else none
  else if column = size problem ∧ row = 3 ∧ carryInto problem.1 problem.2 column = 1 then some (digit 1)
  else none

def finished (problem : Problem) (place : Site) : Option Mark :=
  if 0 ≤ place.1 then if place = (0, 0) then some plus else none else cell problem (-1 - place.1).toNat place.2

def Given (problem : Problem) (place : Site) : Prop := place = (0, 0) ∨ (place.1 < 0 ∧ (-1 - place.1).toNat < size problem ∧ (place.2 = 0 ∨ place.2 = 1))

instance (problem : Problem) : DecidablePred (Given problem) := fun _ => by unfold Given; infer_instance

/-- The plus sign and the two rows of digits. -/
def page (problem : Problem) : Page Mark := (ColumnAddition.givenSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

theorem given_at (problem : Problem) (place : Site) : (page problem).at place = if Given problem place then finished problem place else none := by
  obtain ⟨x, y⟩ := place
  rw [page, Page.at_built]; simp only [ColumnAddition.mem_given, Given, Prod.mk.injEq]

/-- An order in which the places can be filled. -/
def rank (place : Site) : Nat := 10 * (-1 - place.1).toNat + if place.2 < 0 then 0 else if place.2 = 2 then 1 else 2

theorem size_pos (problem : Problem) : 0 < size problem := Nat.lt_of_lt_of_le (width_pos problem.1) (Nat.le_max_left _ _)

theorem mem_columns {step : Step Mark} : step ∈ sums ++ columns ↔
    (∃ first < 10, ∃ second < 10, step = see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -2), some adding)] (0, 2) (both (first + second))) ∨
    step = see [((0, 0), some plus)] (-1, -2) adding ∨ step = see [((0, 0), some plus)] (-1, -1) (carry 0) ∨
    step = see [((0, -1), some (carry 1)), ((0, 0), none), ((1, -2), some adding)] (0, 3) (digit 1) ∨
    (∃ value < 10, step = see [((0, 0), some adding), ((-1, 2), some (digit value))] (-1, 0) adding) ∨
    ∃ value < 19, ∃ carried < 2, step = see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (0, 3) (digit ((value + carried) % 10)) ∨
      step = see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (-1, -1) (carry ((value + carried) / 10)) := by
  simp [sums, columns, List.mem_flatMap, List.mem_map, eq_comm]

section Finished

variable {problem : Problem} {x y : Int}

theorem of_plus (here : finished problem (x, y) = some plus) : x = 0 ∧ y = 0 := by unfold finished cell at here; grind (splits := 14)
theorem of_adding (here : finished problem (x, y) = some adding) : x < 0 ∧ y = -2 ∧ (-1 - x).toNat < size problem := by unfold finished cell at here; grind (splits := 14)
theorem of_both {value : Nat} (here : finished problem (x, y) = some (both value)) :
    x < 0 ∧ y = 2 ∧ (-1 - x).toNat < size problem ∧ value = digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat := by
  unfold finished cell at here; grind (splits := 14)
theorem of_carry {value : Nat} (here : finished problem (x, y) = some (carry value)) :
    x < 0 ∧ y = -1 ∧ (-1 - x).toNat ≤ size problem ∧ value = carryInto problem.1 problem.2 (-1 - x).toNat := by
  unfold finished cell at here; grind (splits := 14)

end Finished

theorem fills (problem : Problem) : Fills (sums ++ columns) (page problem) (finished problem) (InvImage (· < ·) rank) where
  order := InvImage.wf _ Nat.lt_wfRel.wf
  seeing step member := by
    rcases mem_columns.mp member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, _, _, rfl⟩
  start place mark here := by rw [given_at] at here; split at here; exact here; cases here
  finite := by
    refine ⟨(0, 0) :: (List.range (size problem + 1)).flatMap fun column : Nat => [-2, -1, 0, 1, 2, 3].map fun row => (-1 - (column : Int), row), ?_⟩
    rintro ⟨x, y⟩ there
    simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, List.not_mem_nil, or_false]
    by_cases left : 0 ≤ x
    · unfold finished at there; grind
    · refine .inr ⟨(-1 - x).toNat, ?_, y, ?_, by omega, rfl⟩ <;> · unfold finished cell at there; grind
  belongs sees target mark member place := by
    obtain ⟨x, y⟩ := place
    have some_ := size_pos problem
    rcases mem_columns.mp member with ⟨_, _, _, _, same⟩ | same | same | same | ⟨_, _, same⟩ | ⟨_, _, _, _, same | same⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;> clear same member <;>
      simp [shift, given_at, Given, or_imp, forall_and]
    · intro one two over _ _ _
      obtain ⟨left, row, few⟩ := of_adding over
      obtain rfl : y = 0 := by omega
      unfold finished cell at *; grind
    · intro sign _ _ _
      obtain ⟨rfl, rfl⟩ := of_plus sign
      simp [finished, cell, some_]
    · intro sign _ _ _
      obtain ⟨rfl, rfl⟩ := of_plus sign
      simp [finished, cell, carryInto]
    · refine ⟨?_, ?_⟩ <;> intro over _ _ blank _ _ _ _ <;> obtain ⟨left, row, few, held⟩ := of_carry over <;> obtain rfl : y = 0 := by omega
      all_goals unfold finished cell at *; grind
    · intro over next _ _ _
      obtain ⟨left, rfl, few⟩ := of_adding over
      unfold finished cell at *; grind
    · intro under over _ _ _
      obtain ⟨left, row, few, rfl⟩ := of_both under
      obtain ⟨_, _, _, rfl⟩ := of_carry over
      obtain rfl : y = 0 := by omega
      unfold finished cell; grind
    · intro under over _ _ _
      obtain ⟨left, row, few, rfl⟩ := of_both under
      obtain ⟨_, _, _, rfl⟩ := of_carry over
      obtain rfl : y = 0 := by omega
      have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
      simp only [finished, cell, next, carryInto]; grind
  cue place there blank := by
    obtain ⟨x, y⟩ := place
    have use : ∀ {sees target mark}, see sees target mark ∈ sums ++ columns → ∀ from_, shift from_ target = (x, y) →
        (∀ look ∈ sees, finished problem (shift from_ look.1) = look.2 ∧
          (look.2 = none ∨ (page problem).at (shift from_ look.1) ≠ none ∨ InvImage (· < ·) rank (shift from_ look.1) (x, y))) →
        ∃ sees target mark place, see sees target mark ∈ sums ++ columns ∧ shift place target = (x, y) ∧ ∀ look ∈ sees, finished problem (shift place look.1) = look.2 ∧
          (look.2 = none ∨ (page problem).at (shift place look.1) ≠ none ∨ InvImage (· < ·) rank (shift place look.1) (x, y)) :=
      fun member from_ here cue => ⟨_, _, _, from_, member, here, cue⟩
    have one := digit_lt problem.1
    have two := digit_lt problem.2
    have carried := carry_le problem.1 problem.2
    have : x < 0 ∧ ((y = -1 ∧ (-1 - x).toNat ≤ size problem) ∨ ((y = -2 ∨ y = 2 ∨ y = 3) ∧ (-1 - x).toNat < size problem) ∨
        (y = 3 ∧ (-1 - x).toNat = size problem ∧ carryInto problem.1 problem.2 (size problem) = 1)) := by
      rw [given_at] at blank; unfold Given finished cell at blank; unfold finished cell at there; grind
    obtain ⟨left, due⟩ := this
    obtain ⟨column, rfl⟩ : ∃ column : Nat, x = -1 - column := ⟨(-1 - x).toNat, by omega⟩
    have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
    rw [back] at due
    have next : ∀ column : Nat, (-1 - ((column : Int) + 1)) = -1 - column + -1 := by omega
    rcases due with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩ | ⟨rfl, rfl, last⟩
    · cases column with
      | zero => exact use (mem_columns.mpr (.inr (.inr (.inl rfl)))) (0, 0) rfl (by simp [finished, shift, given_at, Given])
      | succ column =>
        refine use (mem_columns.mpr (.inr (.inr (.inr (.inr (.inr
          ⟨digitOf problem.1 column + digitOf problem.2 column, ?_, carryInto problem.1 problem.2 column, ?_, .inr rfl⟩)))))) (-1 - column, 0) ?_ ?_
        · have := one column; have := two column; omega
        · have := carried column; omega
        · simp [shift]; omega
        · simp [shift, finished, cell, InvImage, rank, back]; grind
    · cases column with
      | zero => exact use (mem_columns.mpr (.inr (.inl rfl))) (0, 0) rfl (by simp [finished, shift, given_at, Given])
      | succ column =>
        refine use (mem_columns.mpr (.inr (.inr (.inr (.inr (.inl ⟨digitOf problem.1 (column + 1), one _, rfl⟩)))))) (-1 - column, -2) ?_ ?_
        · simp [shift]; omega
        · simp [shift, finished, cell, InvImage, rank, given_at, Given]; grind
    · refine use (mem_columns.mpr (.inl ⟨_, one column, _, two column, rfl⟩)) (-1 - column, 0) (by simp [shift]) ?_
      simp [shift, finished, cell, InvImage, rank, given_at, Given]; grind
    · refine use (mem_columns.mpr (.inr (.inr (.inr (.inr (.inr
        ⟨digitOf problem.1 column + digitOf problem.2 column, ?_, carryInto problem.1 problem.2 column, ?_, .inl rfl⟩)))))) (-1 - column, 0) (by simp [shift]) ?_
      · have := one column; have := two column; omega
      · have := carried column; omega
      · simp [shift, finished, cell, InvImage, rank]; grind
    · refine use (mem_columns.mpr (.inr (.inr (.inr (.inl rfl))))) (-1 - size problem, 0) (by simp [shift]) ?_
      have := size_pos problem
      simp [shift, finished, cell, InvImage, rank]; grind

/-! With everything known. -/

/-- A mark that never comes up in an addition. -/
def NotAdding : Mark → Prop
  | digit _ | plus | carry _ | adding | both _ => False
  | _ => True

instance : DecidablePred NotAdding := fun mark => by cases mark <;> simp only [NotAdding] <;> infer_instance

/-- Every other rule looks for such a mark. -/
theorem others_look : ∀ step ∈ places ++ Subtracting.inSteps ++ Multiplying.inSteps, Looks NotAdding step := looks_of (by decide +kernel)

theorem adding_only (problem : Problem) (place : Site) (mark : Mark) (here : finished problem place = some mark) : ¬ NotAdding mark := by
  unfold finished cell at here
  repeat' split at here
  all_goals first | (cases here; exact id) | cases here

/-- The digits of the sum are in the answer row, without a 0 in front. -/
def added (problem : Problem) (page : Page Mark) : Bool := (List.range (size problem + 1)).all fun column =>
  page.at (Subtracting.site column 3) =
    if column < size problem ∨ (problem.1 + problem.2) / 10 ^ column ≠ 0 then some (digit (digitOf (problem.1 + problem.2) column)) else none

theorem carry_is (problem : Problem) (count : Nat) : carryInto problem.1 problem.2 count = (problem.1 % 10 ^ count + problem.2 % 10 ^ count) / 10 ^ count := by
  have small : value (ColumnAddition.answerDigits problem count) < 10 ^ count := by
    have := value_lt (digits := ColumnAddition.answerDigits problem count) (by intro digit member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact Nat.mod_lt _ (by decide))
    simpa [ColumnAddition.answerDigits] using this
  rw [← ColumnAddition.value_answer, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small, Nat.zero_add]

theorem digit_is (problem : Problem) (column : Nat) :
    (digitOf problem.1 column + digitOf problem.2 column + carryInto problem.1 problem.2 column) % 10 = digitOf (problem.1 + problem.2) column := by
  have power : 0 < 10 ^ column := Nat.pow_pos (by decide)
  have whole : problem.1 + problem.2 = problem.1 % 10 ^ column + problem.2 % 10 ^ column + 10 ^ column * (problem.1 / 10 ^ column + problem.2 / 10 ^ column) := by
    have := Nat.mod_add_div problem.1 (10 ^ column)
    have := Nat.mod_add_div problem.2 (10 ^ column)
    rw [Nat.mul_add]; omega
  conv => rhs; rw [digitOf, whole, Nat.add_mul_div_left _ _ power, ← carry_is]
  simp only [digitOf]; omega

theorem added_right {problem : Problem} {page : Page Mark} (ends : page.at = finished problem) : added problem page := by
  simp only [added, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  intro column few
  have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
  have left : ¬ 0 ≤ -1 - (column : Int) := by omega
  by_cases inside : column < size problem
  · simp only [finished, Subtracting.site, ite_eq_right left, back]
    simp [cell, inside, digit_is]
  · obtain rfl : column = size problem := by omega
    have over := carry_is problem (size problem)
    have grows : ∀ number, width number ≤ size problem → number % 10 ^ size problem = number := fun number small =>
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (by decide) small))
    rw [grows _ (Nat.le_max_left _ _), grows _ (Nat.le_max_right _ _)] at over
    have := carry_le problem.1 problem.2 (size problem)
    simp only [finished, Subtracting.site, cell, back, left, digitOf, ← over]
    grind

/-- A learner who can add, subtract and multiply gets every addition right. -/
theorem addition_right (problem : Problem) :
    ∃ count, EndsRight (steps (sums ++ columns ++ (places ++ Subtracting.inSteps ++ Multiplying.inSteps))) (added problem) count ⟨page problem, []⟩ :=
  ((fills problem).settles.more fun step member => (others_look step member).fits (adding_only problem)).ends fun _ => added_right

end Ink.Adding
