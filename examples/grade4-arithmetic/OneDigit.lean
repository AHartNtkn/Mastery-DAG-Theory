import Together
import Settling

/-! Multiplying by one digit, written in the same columns as an addition or a subtraction.

The digit goes under the units, with zeros in front, and the answer goes in the same row as the answer of an addition. So a multiplication can be a step in a longer calculation in the same way.
The method is that of `Multiplying.short`: the learner recalls the product, adds the carry, and writes the last digit and the next carry at once. Here the digit can also be 0 or 1. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.OneDigit

open Decimal Columns Columns.Mark Together

/-! The rules. -/

/-- See 7 in a column that is to be multiplied by 8, and recall 56. -/
def timesTables : List (Step Mark) := (List.range 10).flatMap fun value => (List.range 10).map fun multiplier =>
  see [((0, 0), some (digit value)), ((0, -2), some (times multiplier))] (0, 2) (product (value * multiplier))

/-- The products, with every carry that can come with them. A carry is always smaller than the multiplier. -/
def withCarry : List (Nat × Nat) := (List.range 82).flatMap fun value => (List.range 9).filterMap fun over =>
  if (List.range 10).any fun multiplier => (List.range 10).any fun first => first * multiplier = value ∧ (over < multiplier ∨ over = 0) then some (value, over) else none

/-- See the cross, and note over each digit what it is multiplied by. Then add the carry in each column, from the right. -/
def columns : List (Step Mark) :=
  see [((0, 0), some cross)] (-1, -1) (carry 0) ::
  (List.range 10).map (fun multiplier => see [((0, 0), some cross), ((-1, 1), some (digit multiplier))] (-1, -2) (times multiplier)) ++
  ((List.range 10).flatMap fun multiplier => (List.range 10).map fun value => see [((0, 0), some (times multiplier)), ((-1, 2), some (digit value))] (-1, 0) (times multiplier)) ++
  withCarry.flatMap fun (value, over) => [see [((0, 0), some (product value)), ((0, -3), some (carry over))] (0, 1) (digit ((value + over) % 10)),
    see [((0, 0), some (product value)), ((0, -3), some (carry over))] (-1, -3) (carry ((value + over) / 10))]

def all : List (Step Mark) := timesTables ++ columns

/-! The page. -/

/-- There is room for the answer. -/
structure Problem where
  first : Nat
  second : Nat
  places : Nat
  one : second < 10
  some_ : 0 < places
  small : first < 10 ^ places
  fits : first * second < 10 ^ places

def carryInto (problem : Problem) : Nat → Nat
  | 0 => 0
  | place + 1 => (digitOf problem.first place * problem.second + carryInto problem place) / 10

def cell (problem : Problem) (column : Nat) (row : Int) : Option Mark :=
  if row = -1 then if column ≤ problem.places then some (carry (carryInto problem column)) else none
  else if column < problem.places then
    if row = -2 then some (times problem.second)
    else if row = 0 then some (digit (digitOf problem.first column))
    else if row = 1 then some (digit (digitOf problem.second column))
    else if row = 2 then some (product (digitOf problem.first column * problem.second))
    else if row = 3 then some (digit ((digitOf problem.first column * problem.second + carryInto problem column) % 10))
    else none
  else none

def finished (problem : Problem) (place : Site) : Option Mark :=
  if 0 ≤ place.1 then if place = (0, 0) then some cross else none else cell problem (-1 - place.1).toNat place.2

def Given (problem : Problem) (place : Site) : Prop := place = (0, 0) ∨ (place.1 < 0 ∧ (-1 - place.1).toNat < problem.places ∧ (place.2 = 0 ∨ place.2 = 1))

instance (problem : Problem) : DecidablePred (Given problem) := fun _ => by unfold Given; infer_instance

def givenSites (problem : Problem) : List Site := (0, 0) :: (List.range problem.places).flatMap fun column : Nat => [(-1 - (column : Int), 0), (-1 - (column : Int), 1)]

/-- The cross and the two rows of digits. -/
def page (problem : Problem) : Page Mark := (givenSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

theorem mem_given {problem : Problem} {place : Site} : place ∈ givenSites problem ↔ Given problem place := by
  obtain ⟨x, y⟩ := place
  simp only [givenSites, Given, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (same | ⟨column, few, same | same⟩)
    · exact .inl same
    · exact .inr ⟨by omega, by omega, .inl same.2⟩
    · exact .inr ⟨by omega, by omega, .inr same.2⟩
  · rintro (same | ⟨left, few, same⟩)
    · exact .inl same
    · exact .inr ⟨(-1 - x).toNat, few, by omega⟩

theorem given_at (problem : Problem) (place : Site) : (page problem).at place = if Given problem place then finished problem place else none := by
  rw [page, Page.at_built]; simp only [mem_given]

def rank (place : Site) : Nat := 10 * (-1 - place.1).toNat + if place.2 < 0 then 0 else if place.2 = 2 then 1 else 2

theorem carry_le (problem : Problem) (column : Nat) : carryInto problem column < problem.second ∨ carryInto problem column = 0 := by
  induction column with
  | zero => exact .inr rfl
  | succ column ih =>
    have := digit_lt problem.first column
    have most : digitOf problem.first column * problem.second ≤ 9 * problem.second := Nat.mul_le_mul_right _ (by omega)
    simp only [carryInto]; omega

theorem withCarry_mem (multiplier : Nat) (one : multiplier < 10) (value : Nat) (two : value < 10) (over : Nat) (few : over < 9) (less : over < multiplier ∨ over = 0) :
    (value * multiplier, over) ∈ withCarry := by
  have all : ∀ multiplier ∈ List.range 10, ∀ value ∈ List.range 10, ∀ over ∈ List.range 9, (over < multiplier ∨ over = 0) → (value * multiplier, over) ∈ withCarry := by decide +kernel
  exact all _ (List.mem_range.mpr one) _ (List.mem_range.mpr two) _ (List.mem_range.mpr few) less

theorem mem_all {step : Step Mark} : step ∈ all ↔
    (∃ value < 10, ∃ multiplier < 10, step = see [((0, 0), some (digit value)), ((0, -2), some (times multiplier))] (0, 2) (product (value * multiplier))) ∨
    step = see [((0, 0), some cross)] (-1, -1) (carry 0) ∨
    (∃ multiplier < 10, step = see [((0, 0), some cross), ((-1, 1), some (digit multiplier))] (-1, -2) (times multiplier)) ∨
    (∃ multiplier < 10, ∃ value < 10, step = see [((0, 0), some (times multiplier)), ((-1, 2), some (digit value))] (-1, 0) (times multiplier)) ∨
    ∃ value over, (value, over) ∈ withCarry ∧ (step = see [((0, 0), some (product value)), ((0, -3), some (carry over))] (0, 1) (digit ((value + over) % 10)) ∨
      step = see [((0, 0), some (product value)), ((0, -3), some (carry over))] (-1, -3) (carry ((value + over) / 10))) := by
  simp [all, timesTables, columns, List.mem_flatMap, List.mem_map, eq_comm]

section Finished

variable {problem : Problem} {x y : Int}

theorem of_cross (here : finished problem (x, y) = some cross) : x = 0 ∧ y = 0 := by unfold finished cell at here; grind (splits := 14)
theorem of_times {value : Nat} (here : finished problem (x, y) = some (times value)) : x < 0 ∧ y = -2 ∧ (-1 - x).toNat < problem.places ∧ value = problem.second := by
  unfold finished cell at here; grind (splits := 14)
theorem of_product {value : Nat} (here : finished problem (x, y) = some (product value)) :
    x < 0 ∧ y = 2 ∧ (-1 - x).toNat < problem.places ∧ value = digitOf problem.first (-1 - x).toNat * problem.second := by
  unfold finished cell at here; grind (splits := 14)
theorem of_carry {value : Nat} (here : finished problem (x, y) = some (carry value)) : x < 0 ∧ y = -1 ∧ (-1 - x).toNat ≤ problem.places ∧ value = carryInto problem (-1 - x).toNat := by
  unfold finished cell at here; grind (splits := 14)

end Finished

theorem settles (problem : Problem) : Settles all (page problem) (finished problem) fun _ _ => False := by
  have some_ := problem.some_
  have units : digitOf problem.second 0 = problem.second := by simp [digitOf, Nat.mod_eq_of_lt problem.one]
  refine .of_rank rank (fun place mark here => ?start) ?finite (fun step member => ?seeing) (fun sees target mark member => .of_final fun place => ?belongs)
    fun place there blank => ?cue
  case seeing =>
    rcases mem_all.mp member with ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, rfl, _, .head _⟩
  case start => rw [given_at] at here; split at here; exact here; cases here
  case finite =>
    refine ⟨(0, 0) :: (List.range (problem.places + 1)).flatMap fun column : Nat => [-2, -1, 0, 1, 2, 3].map fun row => (-1 - (column : Int), row), ?_⟩
    rintro ⟨x, y⟩ there
    simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, List.not_mem_nil, or_false]
    by_cases left : 0 ≤ x
    · unfold finished at there; grind
    · refine .inr ⟨(-1 - x).toNat, ?_, y, ?_, by omega, rfl⟩ <;> · unfold finished cell at there; grind
  case belongs =>
    obtain ⟨x, y⟩ := place
    rcases mem_all.mp member with ⟨_, _, _, _, same⟩ | same | ⟨_, _, same⟩ | ⟨_, _, _, _, same⟩ | ⟨_, _, _, same | same⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;> clear same member <;>
      simp [shift, given_at, Given, or_imp, forall_and]
    · intro one over _ _ _
      obtain ⟨left, row, few, rfl⟩ := of_times over
      obtain rfl : y = 0 := by omega
      unfold finished cell at *; grind
    · intro sign _ _ _
      obtain ⟨rfl, rfl⟩ := of_cross sign
      simp [finished, cell, carryInto]
    · intro sign next _ _ _
      obtain ⟨rfl, rfl⟩ := of_cross sign
      simp [finished, cell, some_, units] at next ⊢; exact next
    · intro over next _ _ _
      obtain ⟨left, rfl, few, rfl⟩ := of_times over
      unfold finished cell at *; grind
    · intro under over _ _ _
      obtain ⟨left, row, few, rfl⟩ := of_product under
      obtain ⟨_, _, _, rfl⟩ := of_carry over
      obtain rfl : y = 2 := by omega
      unfold finished cell; grind
    · intro under over _ _ _
      obtain ⟨left, row, few, rfl⟩ := of_product under
      obtain ⟨_, _, _, rfl⟩ := of_carry over
      obtain rfl : y = 2 := by omega
      have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
      simp only [finished, cell, next, carryInto]; grind
  case cue =>
    obtain ⟨x, y⟩ := place
    have use : ∀ {sees target mark}, see sees target mark ∈ all → ∀ from_, shift from_ target = (x, y) →
        (∀ look ∈ sees, finished problem (shift from_ look.1) = look.2 ∧
          (look.2 = none ∨ (page problem).at (shift from_ look.1) ≠ none ∨ rank (shift from_ look.1) < rank (x, y))) →
        ∃ sees target mark place, see sees target mark ∈ all ∧ shift place target = (x, y) ∧ ∀ look ∈ sees, finished problem (shift place look.1) = look.2 ∧
          (look.2 = none ∨ (page problem).at (shift place look.1) ≠ none ∨ rank (shift place look.1) < rank (x, y)) :=
      fun member from_ here cue => ⟨_, _, _, from_, member, here, cue⟩
    have one := digit_lt problem.first
    have carried : ∀ column, (digitOf problem.first column * problem.second, carryInto problem column) ∈ withCarry := fun column =>
      withCarry_mem _ problem.one _ (one column) _ (by have := carry_le problem column; have := problem.one; omega) (carry_le problem column)
    have : x < 0 ∧ ((y = -1 ∧ (-1 - x).toNat ≤ problem.places) ∨ ((y = -2 ∨ y = 2 ∨ y = 3) ∧ (-1 - x).toNat < problem.places)) := by
      rw [given_at] at blank; unfold Given finished cell at blank; unfold finished cell at there; grind
    obtain ⟨left, due⟩ := this
    obtain ⟨column, rfl⟩ : ∃ column : Nat, x = -1 - column := ⟨(-1 - x).toNat, by omega⟩
    have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
    rw [back] at due
    rcases due with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
    · cases column with
      | zero => exact use (mem_all.mpr (.inr (.inl rfl))) (0, 0) rfl (by simp [finished, shift, given_at, Given])
      | succ column =>
        refine use (mem_all.mpr (.inr (.inr (.inr (.inr ⟨_, _, carried column, .inr rfl⟩))))) (-1 - column, 2) ?_ ?_
        · simp [shift]; omega
        · simp [shift, finished, cell, rank, back]; grind
    · cases column with
      | zero =>
        refine use (mem_all.mpr (.inr (.inr (.inl ⟨_, problem.one, rfl⟩)))) (0, 0) rfl ?_
        simp [finished, cell, shift, given_at, Given, some_, units]
      | succ column =>
        refine use (mem_all.mpr (.inr (.inr (.inr (.inl ⟨_, problem.one, digitOf problem.first (column + 1), one _, rfl⟩))))) (-1 - column, -2) ?_ ?_
        · simp [shift]; omega
        · simp [shift, finished, cell, rank, given_at, Given]; grind
    · refine use (mem_all.mpr (.inl ⟨_, one column, _, problem.one, rfl⟩)) (-1 - column, 0) (by simp [shift]) ?_
      simp [shift, finished, cell, rank, given_at, Given]; grind
    · refine use (mem_all.mpr (.inr (.inr (.inr (.inr ⟨_, _, carried column, .inl rfl⟩))))) (-1 - column, 2) (by simp [shift]) ?_
      simp [shift, finished, cell, rank]; grind

theorem carry_is (problem : Problem) (count : Nat) : carryInto problem count = problem.first % 10 ^ count * problem.second / 10 ^ count := by
  induction count with
  | zero => simp [carryInto, Nat.mod_one]
  | succ count ih =>
    have power : 0 < 10 ^ count := Nat.pow_pos (by decide)
    rw [carryInto, ih, Nat.pow_succ, Nat.mod_mul, ← digitOf, Nat.add_mul, Nat.mul_assoc, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ power, Nat.add_comm]

theorem digit_is (problem : Problem) (column : Nat) :
    (digitOf problem.first column * problem.second + carryInto problem column) % 10 = digitOf (problem.first * problem.second) column := by
  have power : 0 < 10 ^ column := Nat.pow_pos (by decide)
  have whole : problem.first * problem.second = problem.first % 10 ^ column * problem.second + 10 ^ column * (problem.first / 10 ^ column * problem.second) := by
    have := Nat.mod_add_div problem.first (10 ^ column)
    conv => lhs; rw [← this]
    rw [Nat.add_mul, Nat.mul_assoc]
  conv => rhs; rw [digitOf, whole, Nat.add_mul_div_left _ _ power, ← carry_is]
  simp only [digitOf]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.add_comm]

/-- A mark that never comes up in such a multiplication. -/
def Strange : Mark → Prop
  | digit _ | cross | carry _ | times _ | product _ => False
  | _ => True

instance : DecidablePred Strange := fun mark => by cases mark <;> simp only [Strange] <;> infer_instance

theorem only (problem : Problem) (place : Site) (mark : Mark) (here : finished problem place = some mark) : ¬ Strange mark := by
  unfold finished cell at here
  repeat' split at here
  all_goals first | (cases here; exact id) | cases here

end Ink.OneDigit
