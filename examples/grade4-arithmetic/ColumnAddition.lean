import Decimal
import Paper

/-! Column addition, for numbers of any length.

The sum of two digits is written as one mark, such as a small 15 under the column. A carry is a mark over the column. The digits
of the problem are in rows 0 and 1, and the answer goes in row 3. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ink.ColumnAddition

open Decimal

inductive Mark where
  | plus
  | digit (value : Nat)
  | sum (value : Nat)
  | carry (value : Nat)
deriving DecidableEq

open Mark

/-- 7 over 8 gives 15, and so on for every two digits. -/
def digitSums : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))

def writeDigit (value carried : Nat) : Step Mark :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (0, 3) (digit ((value + carried) % 10))

def writeCarry (value carried : Nat) : Step Mark :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (-1, -1) (carry ((value + carried) / 10))

def firstCarry : Step Mark := see [((0, 0), plus)] (-1, -1) (carry 0)

def lastCarry : Step Mark := see [((0, -1), carry 1), ((0, 0), none)] (0, 3) (digit 1)

def columns : List (Step Mark) :=
  [firstCarry, lastCarry] ++ (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [writeDigit value carried, writeCarry value carried]

/-- All the steps for column addition. -/
def addition : List (Step Mark) := digitSums ++ columns

/-! The finished page. -/

def carryInto (first second : Nat) : Nat → Nat
  | 0 => 0
  | place + 1 => (digitOf first place + digitOf second place + carryInto first second place) / 10

theorem carry_le (first second place : Nat) : carryInto first second place ≤ 1 := by
  induction place with
  | zero => simp [carryInto]
  | succ place ih => simp only [carryInto, digitOf]; omega

abbrev Problem := Nat × Nat

def size (problem : Problem) : Nat := max (width problem.1) (width problem.2)

/-- Column 0 is the units column, just left of the plus sign. -/
def site (column : Nat) (row : Int) : Site := (-1 - column, row)

def finished (problem : Problem) (place : Site) : Option Mark :=
  let column := (-1 - place.1).toNat
  if place = (0, 0) then some plus
  else if 0 ≤ place.1 then none
  else if place.2 = -1 then if column ≤ size problem then some (carry (carryInto problem.1 problem.2 column)) else none
  else if column < size problem then
    if place.2 = 0 then some (digit (digitOf problem.1 column))
    else if place.2 = 1 then some (digit (digitOf problem.2 column))
    else if place.2 = 2 then some (sum (digitOf problem.1 column + digitOf problem.2 column))
    else if place.2 = 3 then
      some (digit ((digitOf problem.1 column + digitOf problem.2 column + carryInto problem.1 problem.2 column) % 10))
    else none
  else if column = size problem ∧ place.2 = 3 ∧ carryInto problem.1 problem.2 column = 1 then some (digit 1)
  else none

/-- The problem as shown: the plus sign and the two rows of digits. -/
def givenSites (problem : Problem) : List Site :=
  (0, 0) :: (List.range (size problem)).flatMap fun column => [site column 0, site column 1]

def page (problem : Problem) : Page Mark :=
  (givenSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

/-- The places that are left to fill. -/
def blanks (problem : Problem) : List Site :=
  (List.range (size problem + 1)).map (site · (-1)) ++ (List.range (size problem)).map (site · 2) ++
    (List.range (size problem)).map (site · 3) ++
    if carryInto problem.1 problem.2 (size problem) = 1 then [site (size problem) 3] else []

theorem mem_given {problem : Problem} {x y : Int} : (x, y) ∈ givenSites problem ↔
    (x = 0 ∧ y = 0) ∨ (x < 0 ∧ (-1 - x).toNat < size problem ∧ (y = 0 ∨ y = 1)) := by
  simp only [givenSites, List.mem_cons, List.mem_flatMap, List.mem_range, site, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (first | ⟨column, small, first | first⟩)
    · exact .inl first
    all_goals exact .inr ⟨by omega, by omega, by omega⟩
  · rintro (first | ⟨left, small, row⟩)
    · exact .inl first
    · exact .inr ⟨(-1 - x).toNat, small, by omega⟩

theorem given_at {problem : Problem} (x y : Int) : (page problem).at (x, y) =
    if (x = 0 ∧ y = 0) ∨ (x < 0 ∧ (-1 - x).toNat < size problem ∧ (y = 0 ∨ y = 1)) then finished problem (x, y) else none := by
  rw [page, Page.at_built]; simp only [mem_given]

theorem mem_blanks {problem : Problem} {x y : Int} : (x, y) ∈ blanks problem ↔
    x < 0 ∧ ((y = -1 ∧ (-1 - x).toNat ≤ size problem) ∨ ((y = 2 ∨ y = 3) ∧ (-1 - x).toNat < size problem) ∨
      (y = 3 ∧ (-1 - x).toNat = size problem ∧ carryInto problem.1 problem.2 (size problem) = 1)) := by
  simp only [blanks, List.mem_append, List.mem_map, List.mem_range, site, Prod.mk.injEq]
  constructor
  · rintro (((⟨column, small, left, rfl⟩ | ⟨column, small, left, rfl⟩) | ⟨column, small, left, rfl⟩) | last)
    · exact ⟨by omega, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨by omega, .inr (.inl ⟨.inl rfl, by omega⟩)⟩
    · exact ⟨by omega, .inr (.inl ⟨.inr rfl, by omega⟩)⟩
    · split at last
      · simp only [List.mem_singleton, Prod.mk.injEq] at last
        exact ⟨by omega, .inr (.inr ⟨last.2, by omega, by assumption⟩)⟩
      · simp at last
  · rintro ⟨left, ⟨rfl, small⟩ | ⟨rfl | rfl, small⟩ | ⟨rfl, small, carried⟩⟩
    · exact .inl (.inl (.inl ⟨(-1 - x).toNat, by omega, by omega, rfl⟩))
    · exact .inl (.inl (.inr ⟨(-1 - x).toNat, by omega, by omega, rfl⟩))
    · exact .inl (.inr ⟨(-1 - x).toNat, by omega, by omega, rfl⟩)
    · right; rw [ite_eq_left carried]; simp; omega

theorem blanks_length (problem : Problem) :
    (blanks problem).length = 3 * size problem + 1 + carryInto problem.1 problem.2 (size problem) := by
  have := carry_le problem.1 problem.2 (size problem)
  simp only [blanks, List.length_append, List.length_map, List.length_range]
  split <;> simp <;> omega

theorem blanks_nodup (problem : Problem) : (blanks problem).Nodup := by
  have row : ∀ count y, ((List.range count).map (site · y)).Nodup := fun count y =>
    List.Pairwise.map _ (fun _ _ different same => different (by simp [site] at same; omega)) List.nodup_range
  simp only [blanks, List.nodup_append]
  refine ⟨⟨⟨row _ _, row _ _, ?_⟩, row _ _, ?_⟩, by split <;> simp, ?_⟩
  · intro one first other second; simp [site] at first second
    obtain ⟨_, _, rfl⟩ := first; obtain ⟨_, _, rfl⟩ := second; simp
  · intro one first other second; simp [site] at first second
    obtain ⟨_, _, rfl⟩ := second
    rcases first with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · intro one first other second
    split at second <;> simp at second
    subst second
    simp only [List.mem_append, List.mem_map, List.mem_range, site] at first
    rintro rfl
    simp only [site, Prod.mk.injEq] at first
    rcases first with (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _, _, _⟩ <;> omega

/-! What is where on the finished page. -/

section Finished

variable {problem : Problem} {x y : Int}

theorem of_plus (here : finished problem (x, y) = some plus) : x = 0 ∧ y = 0 := by
  unfold finished at here; grind (splits := 14)

theorem of_sum {value : Nat} (here : finished problem (x, y) = some (sum value)) :
    x < 0 ∧ y = 2 ∧ (-1 - x).toNat < size problem ∧
      value = digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat := by
  unfold finished at here; grind (splits := 14)

theorem of_carry {value : Nat} (here : finished problem (x, y) = some (carry value)) :
    x < 0 ∧ y = -1 ∧ (-1 - x).toNat ≤ size problem ∧ value = carryInto problem.1 problem.2 (-1 - x).toNat := by
  unfold finished at here; grind (splits := 14)

theorem of_digit {value : Nat} (here : finished problem (x, y) = some (digit value)) :
    x < 0 ∧ (((-1 - x).toNat < size problem ∧ ((y = 0 ∧ value = digitOf problem.1 (-1 - x).toNat) ∨
      (y = 1 ∧ value = digitOf problem.2 (-1 - x).toNat) ∨ y = 3)) ∨ y = 3) := by
  unfold finished at here; grind (splits := 14)

theorem at_plus : finished problem (0, 0) = some plus := rfl

theorem at_carry (left : x < 0) (small : (-1 - x).toNat ≤ size problem) :
    finished problem (x, -1) = some (carry (carryInto problem.1 problem.2 (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_first (left : x < 0) (small : (-1 - x).toNat < size problem) :
    finished problem (x, 0) = some (digit (digitOf problem.1 (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_second (left : x < 0) (small : (-1 - x).toNat < size problem) :
    finished problem (x, 1) = some (digit (digitOf problem.2 (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_sum (left : x < 0) (small : (-1 - x).toNat < size problem) :
    finished problem (x, 2) = some (sum (digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_answer (left : x < 0) (small : (-1 - x).toNat < size problem) :
    finished problem (x, 3) = some (digit ((digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat +
      carryInto problem.1 problem.2 (-1 - x).toNat) % 10)) := by
  unfold finished; grind

theorem at_last (left : x < 0) (last : (-1 - x).toNat = size problem) :
    finished problem (x, 3) = if carryInto problem.1 problem.2 (size problem) = 1 then some (digit 1) else none := by
  unfold finished; grind

theorem at_top (last : (-1 - x).toNat = size problem) : finished problem (x, 0) = none ∨ x = 0 := by
  unfold finished; grind

end Finished

theorem mem_addition {step : Step Mark} : step ∈ addition ↔
    (∃ first < 10, ∃ second < 10, step = see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))) ∨
    step = firstCarry ∨ step = lastCarry ∨
    ∃ value < 19, ∃ carried < 2, step = writeDigit value carried ∨ step = writeCarry value carried := by
  simp [addition, digitSums, columns, List.mem_flatMap, List.mem_map, eq_comm, or_assoc]

/-- Every step writes the mark that belongs. -/
theorem right (problem : Problem) : ∀ sees target mark, see sees target mark ∈ addition →
    Right (page problem) (finished problem) sees target mark := by
  have right : ∀ step : Step Mark, step ∈ addition → ∀ now, Midway (page problem) now (finished problem) → ∀ place names,
      looks now place step.sees (fun _ => none) = some names →
      (∀ far sign mark, step.does = .write far sign → sign.value names = some mark → now.at (shift place far) = none →
        finished problem (shift place far) = some mark) ∧
      ∀ far, (far, none) ∈ step.sees → finished problem (shift place far) = none := by
    intro step member now midway place names looked
    obtain ⟨becomes, kept⟩ := midway
    obtain ⟨x, y⟩ := place
    rw [mem_addition] at member
    have top : ∀ x : Int, x < 0 → now.at (x, 0) = none → finished problem (x, 0) = none := by
      intro x left empty
      by_cases small : (-1 - x).toNat < size problem
      · have shown : (page problem).at (x, 0) = _ := (given_at x 0).trans (ite_eq_left (.inr ⟨left, small, .inl rfl⟩))
        rw [at_first left small] at shown
        simp [kept _ _ shown] at empty
      · unfold finished; grind
    rcases member with ⟨first, _, second, _, rfl⟩ | rfl | rfl | ⟨value, _, carried, _, rfl | rfl⟩ <;>
      obtain ⟨rfl, seen⟩ := (looks_see ..).mp looked <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
    · obtain ⟨one, two⟩ := seen
      have one := of_digit (becomes _ _ one)
      have two := of_digit (becomes _ _ two)
      refine ⟨?_, by simp [see]⟩
      rintro far sign mark makes value _
      cases makes; cases value
      obtain rfl : y = 0 := by omega
      simp only [shift, Int.add_zero, Int.zero_add]
      rw [at_sum one.1 (by omega)]
      congr 2; omega
    · have one := of_plus (becomes _ _ seen)
      refine ⟨?_, by simp [firstCarry, see]⟩
      rintro far sign mark makes value _
      cases makes; cases value
      obtain ⟨rfl, rfl⟩ := one
      exact at_carry (x := -1) (by omega) (by simp)
    · obtain ⟨one, two⟩ := seen
      obtain ⟨left, row, small, carried⟩ := of_carry (becomes _ _ one)
      obtain rfl : y = 0 := by omega
      have empty := top x left two
      constructor
      · rintro far sign mark makes value _
        cases makes; cases value
        have last : (-1 - x).toNat = size problem := by
          refine Nat.le_antisymm small (Nat.le_of_not_lt fun small => ?_)
          rw [at_first left small] at empty; simp at empty
        simp only [shift, Int.add_zero, Int.zero_add]
        rw [at_last left last, ite_eq_left (by rw [← last]; exact carried.symm)]
      · intro far member
        simp [lastCarry, see] at member
        subst member
        simpa [shift] using empty
    · obtain ⟨one, two⟩ := seen
      obtain ⟨left, row, small, sums⟩ := of_sum (becomes _ _ one)
      obtain ⟨_, _, _, carried⟩ := of_carry (becomes _ _ two)
      refine ⟨?_, by simp [writeDigit, see]⟩
      rintro far sign mark makes value _
      cases makes; cases value
      obtain rfl : y = 0 := by omega
      simp only [shift, Int.add_zero, Int.zero_add]
      rw [at_answer left small]; subst sums carried; rfl
    · obtain ⟨one, two⟩ := seen
      obtain ⟨left, row, small, sums⟩ := of_sum (becomes _ _ one)
      obtain ⟨_, _, _, carried⟩ := of_carry (becomes _ _ two)
      refine ⟨?_, by simp [writeCarry, see]⟩
      rintro far sign mark makes value _
      cases makes; cases value
      obtain rfl : y = 0 := by omega
      simp only [shift, Int.zero_add]
      rw [at_carry (by omega) (by omega)]
      have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
      rw [next, carryInto]; subst sums carried; rfl
  intro sees target mark member now midway place seen blank
  have := right _ member now midway place _ ((looks_see ..).mpr ⟨rfl, seen⟩)
  exact ⟨this.1 target _ mark rfl rfl blank, fun far none_ => this.2 far (List.mem_map.mpr ⟨_, none_, rfl⟩)⟩

theorem seeing : ∀ step ∈ addition, Seeing step := by
  intro step member
  rw [mem_addition] at member
  rcases member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, _, _, rfl⟩

theorem start (problem : Problem) : (page problem).Becomes (finished problem) := by
  rintro ⟨x, y⟩ mark here
  rw [given_at] at here
  split at here <;> simp_all

theorem fills {all : List (Step Mark)} (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) :
    Completes all (page problem) (finished problem) (blanks problem) := by
  refine ⟨fun step member => seeing step ((same step).mp member),
    fun sees target mark member => right problem sees target mark ((same _).mp member), start problem, blanks_nodup problem, ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [mem_blanks, given_at]
    unfold finished
    grind
  · intro now ⟨becomes, kept⟩ ⟨⟨x, y⟩, member, empty⟩
    have fits : ∀ {far target first mark rest}, see ((far, some first) :: rest) target mark ∈ addition → ∀ place,
        (∀ look ∈ (far, some first) :: rest, now.at (shift place look.1) = look.2) → now.at (shift place target) = none →
        ∃ sees target mark place, see sees target mark ∈ all ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
          now.at (shift place target) = none := fun member place seen blank => ⟨_, _, _, place, (same _).mpr member, seen, blank⟩
    have given : ∀ x y : Int, (x, y) ∈ givenSites problem → now.at (x, y) = finished problem (x, y) := by
      intro x y member
      cases here : finished problem (x, y) with
      | some mark => exact kept _ _ (((given_at x y).trans (ite_eq_left (mem_given.mp member))).trans here)
      | none => cases there : now.at (x, y) with
        | none => rfl
        | some mark => simp [becomes _ _ there] at here
    have digits : ∀ number place, digitOf number place < 10 := digit_lt
    have full : ∀ place, now.at place ≠ none → now.at place = finished problem place := by
      intro place there
      cases here : now.at place with
      | none => exact absurd here there
      | some mark => exact (becomes _ _ here).symm
    /- If a digit sum is missing, it can be written. -/
    by_cases sums : ∃ column : Nat, column < size problem ∧ now.at (site column 2) = none
    · obtain ⟨column, small, empty⟩ := sums
      have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
      refine fits (first := digit (digitOf problem.1 column)) (rest := [((0, 1), digit (digitOf problem.2 column))])
        ((mem_addition.mpr (.inl ⟨_, digits _ _, _, digits _ _, rfl⟩))) (-1 - column, 0) ?_ (by simpa [shift, site] using empty)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero, Int.zero_add]
      constructor
      · rw [given _ _ (mem_given.mpr (.inr ⟨by omega, by omega, .inl rfl⟩)), at_first (by omega) (by omega), back]
      · rw [given _ _ (mem_given.mpr (.inr ⟨by omega, by omega, .inr rfl⟩)), at_second (by omega) (by omega), back]
    have sums : ∀ column : Nat, column < size problem →
        now.at (-1 - column, 2) = some (sum (digitOf problem.1 column + digitOf problem.2 column)) := by
      intro column small
      rw [full (-1 - column, 2) fun empty => sums ⟨column, small, empty⟩, at_sum (by omega) (by omega)]
      have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
      rw [back]
    /- Otherwise, the first missing carry can be written. -/
    by_cases carries : ∀ column : Nat, column ≤ size problem → now.at (-1 - column, -1) ≠ none
    · have carries : ∀ column : Nat, column ≤ size problem →
          now.at (-1 - column, -1) = some (carry (carryInto problem.1 problem.2 column)) := by
        intro column small
        rw [full _ (carries column small), at_carry (by omega) (by omega)]
        have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
        rw [back]
      rw [mem_blanks] at member
      obtain ⟨left, member⟩ := member
      have back : (-1 - (((-1 - x).toNat : Nat) : Int)) = x := by omega
      rcases member with ⟨rfl, small⟩ | ⟨rfl | rfl, small⟩ | ⟨rfl, last, carried⟩
      · have := carries _ small; rw [back, empty] at this; simp at this
      · have := sums _ small; rw [back, empty] at this; simp at this
      · have one := sums _ small
        have two := carries _ (Nat.le_of_lt small)
        rw [back] at one two
        have small_ := digits problem.1 (-1 - x).toNat
        have small_' := digits problem.2 (-1 - x).toNat
        have carried := carry_le problem.1 problem.2 (-1 - x).toNat
        exact fits (first := sum (digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat))
          (rest := [((0, -1), carry (carryInto problem.1 problem.2 (-1 - x).toNat))])
          ((mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inl rfl⟩))))) (x, 0)
          (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
      · have one := carries _ (Nat.le_of_eq last)
        rw [back, last, carried] at one
        have two : now.at (x, 0) = none := by
          cases here : now.at (x, 0) with
          | none => rfl
          | some mark =>
            have := becomes _ _ here
            rcases at_top (problem := problem) last with none_ | zero
            · simp [none_] at this
            · omega
        exact fits (first := carry 1) (rest := [((0, 0), none)])
          ((mem_addition.mpr (.inr (.inr (.inl rfl))))) (x, 0) (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
    · have least : ∃ column : Nat, column ≤ size problem ∧ now.at (-1 - column, -1) = none ∧
          ∀ other < column, now.at (-1 - (other : Nat), -1) ≠ none := by
        simp only [Classical.not_forall, Decidable.not_not] at carries
        obtain ⟨column, small, empty⟩ := carries
        induction column using Nat.strongRecOn with
        | ind column ih =>
          by_cases earlier : ∃ other < column, now.at (-1 - (other : Nat), -1) = none
          · obtain ⟨other, less, blank⟩ := earlier
            exact ih other less (by omega) blank
          · exact ⟨column, small, empty, fun other less blank => earlier ⟨other, less, blank⟩⟩
      obtain ⟨column, small, empty, before⟩ := least
      cases column with
      | zero =>
        refine fits (first := plus) (rest := []) ((mem_addition.mpr (.inr (.inl rfl)))) (0, 0) ?_
          (by simpa [shift] using empty)
        simpa [shift] using (given 0 0 (mem_given.mpr (.inl ⟨rfl, rfl⟩))).trans at_plus
      | succ column =>
        have one := sums column (by omega)
        have two := full _ (before column (by omega))
        have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
        rw [at_carry (by omega) (by omega), back] at two
        have small_ := digits problem.1 column
        have small_' := digits problem.2 column
        have carried := carry_le problem.1 problem.2 column
        refine fits (first := sum (digitOf problem.1 column + digitOf problem.2 column))
          (rest := [((0, -1), carry (carryInto problem.1 problem.2 column))])
          ((mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inr rfl⟩))))) (-1 - column, 0)
          (by simpa [shift] using ⟨one, two⟩) ?_
        have next : (-1 - (column : Int) + -1, (0 : Int) + -1) = (-1 - ((column + 1 : Nat) : Int), -1) := by ext <;> simp <;> omega
        simp only [shift, next]
        exact empty


/-! Reading the answer. -/

/-- The answer row holds exactly these digits, units first. -/
def Row (marks : Site → Option Mark) (digits : List Nat) : Prop :=
  ∀ column : Nat, marks (site column 3) = digits[column]?.map digit

def answerDigits (problem : Problem) (count : Nat) : List Nat := (List.range count).map fun column =>
  (digitOf problem.1 column + digitOf problem.2 column + carryInto problem.1 problem.2 column) % 10

theorem value_answer (problem : Problem) (count : Nat) :
    value (answerDigits problem count) + 10 ^ count * carryInto problem.1 problem.2 count =
      problem.1 % 10 ^ count + problem.2 % 10 ^ count := by
  induction count with
  | zero => simp [answerDigits, value, carryInto, Nat.mod_one]
  | succ count ih =>
    have length : (answerDigits problem count).length = count := by simp [answerDigits]
    have split : answerDigits problem (count + 1) = answerDigits problem count ++
      [(digitOf problem.1 count + digitOf problem.2 count + carryInto problem.1 problem.2 count) % 10] := by
      simp [answerDigits, List.range_succ]
    rw [split, value_append, length, carryInto, Nat.pow_succ, Nat.mod_mul, Nat.mod_mul]
    have whole := Nat.mod_add_div (digitOf problem.1 count + digitOf problem.2 count + carryInto problem.1 problem.2 count) 10
    simp only [value, Nat.mul_zero, Nat.add_zero]
    simp only [digitOf] at whole ih ⊢
    generalize carryInto problem.1 problem.2 count = carried at *
    generalize problem.1 / 10 ^ count % 10 = one at *
    generalize problem.2 / 10 ^ count % 10 = two at *
    generalize value (answerDigits problem count) = low at *
    generalize 10 ^ count = power at *
    generalize (one + two + carried) % 10 = kept at *
    generalize (one + two + carried) / 10 = moved at *
    have := congrArg (power * ·) whole
    simp only [Nat.mul_add] at this
    grind

theorem row (problem : Problem) : ∃ digits, Row (finished problem) digits ∧ value digits = problem.1 + problem.2 ∧
    0 < digits.length ∧ ∀ digit ∈ digits, digit < 10 := by
  have total := value_answer problem (size problem)
  have grows : ∀ number, width number ≤ size problem → number % 10 ^ size problem = number := fun number small =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (by decide) small))
  rw [grows _ (Nat.le_max_left _ _), grows _ (Nat.le_max_right _ _)] at total
  have one_ := carry_le problem.1 problem.2 (size problem)
  have length : (answerDigits problem (size problem)).length = size problem := by simp [answerDigits]
  have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
  refine ⟨answerDigits problem (size problem) ++ if carryInto problem.1 problem.2 (size problem) = 1 then [1] else [], ?_, ?_, ?_, ?_⟩
  · intro column
    rw [List.getElem?_append, length]
    by_cases small : column < size problem
    · rw [ite_eq_left small, site, at_answer (by omega) (by omega), back]
      simp [answerDigits, small]
    · rw [ite_eq_right small]
      by_cases last : column = size problem
      · subst last
        rw [site, at_last (by omega) (back _)]
        split <;> simp
      · rw [List.getElem?_eq_none (by split <;> simp <;> omega)]
        unfold site finished; grind
  · rw [value_append, length, ← total]
    split
    · simp [value, *]
    · have none_ : carryInto problem.1 problem.2 (size problem) = 0 := by omega
      simp [value, none_]
  · have := width_pos problem.1
    have : 0 < size problem := Nat.lt_of_lt_of_le this (Nat.le_max_left _ _)
    simp [answerDigits]; omega
  · intro digit member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact Nat.mod_lt _ (by decide)
    · split at member <;> simp at member; omega

/-! The sheet: which glyphs there are, and where the question and the answer go. -/

/-- The marks that are used for addition, by the number of their glyph. -/
def table : List Mark := (List.range 10).map digit ++ [plus, carry 0, carry 1] ++ (List.range 19).map sum

abbrev limits : Limits := ⟨32⟩

def mark (glyph : Glyph limits) : Mark := table.getD glyph.val plus

def glyph (digit : Nat) : Glyph limits := ⟨digit % 32, Nat.mod_lt _ (by decide)⟩

def glyphOf : Mark → Glyph limits
  | digit value => glyph value
  | plus => glyph 10
  | carry value => glyph (11 + value)
  | sum value => glyph (13 + value)

theorem mark_distinct : ∀ {first second}, mark first = mark second → first = second := by
  have : ∀ first second, mark first = mark second → first = second := by decide +kernel
  exact @fun first second => this first second

theorem mark_digit : ∀ value < 10, mark (glyph value) = digit value := by decide +kernel
theorem apart : Apart glyph := by intro one other first second same; simp only [glyph, Fin.mk.injEq] at same; omega

/-- A mark that has a glyph. -/
def Drawn (this : Mark) : Prop := mark (glyphOf this) = this

theorem finished_drawn {problem : Problem} {place : Site} {this : Mark} (here : finished problem place = some this) : Drawn this := by
  have digits : ∀ value < 10, Drawn (digit value) := by unfold Drawn; decide +kernel
  have sums : ∀ value < 19, Drawn (sum value) := by unfold Drawn; decide +kernel
  have sign : Drawn plus := by unfold Drawn; decide +kernel
  have carries : ∀ value < 2, Drawn (carry value) := by unfold Drawn; decide +kernel
  have one := digit_lt problem.1 (-1 - place.1).toNat
  have two := digit_lt problem.2 (-1 - place.1).toNat
  have three := carry_le problem.1 problem.2 (-1 - place.1).toNat
  simp only [finished] at here
  repeat' split at here
  all_goals first | (cases here; done) | skip
  all_goals cases here
  all_goals first
    | exact sign
    | (refine carries _ ?_; omega)
    | (refine digits _ ?_; omega)
    | (refine sums _ ?_; omega)

/-- Addition of natural numbers. -/
def tasks (_ : Unit) : Contracts.Task Problem Nat :=
  ⟨⟨(0, 0)⟩, fun problem answer => answer = problem.1 + problem.2, fun _ => ⟨_, rfl⟩⟩

/-- A problem gives two numbers and asks for one. -/
def content : Content (fun _ : Unit => Problem) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ problem := [⟨(), problem.1⟩, ⟨(), problem.2⟩]
  answer _ total := [⟨(), total⟩]

/-- The units are next to the plus sign. Zeros fill up the shorter number. -/
def question : QuestionLayout limits where
  cell sizes place :=
    let column := (-1 - place.1).toNat
    let first := (sizes.getD 0 []).getD 0 0
    let second := (sizes.getD 1 []).getD 0 0
    if place = (0, 0) then .mark (some (glyph 10))
    else if place.1 < 0 ∧ column < max first second then
      if place.2 = 0 then .glyph 0 0 column (some (glyph 0))
      else if place.2 = 1 then .glyph 1 0 column (some (glyph 0))
      else .mark none
    else .mark none
  cursor _ := (0, 0)

def answer : AnswerLayout limits := fun value => if value = 0 then some (track (glyph := glyph) (-1, 3) (-2, 3) (-1, 0)) else none

abbrev written (problem : Problem) : List (Words limits) := [[(digits problem.1).map glyph], [(digits problem.2).map glyph]]

theorem spelled {problem : Problem} {words : List (Words limits)}
    (spells : Spells (Value := fun _ : Unit => Nat) (fun _ => numerals apart) [⟨(), problem.1⟩, ⟨(), problem.2⟩] words) :
    words = written problem := by
  match words, spells with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

theorem shown (written : List (Words limits)) (value number place : Nat) (here : written.getD value [] = [(digits number).map glyph]) :
    (Cell.glyph value 0 place (some (glyph 0))).shown written = some (glyph (digitOf number place)) := by
  simp only [Cell.shown, glyphAt, here]
  by_cases inside : place < width number
  · change ((digits number).map glyph)[place]?.or _ = _
    rw [get_digits inside]; rfl
  · change ((digits number).map glyph)[place]?.or _ = _
    rw [List.getElem?_eq_none (by rw [length_digits]; omega), beyond (Nat.le_of_not_lt inside)]; rfl

theorem render_page (problem : Problem) (place : Site) :
    (page problem).at place = ((question.render (written problem)).ink place).map mark := by
  obtain ⟨x, y⟩ := place
  have first := shown (written problem) 0 problem.1 (-1 - x).toNat rfl
  have second := shown (written problem) 1 problem.2 (-1 - x).toNat rfl
  rw [given_at]
  simp only [QuestionLayout.render, question, sizes, List.map_cons, List.map_nil, length_digits, List.getD_cons_zero,
    List.getD_cons_succ, Prod.mk.injEq]
  change _ = Option.map mark (Cell.shown _ (if _ then _ else if x < 0 ∧ (-1 - x).toNat < size problem then _ else _))
  by_cases sign : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := sign
    simp [Cell.shown, at_plus]; decide +kernel
  · by_cases inside : x < 0 ∧ (-1 - x).toNat < size problem
    · rw [ite_eq_right sign, ite_eq_left inside]
      by_cases top : y = 0
      · subst top
        rw [ite_eq_left (.inr ⟨inside.1, inside.2, .inl rfl⟩), at_first inside.1 inside.2, ite_eq_left rfl, first]
        simp [mark_digit _ (digit_lt _ _)]
      · by_cases low : y = 1
        · subst low
          rw [ite_eq_left (.inr ⟨inside.1, inside.2, .inr rfl⟩), at_second inside.1 inside.2, ite_eq_right (by decide), ite_eq_left rfl, second]
          simp [mark_digit _ (digit_lt _ _)]
        · rw [ite_eq_right (by omega), ite_eq_right top, ite_eq_right low]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right sign, ite_eq_right inside]; rfl

theorem page_injective {first second : Problem} (same : ∀ place, (page first).at place = (page second).at place) : first = second := by
  have cell : ∀ (problem : Problem) (column : Nat) (y : Int), (y = 0 ∨ y = 1) → (page problem).at (site column y) =
      if column < size problem then some (digit (digitOf (if y = 0 then problem.1 else problem.2) column)) else none := by
    intro problem column y row
    have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
    rw [site, given_at, back]
    by_cases inside : column < size problem
    · rw [ite_eq_left (.inr ⟨by omega, inside, row⟩), ite_eq_left inside]
      rcases row with rfl | rfl
      · rw [at_first (by omega) (by omega), back]; rfl
      · rw [at_second (by omega) (by omega), back]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right inside]
  have wide : size first = size second := by
    have one := (cell first (size second) 0 (.inl rfl)).symm.trans ((same _).trans (cell second (size second) 0 (.inl rfl)))
    have two := (cell first (size first) 0 (.inl rfl)).symm.trans ((same _).trans (cell second (size first) 0 (.inl rfl)))
    simp at one two; omega
  have equal : ∀ one other count, one < 10 ^ count → other < 10 ^ count → (∀ column < count, digitOf one column = digitOf other column) → one = other := by
    intro one other count
    induction count generalizing one other with
    | zero => intro a b _; simp at a b; omega
    | succ count ih =>
      intro a b each
      have low := each 0 (by omega)
      have high := ih (one / 10) (other / 10) (by rw [Nat.pow_succ] at a; omega) (by rw [Nat.pow_succ] at b; omega) fun column inside => by
        have := each (column + 1) (by omega)
        simpa [digitOf, Nat.pow_succ, Nat.mul_comm (10 ^ column), ← Nat.div_div_eq_div_mul] using this
      simp [digitOf] at low; omega
  have big : ∀ problem : Problem, problem.1 < 10 ^ size problem ∧ problem.2 < 10 ^ size problem := fun problem =>
    ⟨Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)),
      Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))⟩
  have each : ∀ (y : Int), (y = 0 ∨ y = 1) → ∀ column < size first,
      digitOf (if y = 0 then first.1 else first.2) column = digitOf (if y = 0 then second.1 else second.2) column := by
    intro y row column inside
    have := (cell first column y row).symm.trans ((same _).trans (cell second column y row))
    have also : column < size second := wide ▸ inside
    rcases row with rfl | rfl <;> simpa [inside, also] using this
  exact Prod.ext (equal _ _ _ (big first).1 (wide ▸ (big second).1) (each 0 (.inl rfl)))
    (equal _ _ _ (big first).2 (wide ▸ (big second).2) (each 1 (.inr rfl)))

/-- Two numbers under each other, and room for the answer in row 3. -/
def presentation : Presentation limits tasks content where
  home _ := numerals apart
  definite _ := definite apart
  sheet _ := {
    question := question
    answer := answer
    displays := by
      intro problem words spells
      cases spelled spells
      intro value word place present
      have inside : ∀ which < 2, word = 0 → value = which → place < width (if which = 0 then problem.1 else problem.2) → ∃ site filler,
          question.cell (sizes (written problem)) site = .glyph value word place filler := by
        rintro which few rfl rfl less
        refine ⟨(-1 - place, value), some (glyph 0), ?_⟩
        have back : (-1 - (-1 - (place : Int))).toNat = place := by omega
        have large : place < max (width problem.1) (width problem.2) := by
          rcases (by omega : value = 0 ∨ value = 1) with rfl | rfl
          · exact Nat.lt_of_lt_of_le (show place < width problem.1 from less) (Nat.le_max_left _ _)
          · exact Nat.lt_of_lt_of_le (show place < width problem.2 from less) (Nat.le_max_right _ _)
        simp only [question, sizes, List.map_cons, List.map_nil, length_digits, List.getD_cons_zero, List.getD_cons_succ, back, large,
          Prod.mk.injEq]
        rcases (by omega : value = 0 ∨ value = 1) with rfl | rfl <;> simp
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · omega
      match value, word with
      | 0, 0 => exact inside 0 (by decide) rfl rfl (by simpa [glyphAt, digits] using present)
      | 1, 0 => exact inside 1 (by decide) rfl rfl (by simpa [glyphAt, digits] using present)
      | 0, _ + 1 => simp [glyphAt] at present
      | 1, _ + 1 => simp [glyphAt] at present
      | _ + 2, _ => simp [glyphAt] at present
    legible := by
      intro first second one other spellsOne spellsOther same
      cases spelled spellsOne
      cases spelled spellsOther
      exact page_injective fun place => by rw [render_page, render_page, same] }

def drawing : Drawing presentation Mark where
  mark := mark
  distinct := mark_distinct
  page _ := page
  drawn _ {problem board} sets place := by
    obtain ⟨words, spells, rfl⟩ := sets
    cases spelled spells
    exact render_page problem place

/-- A page with the right digits in the answer row answers the problem. -/
theorem answers {problem : Problem} {last : Page Mark} {digits : List Nat} (known : ∀ place this, last.at place = some this → Drawn this)
    (row : Row last.at digits) (right : value digits = problem.1 + problem.2) (some_ : 0 < digits.length)
    (small : ∀ digit ∈ digits, digit < 10) : drawing.Answers () problem last := by
  intro start sets
  have shows := fun number => shows_iff (limits := limits) (glyph := glyph) apart (first := (-1, 3)) (second := (-2, 3)) (step := (-1, 0))
    (board := ⟨fun place => (last.at place).map glyphOf, start.pos⟩) some_ small (by
      intro place _
      have := row place
      have same : (track (glyph := glyph) (-1, 3) (-2, 3) (-1, 0)).site start.pos 0 place = site place 3 := by
        cases place <;> simp [Track.site, track, Origin.start, site] <;> omega
      change Option.map glyphOf (last.at ((track (glyph := glyph) (-1, 3) (-2, 3) (-1, 0)).site start.pos 0 place)) = _
      rw [same, this, List.getElem?_map, Option.map_map]; rfl) number
  refine ⟨⟨fun place => (last.at place).map glyphOf, start.pos⟩, rfl, fun place => ?_, value digits, ⟨⟨[[(Decimal.digits (value digits)).map glyph]], ⟨rfl, trivial⟩, (shows _).mpr rfl⟩, ?_⟩, right⟩
  · cases here : last.at place with
    | none => simp [here]
    | some this => simp [here]; exact (known _ _ here).symm
  · intro other words spells shown
    match words, spells with
    | [_], ⟨first, _⟩ =>
      cases show _ = _ from first
      exact (shows other).mp shown

/-- With nothing in the units place of the answer row, there is no answer. -/
theorem no_answer {problem : Problem} {last : Page Mark} (blank : last.at (site 0 3) = none) : ¬ drawing.Answers () problem last := by
  intro answers
  obtain ⟨board, _, same, number, ⟨⟨words, spells, shows⟩, _⟩, _⟩ := answers (question.render (written problem)) ⟨written problem, ⟨rfl, rfl, trivial⟩, rfl⟩
  match words, spells with
  | [_], ⟨first, _⟩ =>
    cases show _ = _ from first
    obtain ⟨_, text, along, _, count, padded⟩ := shows 0 (Nat.zero_le _)
    have start := along 0 (Nat.zero_le _)
    have empty : board.ink (site 0 3) = none := by
      have := same (site 0 3)
      rw [blank] at this
      exact Option.map_eq_none_iff.mp this.symm
    have place : (track (glyph := glyph) (-1, 3) (-2, 3) (-1, 0)).site board.pos 0 0 = site 0 3 := by simp [Track.site, track, Origin.start, site]
    change board.ink ((track (glyph := glyph) (-1, 3) (-2, 3) (-1, 0)).site board.pos 0 0) = _ at start
    rw [place, empty] at start
    have none_ : text = [] := List.eq_nil_of_length_eq_zero (by have := List.getElem?_eq_none_iff.mp start.symm; omega)
    subst none_
    have long := congrArg List.length (show ([] : List (Glyph limits)) = [] ++ (digits number).map glyph ++ List.replicate count (glyph 0) from padded)
    have := width_pos number
    simp only [List.nil_append, List.length_append, length_digits, List.length_replicate, List.length_nil] at long
    omega

/-! What column addition takes. -/

/-- Whether writing the first carry is automatic, whether digit sums are, and whether the other steps are. -/
def Known (start sums rest : Bool) (automatic : Step Mark → Bool) : Prop :=
  ∀ step, (step ∈ digitSums → automatic step = sums) ∧ (step = firstCarry → automatic step = start) ∧
    (step ∈ columns → step ≠ firstCarry → automatic step = rest)

/-- What recognizing the step that fills each place costs. -/
def price (start sums rest : Bool) (place : Site) : Nat :=
  if place.2 = 2 then (if sums then 0 else 2) else if place = site 0 (-1) then (if start then 0 else 1) else (if rest then 0 else 2)

theorem priced {all : List (Step Mark)} (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) {start sums rest : Bool}
    {automatic : Step Mark → Bool} (known : Known start sums rest automatic) :
    Completes.Priced all automatic (page problem) (finished problem) (price start sums rest) := by
  intro now midway target this can
  refine recognizing_eq can fun step member offers => ?_
  have member := (same step).mp member
  have becomes := midway.right
  have left : step ∈ digitSums ∨ step ∈ columns := List.mem_append.mp member
  rw [mem_addition] at member
  rcases member with ⟨first, _, second, _, rfl⟩ | rfl | rfl | ⟨value, _, carried, _, rfl | rfl⟩ <;>
    obtain ⟨⟨x, y⟩, seen, _, same⟩ := see_acts.mp offers <;>
    simp only [Act.mk.injEq, Done.written.injEq, true_and] at same <;>
    obtain ⟨rfl, _⟩ := same <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
  · have two := of_digit (becomes _ _ seen.2)
    have one := of_digit (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).1 (by simp only [digitSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨first, by assumption, second, by assumption, rfl⟩)]
    simp [price, shift, Step.cue, see]
  · obtain ⟨rfl, rfl⟩ := of_plus (becomes _ _ seen)
    rw [(known _).2.1 rfl]
    simp [price, shift, Step.cue, see, firstCarry, site]
  · obtain ⟨left, row, _⟩ := of_carry (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2.2 (by simp [columns]) (by decide)]
    simp [price, shift, Step.cue, see, lastCarry, site]
  · obtain ⟨left, row, _⟩ := of_sum (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2.2 (by simp only [columns, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨value, by assumption, carried, by assumption, by simp⟩) (by simp [writeDigit, writeCarry, firstCarry, see])]
    simp [price, shift, Step.cue, see, writeDigit, site]
  · obtain ⟨left, row, _⟩ := of_sum (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2.2 (by simp only [columns, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨value, by assumption, carried, by assumption, by simp⟩) (by simp [writeDigit, writeCarry, firstCarry, see])]
    have : ¬ (x + -1 = -1) := by omega
    simp [price, shift, Step.cue, see, writeCarry, site, this]

theorem sum_const {Item : Type} (value : Item → Nat) (same : Nat) : ∀ items : List Item, (∀ item ∈ items, value item = same) →
    (items.map value).sum = items.length * same
  | [], _ => by simp
  | item :: items, all => by
    rw [List.map_cons, List.sum_cons, all item (by simp), sum_const value same items fun item member => all item (by simp [member])]
    rw [List.length_cons, Nat.succ_mul]; omega

def carried (problem : Problem) : Nat := carryInto problem.1 problem.2 (size problem)

/-- The attention that a problem takes, by what is automatic. -/
def cost (start sums rest : Bool) (problem : Problem) : Nat :=
  size problem * (if sums then 1 else 3) + (if start then 1 else 2) + (2 * size problem + carried problem) * (if rest then 1 else 3)

theorem sum_price (start sums rest : Bool) (problem : Problem) :
    ((blanks problem).map fun place => 1 + price start sums rest place).sum = cost start sums rest problem := by
  have few := carry_le problem.1 problem.2 (size problem)
  have row2 : (((List.range (size problem)).map (site · 2)).map fun place => 1 + price start sums rest place).sum = size problem * (if sums then 1 else 3) := by
    rw [sum_const _ (if sums then 1 else 3)]
    · simp
    · intro place member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; cases sums <;> simp [price, site]
  have row3 : (((List.range (size problem)).map (site · 3)).map fun place => 1 + price start sums rest place).sum = size problem * (if rest then 1 else 3) := by
    rw [sum_const _ (if rest then 1 else 3)]
    · simp
    · intro place member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; cases rest <;> simp [price, site]
  have row1 : (((List.range (size problem + 1)).map (site · (-1))).map fun place => 1 + price start sums rest place).sum =
      (if start then 1 else 2) + size problem * (if rest then 1 else 3) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.map_map, List.map_map, sum_const _ (if rest then 1 else 3)]
    · cases start <;> simp [price, site]
    · intro place _
      have : ¬ (-1 - ((place : Int) + 1) = -1) := by omega
      cases rest <;> simp [price, site, this]
  simp only [blanks, List.map_append, List.sum_append_nat, row1, row2, row3, cost, carried]
  have : ((if carryInto problem.1 problem.2 (size problem) = 1 then [site (size problem) 3] else []).map fun place => 1 + price start sums rest place).sum =
      carryInto problem.1 problem.2 (size problem) * (if rest then 1 else 3) := by
    split
    · rename_i one; rw [one]; cases rest <;> simp [price, site]
    · rename_i none_; rw [show carryInto problem.1 problem.2 (size problem) = 0 by omega]; simp
  rw [this]
  cases start <;> cases sums <;> cases rest <;> simp <;> omega

/-- Paper and mind, for addition. -/
noncomputable abbrev model := paper tasks Mark
def onPaper : model.Writing := ⟨drawing⟩

section Programs

variable {program automatic : Step Mark → Prop} {all : List (Step Mark)}

theorem right_all (lists : Drawing.Lists program all) (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) :
    model.right onPaper program () problem := by
  refine (right_iff lists).mpr fun last reaches over => ?_
  have ends := (fills same problem).ends reaches over
  obtain ⟨digits, row, total, some_, small⟩ := row problem
  exact answers (fun place this here => finished_drawn (by rwa [ends] at here)) (ends ▸ row) total some_ small

theorem attention_all (lists : Drawing.Lists program all) (same : ∀ step, step ∈ all ↔ step ∈ addition) {start sums rest : Bool}
    (known : Known start sums rest (Drawing.among automatic)) (problem : Problem) (most : Rat) :
    model.attention onPaper automatic program () problem most ↔ (cost start sums rest problem : Rat) ≤ most := by
  refine (attention_iff (writing := onPaper) lists most).trans ?_
  exact ((fills same problem).takes (priced same problem known) most).trans (by rw [sum_price])

end Programs

theorem disjoint {step : Step Mark} (one : step ∈ digitSums) : step ∉ columns := by
  have : ∀ step ∈ digitSums, step ∉ columns := by decide +kernel
  exact this step one

/-! With only the digit sums, each column gets its sum and nothing else happens. -/

def onlySums (problem : Problem) (place : Site) : Option Mark := if place.2 = 3 ∨ place.2 = -1 then none else finished problem place

theorem sums_fill (problem : Problem) :
    Completes digitSums (page problem) (onlySums problem) ((List.range (size problem)).map (site · 2)) := by
  have lift : ∀ now, Midway (page problem) now (onlySums problem) → Midway (page problem) now (finished problem) := fun now midway =>
    ⟨fun place this here => by have := midway.right _ _ here; unfold onlySums at this; split at this <;> simp_all, midway.kept⟩
  refine ⟨fun step member => seeing step (List.mem_append_left _ member), ?_, ?_, ?_, ?_, ?_⟩
  · intro sees target mark member now midway place seen blank
    obtain ⟨belongs, _⟩ := right problem _ _ _ (List.mem_append_left _ member) now (lift now midway) place seen blank
    simp only [digitSums, List.mem_flatMap, List.mem_map] at member
    obtain ⟨_, _, _, _, same⟩ := member
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    have row := (of_sum (x := place.1 + 0) (y := place.2 + 2) belongs).2.1
    refine ⟨?_, by simp⟩
    rw [onlySums, ite_eq_right (by simp only [shift]; omega)]
    exact belongs
  · rintro ⟨x, y⟩ this here
    have := here
    rw [given_at] at this
    split at this
    · unfold onlySums; rw [ite_eq_right (by simp; omega)]; exact this
    · simp at this
  · exact List.Pairwise.map _ (fun _ _ different same => different (by simp [site] at same; omega)) List.nodup_range
  · rintro ⟨x, y⟩
    simp only [List.mem_map, List.mem_range, site, Prod.mk.injEq]
    rw [given_at]
    constructor
    · rintro ⟨column, small, rfl, rfl⟩
      refine ⟨ite_eq_right (by omega), ?_⟩
      simp only [onlySums]
      rw [ite_eq_right (by simp), at_sum (by omega) (by omega)]; simp
    · rintro ⟨blank, some_⟩
      by_cases corner : x = 0 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := corner
        rw [ite_eq_left (.inl ⟨rfl, rfl⟩), at_plus] at blank; cases blank
      · refine ⟨(-1 - x).toNat, ?_⟩
        have first := @at_first problem x
        have second := @at_second problem x
        have outer : y = 0 ∨ y = 1 → ¬ (x < 0 ∧ (-1 - x).toNat < size problem) := by
          rintro (rfl | rfl) inside
          · rw [ite_eq_left (.inr ⟨inside.1, inside.2, .inl rfl⟩), first inside.1 inside.2] at blank; cases blank
          · rw [ite_eq_left (.inr ⟨inside.1, inside.2, .inr rfl⟩), second inside.1 inside.2] at blank; cases blank
        clear first second blank lift
        unfold onlySums finished at some_
        grind
  · rintro now midway ⟨place, member, empty⟩
    obtain ⟨column, small, rfl⟩ := List.mem_map.mp member
    have small := List.mem_range.mp small
    have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
    have given : ∀ y : Int, (y = 0 ∨ y = 1) → now.at (-1 - column, y) = finished problem (-1 - column, y) := fun y row => by
      have shown : (page problem).at (-1 - column, y) = _ := (given_at _ y).trans (ite_eq_left (.inr ⟨by omega, by omega, row⟩))
      cases here : finished problem (-1 - (column : Int), y) with
      | some this => exact midway.kept _ _ (shown.trans here)
      | none =>
        rcases row with rfl | rfl
        · rw [at_first (by omega) (by omega)] at here; cases here
        · rw [at_second (by omega) (by omega)] at here; cases here
    refine ⟨[((0, 0), digit (digitOf problem.1 column)), ((0, 1), digit (digitOf problem.2 column))], (0, 2),
      sum (digitOf problem.1 column + digitOf problem.2 column), (-1 - column, 0), ?_, ?_, by simpa [shift, site] using empty⟩
    · simp only [digitSums, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨_, digit_lt _ _, _, digit_lt _ _, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero, Int.zero_add]
      constructor
      · rw [given 0 (.inl rfl), at_first (by omega) (by omega), back]
      · rw [given 1 (.inr rfl), at_second (by omega) (by omega), back]

/-- Learning the digit sums, a problem takes three for each column. -/
theorem attention_sums {program automatic : Step Mark → Prop} (lists : Drawing.Lists program digitSums)
    (new : ∀ step ∈ digitSums, Drawing.among automatic step = false) (problem : Problem) (most : Rat) :
    model.attention onPaper automatic program () problem most ↔ ((3 * size problem : Nat) : Rat) ≤ most := by
  refine (attention_iff (writing := onPaper) lists most).trans ?_
  have cues : ∀ step ∈ digitSums, step.cue = 2 := by decide +kernel
  have := (sums_fill problem).takes (automatic := Drawing.among automatic) (price := fun _ => 2)
    (fun now _ place this can => recognizing_eq can fun step member _ => by rw [new step member, cues step member]; rfl) most
  refine this.trans ?_
  rw [sum_const _ 3 _ fun _ _ => rfl]; simp [Nat.mul_comm]

/-! What comes up. -/

theorem sums_meet {all : List (Step Mark)} : ∀ step ∈ digitSums, drawing.Meets all step := by
  intro step member
  simp only [digitSums, List.mem_flatMap, List.mem_map, List.mem_range] at member
  obtain ⟨first, one, second, two, rfl⟩ := member
  have small : ∀ number < 10, width number = 1 := fun number less => by simp [width, less]
  have size_ : size (first, second) = 1 := by simp [size, small, one, two]
  refine ⟨(), (first, second), _, .refl, ?_⟩
  change (see [((0, 0), some (digit first)), ((0, 1), some (digit second))] (0, 2) (sum (first + second))).acts ⟨page (first, second), []⟩ ≠ []
  refine List.ne_nil_of_mem (see_acts.mpr ⟨(-1, 0), ?_, ?_, rfl⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift]
    constructor
    · refine (given_at (-1) 0).trans ((ite_eq_left (.inr ⟨by omega, by simp [size_], .inl rfl⟩)).trans ((at_first (problem := (first, second)) (by omega) (by simp [size_])).trans ?_))
      simp [digitOf, Nat.mod_eq_of_lt one]
    · refine (given_at (-1) 1).trans ((ite_eq_left (.inr ⟨by omega, by simp [size_], .inr rfl⟩)).trans ((at_second (problem := (first, second)) (by omega) (by simp [size_])).trans ?_))
      simp [digitOf, Nat.mod_eq_of_lt two]
  · exact (given_at (-1) 2).trans (ite_eq_right (by omega))

/-- A problem whose middle column has these two digits, and a carry if there should be one. -/
def middle (first second carried : Nat) : Problem := (100 + 10 * first + 9 * carried, 10 * second + 9 * carried)

/-- The page for a problem of this size. -/
def shownIn (count : Nat) (problem : Problem) : Page Mark :=
  ((0, 0) :: (List.range count).flatMap fun column => [site column 0, site column 1]).filterMap fun place =>
    (let column := (-1 - place.1).toNat
     if place = (0, 0) then some plus
     else if 0 ≤ place.1 then none
     else if place.2 = -1 then if column ≤ count then some (carry (carryInto problem.1 problem.2 column)) else none
     else if column < count then
       if place.2 = 0 then some (digit (digitOf problem.1 column))
       else if place.2 = 1 then some (digit (digitOf problem.2 column))
       else if place.2 = 2 then some (sum (digitOf problem.1 column + digitOf problem.2 column))
       else if place.2 = 3 then
         some (digit ((digitOf problem.1 column + digitOf problem.2 column + carryInto problem.1 problem.2 column) % 10))
       else none
     else if column = count ∧ place.2 = 3 ∧ carryInto problem.1 problem.2 column = 1 then some (digit 1)
     else none).map fun mark => (place, mark)

theorem any_some {Item : Type} {found : Option Item} {test : Item → Bool} (yes : found.any test = true) :
    ∃ item, found = some item ∧ test item = true := by cases found <;> simp_all

theorem middle_page : ∀ first < 10, ∀ second < 10, ∀ carried < 2, page (middle first second carried) =
    [((0, 0), plus), ((-1, 0), digit (9 * carried)), ((-1, 1), digit (9 * carried)), ((-2, 0), digit first), ((-2, 1), digit second),
      ((-3, 0), digit 1), ((-3, 1), digit 0)] := by
  intro first one second two carried three
  have size_ : size (middle first second carried) = 3 := by
    refine Nat.le_antisymm (Nat.max_le.mpr ⟨width_le (by decide) (by simp [middle]; omega), width_le (by decide) (by simp [middle]; omega)⟩) ?_
    refine Nat.le_trans (Nat.le_of_not_lt fun less => ?_) (Nat.le_max_left _ _)
    have := lt_width (middle first second carried).1
    have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (n := 10) (by decide) (Nat.le_of_lt_succ less))
    simp [middle] at this; omega
  have : ∀ problem, page problem = shownIn (size problem) problem := fun _ => rfl
  rw [this, size_]
  have all : ∀ (first second : Fin 10) (carried : Fin 2), shownIn 3 (middle first second carried) =
      [((0, 0), plus), ((-1, 0), digit (9 * carried)), ((-1, 1), digit (9 * carried)), ((-2, 0), digit first), ((-2, 1), digit second),
        ((-3, 0), digit 1), ((-3, 1), digit 0)] := by decide +kernel
  exact all ⟨first, one⟩ ⟨second, two⟩ ⟨carried, three⟩

/-! Column addition, apart from the digit sums, is writing the carries and writing the answer. -/

def carries : List (Step Mark) := firstCarry :: (List.range 19).flatMap fun value => (List.range 2).map (writeCarry value)
def writeAnswer : List (Step Mark) := lastCarry :: (List.range 19).flatMap fun value => (List.range 2).map (writeDigit value)

theorem columns_split (step : Step Mark) : step ∈ columns ↔ step ∈ carries ∨ step ∈ writeAnswer := by
  simp only [columns, carries, writeAnswer, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((rfl | rfl) | ⟨value, one, carried, two, rfl | rfl⟩)
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨value, one, carried, two, rfl⟩)
    · exact .inl (.inr ⟨value, one, carried, two, rfl⟩)
  · rintro ((rfl | ⟨value, one, carried, two, rfl⟩) | (rfl | ⟨value, one, carried, two, rfl⟩))
    · exact .inl (.inl rfl)
    · exact .inr ⟨value, one, carried, two, .inr rfl⟩
    · exact .inl (.inr rfl)
    · exact .inr ⟨value, one, carried, two, .inl rfl⟩

theorem sums_and_carries {step : Step Mark} (member : step ∈ digitSums ++ carries) : step ∈ addition :=
  (List.mem_append.mp member).elim (fun one => List.mem_append_left _ one) fun one => List.mem_append_right _ ((columns_split step).mpr (.inl one))

theorem first_meets {all : List (Step Mark)} : drawing.Meets all firstCarry := by
  refine ⟨(), (0, 0), _, .refl, ?_⟩
  change firstCarry.acts ⟨page (0, 0), []⟩ ≠ []
  rw [show page (0, 0) = [((0, 0), plus), ((-1, 0), digit 0), ((-1, 1), digit 0)] by
    have one : size (0, 0) = 1 := by simp [size, width]
    simp only [page, givenSites, finished, one]; decide +kernel]
  decide +kernel

theorem reaches_more {all more : List (Step Mark)} (within : ∀ step ∈ all, step ∈ more) {start last : Work Mark} (reaches : Reaches all start last) :
    Reaches more start last := by
  induction reaches with
  | refl => exact .refl
  | step can _ ih =>
    obtain ⟨step, member, offers⟩ := mem_options.mp can
    exact .step (mem_options.mpr ⟨step, within step member, offers⟩) ih

theorem columns_meet {all : List (Step Mark)} (has : ∀ step ∈ digitSums ++ carries, step ∈ all) : ∀ step ∈ columns, drawing.Meets all step := by
  have path : ∀ value < 19, ∀ carried < 2,
      let steps := [see [((0, 0), some (digit (9 * carried))), ((0, 1), some (digit (9 * carried)))] (0, 2) (sum (9 * carried + 9 * carried)), firstCarry,
        writeCarry (18 * carried) 0, see [((0, 0), some (digit (min value 9))), ((0, 1), some (digit (value - 9)))] (0, 2) (sum (min value 9 + (value - 9)))]
      (∀ step ∈ steps, step ∈ digitSums ++ carries) ∧ ∃ last, follow steps ⟨[((0, 0), plus), ((-1, 0), digit (9 * carried)), ((-1, 1), digit (9 * carried)),
        ((-2, 0), digit (min value 9)), ((-2, 1), digit (value - 9)), ((-3, 0), digit 1), ((-3, 1), digit 0)], []⟩ = some last ∧
        (writeDigit value carried).acts last ≠ [] ∧ (writeCarry value carried).acts last ≠ [] := by
    have : ∀ value < 19, ∀ carried < 2,
      let steps := [see [((0, 0), some (digit (9 * carried))), ((0, 1), some (digit (9 * carried)))] (0, 2) (sum (9 * carried + 9 * carried)), firstCarry,
        writeCarry (18 * carried) 0, see [((0, 0), some (digit (min value 9))), ((0, 1), some (digit (value - 9)))] (0, 2) (sum (min value 9 + (value - 9)))]
      (∀ step ∈ steps, step ∈ digitSums ++ carries) ∧ (follow steps ⟨[((0, 0), plus), ((-1, 0), digit (9 * carried)), ((-1, 1), digit (9 * carried)),
        ((-2, 0), digit (min value 9)), ((-2, 1), digit (value - 9)), ((-3, 0), digit 1), ((-3, 1), digit 0)], []⟩).any
        (fun last => decide ((writeDigit value carried).acts last ≠ [] ∧ (writeCarry value carried).acts last ≠ [])) = true := by decide +kernel
    intro value one carried two
    obtain ⟨known, some_⟩ := this value one carried two
    obtain ⟨last, here, holds⟩ := any_some some_
    exact ⟨known, last, here, of_decide_eq_true holds⟩
  intro step member
  simp only [columns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at member
  rcases member with (rfl | rfl) | ⟨value, one, carried, two, which⟩
  · exact first_meets
  · have : ∃ last, follow [see [((0, 0), some (digit 9)), ((0, 1), some (digit 9))] (0, 2) (sum 18), firstCarry, writeCarry 18 0]
        ⟨[((0, 0), plus), ((-1, 0), digit 9), ((-1, 1), digit 9)], []⟩ = some last ∧ lastCarry.acts last ≠ [] := ⟨_, rfl, by decide +kernel⟩
    obtain ⟨last, here, some_⟩ := this
    refine ⟨(), (9, 9), last, follow_reaches (steps := [see [((0, 0), some (digit 9)), ((0, 1), some (digit 9))] (0, 2) (sum 18), firstCarry, writeCarry 18 0])
      (fun step member => has step ?_) (Eq.trans ?_ here), some_⟩
    · exact (by decide +kernel : ∀ step ∈ [see [((0, 0), some (digit 9)), ((0, 1), some (digit 9))] (0, 2) (sum 18), firstCarry, writeCarry 18 0],
        step ∈ digitSums ++ carries) step member
    · change follow _ ⟨page (9, 9), []⟩ = _
      rw [show page (9, 9) = [((0, 0), plus), ((-1, 0), digit 9), ((-1, 1), digit 9)] by
        have one : size (9, 9) = 1 := by simp [size, width]
        simp only [page, givenSites, finished, one]; decide +kernel]
  · obtain ⟨known, last, here, digit_, carry_⟩ := path value one carried two
    refine ⟨(), middle (min value 9) (value - 9) carried, last, follow_reaches (fun step member => has step (known step member)) (Eq.trans ?_ here), ?_⟩
    · change follow _ ⟨page _, []⟩ = _
      rw [middle_page _ (by omega) _ (by omega) _ two]
    · rcases which with rfl | rfl <;> assumption

/-- A mark that isn't shown at the start and that no step writes never appears, so a step that looks for it never comes up. -/
theorem never_meets {all : List (Step Mark)} {this first mark : Mark} {place far target : Site} {rest : List (Site × Option Mark)}
    (writes : ∀ step ∈ all, ∃ far first rest target mark, step = see ((far, some first) :: rest) target mark ∧ mark ≠ this)
    (other : this ≠ plus ∧ ∀ value, this ≠ digit value) (looks : (place, some this) ∈ (far, some first) :: rest) :
    ¬ drawing.Meets all (see ((far, some first) :: rest) target mark) := by
  rintro ⟨⟨⟩, problem, work, reaches, some_⟩
  have never := only_writes (kind := (· ≠ this)) writes reaches rfl (by
    rintro ⟨place, mark⟩ inside same
    change (place, mark) ∈ page problem at inside
    simp only at same
    subst same
    simp only [page, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at inside
    obtain ⟨⟨x, y⟩, given, _, here, rfl, rfl⟩ := inside
    rcases mem_given.mp given with ⟨rfl, rfl⟩ | ⟨left, small, rfl | rfl⟩
    · rw [at_plus] at here; cases here; exact other.1 rfl
    · rw [at_first left small] at here; cases here; exact other.2 _ rfl
    · rw [at_second left small] at here; cases here; exact other.2 _ rfl)
  obtain ⟨act, offers⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨page, mind⟩ := work
  cases never.1
  obtain ⟨place, seen, _⟩ := see_acts.mp offers
  exact never.2 _ (Page.mem_of_at (seen _ looks)) rfl

theorem columns_write {step : Step Mark} (member : step ∈ columns) {this : Mark} (not : (∀ value, this ≠ digit value) ∧ ∀ value, this ≠ carry value) :
    ∃ far first rest target mark, step = see ((far, some first) :: rest) target mark ∧ mark ≠ this := by
  simp only [columns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at member
  rcases member with (rfl | rfl) | ⟨_, _, _, _, rfl | rfl⟩
  · exact ⟨_, _, _, _, _, rfl, (not.2 _ ·.symm)⟩
  · exact ⟨_, _, _, _, _, rfl, (not.1 _ ·.symm)⟩
  · exact ⟨_, _, _, _, _, rfl, (not.1 _ ·.symm)⟩
  · exact ⟨_, _, _, _, _, rfl, (not.2 _ ·.symm)⟩

/-- Steps that never come up make no difference to the work. -/
theorem reaches_only {all some_ : List (Step Mark)} {start last : Work Mark} (reaches : Reaches all start last)
    (never : ∀ work, Reaches some_ start work → ∀ step ∈ all, step.acts work ≠ [] → step ∈ some_) : Reaches some_ start last := by
  induction reaches with
  | refl => exact .refl
  | @step work act last can _ ih =>
    obtain ⟨step, member, offers⟩ := mem_options.mp can
    have can := mem_options.mpr ⟨step, never work .refl step member (List.ne_nil_of_mem offers), offers⟩
    exact .step can (ih fun later reaches => never later (.step can reaches))

/-- Without digit sums, no sum is ever written, so only the first carry comes up. -/
theorem columns_alone_meet {step : Step Mark} (member : step ∈ columns) : drawing.Meets columns step ↔ step = firstCarry := by
  have no_sum : ∀ value carried, ¬ drawing.Meets columns (writeDigit value carried) ∧ ¬ drawing.Meets columns (writeCarry value carried) :=
    fun value carried => ⟨never_meets (this := sum value) (place := (0, 2)) (fun step member => columns_write member (by simp)) (by simp) (by simp),
      never_meets (this := sum value) (place := (0, 2)) (fun step member => columns_write member (by simp)) (by simp) (by simp)⟩
  constructor
  · intro up
    have cases_ : ∀ {step}, step ∈ columns → step = firstCarry ∨ step = lastCarry ∨ ∃ value carried, step = writeDigit value carried ∨ step = writeCarry value carried := by
      intro step member
      simp only [columns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at member
      rcases member with (rfl | rfl) | ⟨value, _, carried, _, which⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨value, carried, which⟩)
    rcases cases_ member with rfl | rfl | ⟨value, carried, rfl | rfl⟩
    · rfl
    · refine absurd ?_ (never_meets (all := [firstCarry, lastCarry]) (this := carry 1) (place := (0, -1)) (far := (0, -1)) (first := carry 1)
        (rest := [((0, 0), none)]) (target := (0, 3)) (mark := digit 1) (fun step member => ?_) (by simp) (by simp))
      · obtain ⟨⟨⟩, problem, work, reaches, some_⟩ := up
        have within : ∀ step ∈ [firstCarry, lastCarry], step ∈ columns := by simp [columns]
        refine ⟨(), problem, work, reaches_only reaches fun work reaches step member acts => ?_, some_⟩
        have reaches := reaches_more within reaches
        rcases cases_ member with rfl | rfl | ⟨value, carried, rfl | rfl⟩
        · simp
        · simp
        · exact absurd ⟨(), problem, work, reaches, acts⟩ (no_sum value carried).1
        · exact absurd ⟨(), problem, work, reaches, acts⟩ (no_sum value carried).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl, by simp⟩
    · exact absurd up (no_sum value carried).1
    · exact absurd up (no_sum value carried).2
  · rintro rfl; exact first_meets

/-! Two DAGs for addition. -/

open Mastery Course

def alone : SkillModel.MasteryDAG Unit where
  vertices := [()]
  nodup := by simp
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp

/-- All of column addition as one skill. -/
def oneSkill : Course model Unit := ⟨alone, fun _ => addition, fun _ => (), fun _ => List.mem_singleton.mpr rfl, onPaper⟩

inductive Skill where
  | digitSums
  | columns
deriving DecidableEq

/-- The same two skills, with one before the other. -/
def two (first last : Skill) (different : first ≠ last) : Course model Skill where
  dag := {
    vertices := [first, last]
    nodup := by simp [different]
    before := fun one other => one = first ∧ other = last
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; exact different same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; exact absurd same.symm different }
  part := fun | .digitSums => digitSums | .columns => columns
  anchor _ := last
  taught _ := by simp
  writing := onPaper

/-- Digit sums first, and then the rest of column addition. -/
def sumsFirst : Course model Skill := two .digitSums .columns (by decide)

/-- The wrong way round. -/
def sumsLast : Course model Skill := two .columns .digitSums (by decide)

theorem one_lists {skills : Unit → Prop} (some_ : skills ()) : Drawing.Lists (oneSkill.parts skills) addition :=
  fun _ => ⟨fun member => ⟨(), some_, member⟩, fun ⟨_, _, member⟩ => member⟩

theorem two_lists {first last : Skill} {different : first ≠ last} {skills : Skill → Prop} (one : skills .digitSums) (other : skills .columns) :
    Drawing.Lists ((two first last different).parts skills) addition := fun step => by
  simp only [addition, List.mem_append]
  constructor
  · rintro (member | member)
    · exact ⟨_, one, member⟩
    · exact ⟨_, other, member⟩
  · rintro ⟨_ | _, _, member⟩
    · exact .inl member
    · exact .inr member

theorem lone {first last : Skill} {different : first ≠ last} {skills : Skill → Prop} {one : Skill} (only : ∀ skill, skills skill ↔ skill = one) :
    Drawing.Lists ((two first last different).parts skills) ((two first last different).part one) :=
  fun _ => ⟨fun member => ⟨one, (only one).mpr rfl, member⟩, fun ⟨skill, taken, member⟩ => (only skill).mp taken ▸ member⟩

theorem sums_alone : Drawing.Lists (sumsFirst.parts (sumsFirst.program .digitSums)) digitSums :=
  lone (one := .digitSums) (different := by decide) (by intro skill; cases skill <;> simp [program, sumsFirst, two])

theorem columns_alone : Drawing.Lists (sumsLast.parts (sumsLast.program .columns)) columns :=
  lone (one := .columns) (different := by decide) (by intro skill; cases skill <;> simp [program, sumsLast, two])

theorem known_of {automatic : Step Mark → Prop} {start sums rest : Bool} (one : ∀ step ∈ digitSums, (automatic step ↔ sums = true))
    (two : automatic firstCarry ↔ start = true) (three : ∀ step ∈ columns, step ≠ firstCarry → (automatic step ↔ rest = true)) :
    Known start sums rest (Drawing.among automatic) := by
  intro step
  refine ⟨fun member => ?_, ?_, fun member apart => ?_⟩
  · have := one step member; cases sums <;> simp_all [Drawing.among]
  · rintro rfl; cases start <;> simp_all [Drawing.among]
  · have := three step member apart; cases rest <;> simp_all [Drawing.among]

theorem first_in : firstCarry ∈ columns := by simp [columns]

theorem all_two {first last : Skill} {different : first ≠ last} : Known true true true (Drawing.among ((two first last different).parts (two first last different).all)) := by
  have both : ∀ skill, (two first last different).all skill := by
    intro skill; cases first <;> cases last <;> cases skill <;> first | exact absurd rfl different | simp [Course.all, two]
  exact known_of (fun _ member => iff_of_true ⟨.digitSums, both _, member⟩ rfl) (iff_of_true ⟨.columns, both _, first_in⟩ rfl)
    fun _ member _ => iff_of_true ⟨.columns, both _, member⟩ rfl

theorem all_one : Known true true true (Drawing.among (oneSkill.parts oneSkill.all)) := by
  have here : oneSkill.all () := by simp [Course.all, oneSkill, alone]
  exact known_of (fun _ member => iff_of_true ⟨(), here, List.mem_append_left _ member⟩ rfl)
    (iff_of_true ⟨(), here, List.mem_append_right _ first_in⟩ rfl) fun _ member _ => iff_of_true ⟨(), here, List.mem_append_right _ member⟩ rfl

theorem none_known {automatic : Step Mark → Prop} (none_ : ∀ step, ¬ automatic step) : Known false false false (Drawing.among automatic) :=
  known_of (fun _ _ => iff_of_false (none_ _) (by simp)) (iff_of_false (none_ _) (by simp)) fun _ _ _ => iff_of_false (none_ _) (by simp)

/-- After digit sums have been learned, they are automatic. -/
theorem after_sums (step : Step Mark) : sumsFirst.automatic (sumsFirst.dag.before · .columns) step ↔ step ∈ digitSums := by
  constructor
  · rintro ⟨_, ⟨rfl, _⟩, here, _⟩
    exact (sums_alone step).mpr here
  · intro member
    exact ⟨.digitSums, ⟨rfl, rfl⟩, (sums_alone step).mp member, (comesUp_iff (writing := onPaper) sums_alone).mpr (sums_meet step member)⟩

/-- After the other steps have been studied without digit sums, only the first carry is automatic, because the others never came up. -/
theorem after_columns (step : Step Mark) : sumsLast.automatic (sumsLast.dag.before · .digitSums) step ↔ step = firstCarry := by
  constructor
  · rintro ⟨_, ⟨rfl, _⟩, here, up⟩
    exact (columns_alone_meet ((columns_alone step).mpr here)).mp ((comesUp_iff (writing := onPaper) columns_alone).mp up)
  · rintro rfl
    exact ⟨.columns, ⟨rfl, rfl⟩, (columns_alone _).mp first_in, (comesUp_iff (writing := onPaper) columns_alone).mpr first_meets⟩

/-- While the rest of column addition is being learned, digit sums are automatic. -/
theorem sums_known : Known false true false (Drawing.among (sumsFirst.automatic (sumsFirst.dag.before · .columns))) :=
  known_of (fun _ member => iff_of_true ((after_sums _).mpr member) rfl)
    (iff_of_false (fun holds => disjoint ((after_sums _).mp holds) first_in) (by simp))
    fun _ member _ => iff_of_false (fun holds => disjoint ((after_sums _).mp holds) member) (by simp)

/-- The wrong way round, only the first carry is. -/
theorem first_known : Known true false false (Drawing.among (sumsLast.automatic (sumsLast.dag.before · .digitSums))) :=
  known_of (fun _ member => iff_of_false (fun holds => disjoint member ((after_columns _).mp holds ▸ first_in)) (by simp))
    (iff_of_true ((after_columns _).mpr rfl) rfl) fun _ _ apart => iff_of_false (fun holds => apart ((after_columns _).mp holds)) (by simp)

theorem oneSkill_mastered (problem : Problem) (most : Rat) : oneSkill.WhenMastered () problem most ↔
    ((3 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  rw [show 3 * size problem + 1 + carried problem = cost true true true problem by simp [cost]; omega]
  exact attention_all (one_lists (by simp [Course.all, oneSkill, alone])) (fun _ => Iff.rfl) all_one problem most

/-- Once everything is mastered, all of these take one for each mark: three in each column, the first carry, and the last carry if
there is one. -/
theorem two_mastered {first last : Skill} {different : first ≠ last} (problem : Problem) (most : Rat) :
    (two first last different).WhenMastered () problem most ↔ ((3 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  rw [show 3 * size problem + 1 + carried problem = cost true true true problem by simp [cost]; omega]
  have both : ∀ skill, (two first last different).all skill := by
    intro skill; cases first <;> cases last <;> cases skill <;> first | exact absurd rfl different | simp [Course.all, two]
  exact attention_all (two_lists (both _) (both _)) (fun _ => Iff.rfl) all_two problem most

theorem sumsFirst_mastered (problem : Problem) (most : Rat) : sumsFirst.WhenMastered () problem most ↔
    ((3 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := two_mastered problem most

/-- While it is being learned as one skill, a problem takes nine for each column. -/
theorem oneSkill_learning (problem : Problem) (most : Rat) : oneSkill.WhileLearning () problem most ↔
    ((9 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
  rw [show 9 * size problem + 2 + 3 * carried problem = cost false false false problem by simp [cost]; omega]
  have one := attention_all (one_lists (skills := oneSkill.program ()) (.inl rfl)) (fun _ => Iff.rfl)
    (none_known (automatic := oneSkill.automatic (oneSkill.dag.before · ())) (by rintro _ ⟨_, never, _⟩; exact never)) problem most
  exact ⟨fun each => one.mp (each () (.inl rfl)), fun enough _ _ => one.mpr enough⟩

/-- While the rest is being learned, after digit sums. -/
theorem columns_learning (problem : Problem) (most : Rat) : sumsFirst.Learning .columns () problem most ↔ (cost false true false problem : Rat) ≤ most :=
  attention_all (two_lists (.inr ⟨rfl, rfl⟩) (.inl rfl)) (fun _ => Iff.rfl) sums_known problem most

/-- With digit sums learned first, it takes at most seven. -/
theorem sumsFirst_learning (problem : Problem) (most : Rat) : sumsFirst.WhileLearning () problem most ↔
    ((7 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
  rw [show 7 * size problem + 2 + 3 * carried problem = cost false true false problem by simp [cost]; omega]
  refine ⟨fun each => (columns_learning _ _).mp (each .columns (.inl rfl)), fun enough skill _ => ?_⟩
  cases skill with
  | columns => exact (columns_learning _ _).mpr enough
  | digitSums =>
    refine (attention_sums sums_alone ?_ problem most).mpr ?_
    · intro step _
      simp only [Drawing.among, decide_eq_false_iff_not]
      rintro ⟨_, ⟨_, same⟩, _⟩; cases same
    · refine Rat.le_trans ?_ enough
      exact_mod_cast (by simp [cost]; omega : 3 * size problem ≤ cost false true false problem)

/-- The wrong way round, only the first carry isn't new when digit sums are learned. -/
theorem sumsLast_learning (problem : Problem) (most : Rat) : sumsLast.Learning .digitSums () problem most ↔ (cost true false false problem : Rat) ≤ most :=
  attention_all (two_lists (.inl rfl) (.inr ⟨rfl, rfl⟩)) (fun _ => Iff.rfl) first_known problem most

theorem two_right {skills : Skill → Prop} {first last : Skill} {different : first ≠ last} (one : skills .digitSums) (other : skills .columns) :
    (two first last different).Solves skills () := fun problem => right_all (two_lists one other) (fun _ => Iff.rfl) problem

theorem oneSkill_valid : oneSkill.Valid := by
  rintro ⟨⟩
  have here : oneSkill.all () := by simp [Course.all, oneSkill, alone]
  exact ⟨fun problem => right_all (one_lists (.inl rfl)) (fun _ => Iff.rfl) problem, fun problem => right_all (one_lists here) (fun _ => Iff.rfl) problem,
    fun problem => ⟨⟨_, (oneSkill_learning problem _).mpr Rat.le_refl () (.inl rfl)⟩, ⟨_, (oneSkill_mastered problem _).mpr Rat.le_refl⟩⟩⟩

theorem sumsFirst_valid : sumsFirst.Valid := by
  rintro ⟨⟩
  exact ⟨two_right (.inr ⟨rfl, rfl⟩) (.inl rfl), two_right (by simp [Course.all, sumsFirst, sumsLast, two]) (by simp [Course.all, sumsFirst, sumsLast, two]),
    fun problem => ⟨⟨_, (columns_learning problem _).mpr Rat.le_refl⟩, ⟨_, (two_mastered problem _).mpr Rat.le_refl⟩⟩⟩

theorem sumsLast_valid : sumsLast.Valid := by
  rintro ⟨⟩
  exact ⟨two_right (.inl rfl) (.inr ⟨rfl, rfl⟩), two_right (by simp [Course.all, sumsFirst, sumsLast, two]) (by simp [Course.all, sumsFirst, sumsLast, two]),
    fun problem => ⟨⟨_, (sumsLast_learning problem _).mpr Rat.le_refl⟩, ⟨_, (two_mastered problem _).mpr Rat.le_refl⟩⟩⟩

theorem size_sums : (digitSums.map (·.size)).sum = 300 := by decide +kernel
theorem size_columns : (columns.map (·.size)).sum = 233 := by decide +kernel
theorem size_addition : (addition.map (·.size)).sum = 533 := by decide +kernel

/-- There is the same to learn either way. Learning the digit sums separately leaves less for the hardest skill. -/
theorem contents : oneSkill.total = 533 ∧ oneSkill.hardest = 533 ∧ sumsFirst.total = 533 ∧ sumsFirst.hardest = 300 ∧
    sumsLast.total = 533 ∧ sumsLast.hardest = 300 := by
  simp [Course.total, Course.hardest, oneSkill, alone, sumsFirst, sumsLast, two, model, paper, size_sums, size_columns, size_addition]

/-- Learning the digit sums before the rest is better than learning column addition as one skill. -/
theorem sumsFirst_better : Better sumsFirst oneSkill := by
  obtain ⟨one, two_, three, four, _⟩ := contents
  refine ⟨sumsFirst_valid, oneSkill_valid, ⟨?_, ?_, ?_, ?_⟩, fun back => ?_⟩
  · omega
  · omega
  · intro _ problem most enough
    refine (sumsFirst_learning problem most).mpr (Rat.le_trans ?_ ((oneSkill_learning problem most).mp enough))
    exact_mod_cast (by omega : 7 * size problem + 2 + 3 * carried problem ≤ 9 * size problem + 2 + 3 * carried problem)
  · exact fun _ problem most enough => (sumsFirst_mastered problem most).mpr ((oneSkill_mastered problem most).mp enough)
  · have := back.hardest
    omega

/-- It is also better than learning the digit sums last. -/
theorem sumsFirst_better_than_last : Better sumsFirst sumsLast := by
  obtain ⟨_, _, one, two_, three, four⟩ := contents
  have last : ∀ problem most, sumsLast.WhileLearning () problem most → (cost true false false problem : Rat) ≤ most :=
    fun problem most each => (sumsLast_learning problem most).mp (each .digitSums (.inl rfl))
  refine ⟨sumsFirst_valid, sumsLast_valid, ⟨by omega, by omega, ?_, ?_⟩, fun back => ?_⟩
  · intro _ problem most each
    refine (sumsFirst_learning problem most).mpr (Rat.le_trans ?_ (last problem most each))
    have := Nat.lt_of_lt_of_le (width_pos problem.1) (Nat.le_max_left (width problem.1) (width problem.2))
    exact_mod_cast (by simp [cost, size] at *; omega : 7 * size problem + 2 + 3 * carried problem ≤ cost true false false problem)
  · exact fun _ problem most enough => (two_mastered problem most).mpr ((two_mastered problem most).mp enough)
  · have := last (0, 0) _ (back.learning () (0, 0) _ ((sumsFirst_learning (0, 0) _).mpr Rat.le_refl))
    have : cost true false false (0, 0) ≤ 7 * size (0, 0) + 2 + 3 * carried (0, 0) := by exact_mod_cast this
    have := Nat.lt_of_lt_of_le (width_pos 0) (Nat.le_max_left (width 0) (width 0))
    simp only [size, cost] at *; simp at *; omega

/-! When the edges help. Without its edge, the last skill can't add, whichever of the two comes last. -/

theorem shown_page : page (7, 8) = [((0, 0), plus), ((-1, 0), digit 7), ((-1, 1), digit 8)] := by
  have one : size (7, 8) = 1 := by simp [size, width]
  simp only [page, givenSites, finished, one]; decide +kernel

/-- Work that ends without an answer isn't right. -/
theorem stuck {program : Step Mark → Prop} {all : List (Step Mark)} (lists : Drawing.Lists program all) {count : Nat}
    (stops : let last := run all count ⟨page (7, 8), []⟩; options all last = [] ∧ last.page.at (site 0 3) = none) :
    ¬ model.right onPaper program () (7, 8) := fun right =>
  no_answer stops.2 ((right_iff (writing := onPaper) lists).mp right _ (run_reaches _ _ _) stops.1)

theorem two_justified {first last : Skill} {different : first ≠ last}
    (alone_ : ¬ model.right onPaper (· ∈ (two first last different).part last) () (7, 8)) : (two first last different).Justified := by
  intro one other edge
  have other_ : ∀ skill, skill ≠ last → skill = first := by
    intro skill apart
    cases first <;> cases last <;> cases skill <;> first | rfl | exact absurd rfl different | exact absurd rfl apart
  have both : ∀ skill, (two first last different).program last skill := fun skill =>
    (Classical.em (skill = last)).imp id fun apart => ⟨other_ skill apart, rfl⟩
  have solves := two_right (different := different) (both .digitSums) (both .columns)
  refine ⟨fun _ _ => solves, (), (7, 8), solves, fun right => absurd right fun right => alone_ ?_⟩
  have only : ∀ skill, ((two first last different).without edge).program last skill ↔ skill = last := by
    intro skill
    refine ⟨fun taken => taken.elim id fun taken => absurd ⟨taken.1.1.trans edge.1.1.symm, edge.1.2.symm⟩ taken.2, .inl⟩
  have : ((two first last different).without edge).parts (((two first last different).without edge).program last) =
      (· ∈ (two first last different).part last) := by funext step; exact propext (lone (different := different) only step).symm
  exact this ▸ right

theorem sumsFirst_justified : sumsFirst.Justified := two_justified (stuck (count := 1) (fun _ => Iff.rfl) (by rw [shown_page]; decide +kernel))

/-- The wrong way round, the edge is still better than none. -/
theorem sumsLast_justified : sumsLast.Justified := two_justified (stuck (count := 1) (fun _ => Iff.rfl) (by rw [shown_page]; decide +kernel))

/-! Three skills in a row. The middle one, writing the carries, solves no task, and the edges on both sides of it help. -/

inductive Part where
  | digitSums
  | carries
  | answers
deriving DecidableEq

def partBefore : Part → Part → Bool
  | .digitSums, .carries | .digitSums, .answers | .carries, .answers => true
  | _, _ => false

def inThree : Course model Part where
  dag := {
    vertices := [.digitSums, .carries, .answers]
    nodup := by decide
    before := fun first second => partBefore first second = true
    ends := by intro first second; cases first <;> cases second <;> simp [partBefore]
    irrefl := by intro skill; cases skill <;> simp [partBefore]
    trans := by intro first middle second; cases first <;> cases middle <;> cases second <;> simp [partBefore] }
  part := fun | .digitSums => digitSums | .carries => carries | .answers => writeAnswer
  anchor _ := .answers
  taught _ := by simp
  writing := onPaper

open Classical in
noncomputable def stepsOf (skills : Part → Prop) : List (Step Mark) :=
  (if skills .digitSums then digitSums else []) ++ (if skills .carries then carries else []) ++ if skills .answers then writeAnswer else []

theorem mem_stepsOf {skills : Part → Prop} {step : Step Mark} : step ∈ stepsOf skills ↔
    (skills .digitSums ∧ step ∈ digitSums) ∨ (skills .carries ∧ step ∈ carries) ∨ (skills .answers ∧ step ∈ writeAnswer) := by
  simp only [stepsOf, List.mem_append]
  by_cases one : skills .digitSums <;> by_cases two : skills .carries <;> by_cases three : skills .answers <;> simp [one, two, three, or_assoc]

theorem three_lists {skills : Part → Prop} : Drawing.Lists (inThree.parts skills) (stepsOf skills) := by
  intro step
  rw [mem_stepsOf]
  constructor
  · rintro (⟨taken, member⟩ | ⟨taken, member⟩ | ⟨taken, member⟩)
    · exact ⟨.digitSums, taken, member⟩
    · exact ⟨.carries, taken, member⟩
    · exact ⟨.answers, taken, member⟩
  · rintro ⟨_ | _ | _, taken, member⟩
    · exact .inl ⟨taken, member⟩
    · exact .inr (.inl ⟨taken, member⟩)
    · exact .inr (.inr ⟨taken, member⟩)

/-- With digit sums and carries, everything in both comes up. -/
theorem carries_meet {all : List (Step Mark)} (one : ∀ step ∈ digitSums, step ∈ all) (two : ∀ step ∈ carries, step ∈ all) :
    ∀ step ∈ carries, drawing.Meets all step := fun step member =>
  columns_meet (fun step inside => (List.mem_append.mp inside).elim (one step) (two step)) step ((columns_split step).mpr (.inl member))

theorem zero_page : page (0, 0) = [((0, 0), plus), ((-1, 0), digit 0), ((-1, 1), digit 0)] := by
  have one : size (0, 0) = 1 := by simp [size, width]
  simp only [page, givenSites, finished, one]; decide +kernel

theorem three_solves : inThree.Solves (inThree.program .answers) () := fun problem => by
  refine right_all three_lists (fun step => ?_) problem
  rw [mem_stepsOf, addition, List.mem_append, columns_split]
  constructor
  · rintro (⟨_, inside⟩ | ⟨_, inside⟩ | ⟨_, inside⟩)
    · exact .inl inside
    · exact .inr (.inl inside)
    · exact .inr (.inr inside)
  · rintro (inside | inside | inside)
    · exact .inl ⟨.inr rfl, inside⟩
    · exact .inr (.inl ⟨.inr rfl, inside⟩)
    · exact .inr (.inr ⟨.inl rfl, inside⟩)

/-- Without digit sums, only the first carry comes up while the carries are being learned. The rest are still new when the
answer digits are learned, so that takes more attention. -/
theorem sums_help_carries (edge : SkillModel.Cover inThree.dag .digitSums .carries) : inThree.HelpsWith edge () (0, 0) := by
  refine ⟨three_solves, fun _ => ?_⟩
  let all := digitSums ++ carries ++ writeAnswer
  have lists : ∀ {skills : Part → Prop}, skills .digitSums → skills .carries → skills .answers → Drawing.Lists (inThree.parts skills) all := by
    intro skills one two three
    have same : stepsOf skills = all := by simp [stepsOf, one, two, three, all]
    exact same ▸ three_lists
  have with_ := lists (skills := inThree.program .answers) (.inr rfl) (.inr rfl) (.inl rfl)
  have without_ := lists (skills := (inThree.without edge).program .answers) (.inr ⟨rfl, by simp⟩) (.inr ⟨rfl, by simp⟩) (.inl rfl)
  have over : OverWithin all 4 ⟨page (0, 0), []⟩ := by rw [zero_page]; decide +kernel
  have cheap : average all (fun step => decide (step ∈ digitSums ++ carries)) 4 ⟨page (0, 0), []⟩ ≤ 6 := by rw [zero_page]; decide +kernel
  have dear : ¬ average all (fun step => decide (step ∈ digitSums ++ [firstCarry])) 4 ⟨page (0, 0), []⟩ ≤ 6 := by rw [zero_page]; decide +kernel
  refine ⟨6, ?_, fun takes => dear ?_⟩
  · refine (attention_iff (writing := onPaper) with_ 6).mpr ((takes_iff over _).mpr (Rat.le_trans (average_mono (fun step known => ?_) 4 _) cheap))
    simp only [Drawing.among, decide_eq_true_eq]
    refine ⟨.carries, rfl, ?_⟩
    have member := of_decide_eq_true known
    have inside : step ∈ stepsOf (inThree.program .carries) := by
      rcases List.mem_append.mp member with inside | inside
      · exact mem_stepsOf.mpr (.inl ⟨.inr rfl, inside⟩)
      · exact mem_stepsOf.mpr (.inr (.inl ⟨.inl rfl, inside⟩))
    refine ⟨(three_lists step).mp inside, (comesUp_iff (writing := onPaper) three_lists).mpr ?_⟩
    rcases List.mem_append.mp member with inside | inside
    · exact sums_meet step inside
    · exact carries_meet (fun _ member => mem_stepsOf.mpr (.inl ⟨.inr rfl, member⟩)) (fun _ member => mem_stepsOf.mpr (.inr (.inl ⟨.inl rfl, member⟩))) step inside
  · have takes := (takes_iff over _).mp ((attention_iff (writing := onPaper) without_ 6).mp takes)
    refine Rat.le_trans (average_mono (fun step known => ?_) 4 _) takes
    simp only [Drawing.among, decide_eq_true_eq] at known
    obtain ⟨skill, before, here, up⟩ := known
    refine decide_eq_true (List.mem_append.mpr ?_)
    cases skill
    · obtain ⟨skill, taken, member⟩ := here
      rcases taken with rfl | taken
      · exact .inl member
      · have := taken.1; cases skill <;> cases this
    · have alone_ : ∀ skill, (inThree.without edge).program .carries skill → skill = .carries := by
        rintro skill (taken | taken)
        · exact taken
        · have before := taken.1; cases skill
          · exact absurd ⟨rfl, rfl⟩ taken.2
          · cases before
          · cases before
      have lists : Drawing.Lists ((inThree.without edge).parts ((inThree.without edge).program .carries)) carries := fun step =>
        ⟨fun member => ⟨.carries, .inl rfl, member⟩, fun ⟨skill, taken, member⟩ => by obtain rfl := alone_ skill taken; exact member⟩
      have member := (lists step).mpr here
      have within : ∀ step ∈ carries, step ∈ columns := fun step member => (columns_split step).mpr (.inl member)
      obtain ⟨tag, problem, work, reaches, some_⟩ := (comesUp_iff (writing := onPaper) lists).mp up
      have := (columns_alone_meet (within step member)).mp ⟨tag, problem, work, reaches_more within reaches, some_⟩
      exact .inr (by simp [this])
    · exact absurd before.1 (by simp [inThree, partBefore])

/-- Without the carries, no digit of the answer can be written. -/
theorem carries_help_answers (edge : SkillModel.Cover inThree.dag .carries .answers) : inThree.HelpsWith edge () (7, 8) := by
  refine ⟨three_solves, fun right => absurd right (stuck (all := digitSums ++ writeAnswer) (count := 1) ?_ (by rw [shown_page]; decide +kernel))⟩
  have same : stepsOf ((inThree.without edge).program .answers) = digitSums ++ writeAnswer := by
    simp [stepsOf, program, without, inThree, partBefore]
  exact same ▸ three_lists

theorem three_justified : inThree.Justified := by
  intro first second edge
  have here : partBefore first second = true := edge.1
  refine ⟨fun _ _ => three_solves, ?_⟩
  cases first <;> cases second <;> first | cases here | skip
  · exact ⟨_, _, sums_help_carries edge⟩
  · exact absurd ⟨.carries, rfl, rfl⟩ edge.2
  · exact ⟨_, _, carries_help_answers edge⟩

/-- The middle skill can't add: its program never writes an answer. -/
theorem carries_solve_nothing : ¬ inThree.Solves (inThree.program .carries) () := fun solves => by
  have stops : let last := run (digitSums ++ carries) 5 ⟨page (7, 8), []⟩; options (digitSums ++ carries) last = [] ∧ last.page.at (site 0 3) = none := by
    rw [shown_page]; decide +kernel
  have steps : Drawing.Lists (inThree.parts (inThree.program .carries)) (digitSums ++ carries) := by
    have same : stepsOf (inThree.program .carries) = digitSums ++ carries := by simp [stepsOf, program, inThree, partBefore]
    exact same ▸ three_lists
  exact no_answer stops.2 ((right_iff (writing := onPaper) steps).mp (solves (7, 8)) _ (run_reaches _ _ _) stops.1)

#print axioms sumsFirst_justified
#print axioms sumsLast_justified
#print axioms three_justified
#print axioms carries_solve_nothing
#print axioms sumsFirst_better_than_last

/-! Adding both digits and the carry in one go, without writing the sums, takes fewer marks, and there is far more to learn. -/

def inOneGo : List (Step Mark) := [firstCarry, lastCarry] ++ (List.range 10).flatMap fun first =>
  (List.range 10).flatMap fun second => (List.range 2).flatMap fun carried =>
    let seen := [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))]
    [see seen (0, 3) (digit ((first + second + carried) % 10)), see seen (-1, -1) (carry ((first + second + carried) / 10))]

theorem size_inOneGo : (inOneGo.map (·.size)).sum = 1605 := by decide +kernel

/-- The page when it is finished: the same as before, without the digit sums. -/
def direct (problem : Problem) (place : Site) : Option Mark := if place.2 = 2 then none else finished problem place

theorem direct_eq {problem : Problem} {x y : Int} (row : y ≠ 2) : direct problem (x, y) = finished problem (x, y) := by
  simp [direct, row]

def directBlanks (problem : Problem) : List Site := (blanks problem).filter (·.2 ≠ 2)

theorem directBlanks_length (problem : Problem) :
    (directBlanks problem).length = 2 * size problem + 1 + carryInto problem.1 problem.2 (size problem) := by
  have row : ∀ count (y : Int), y ≠ 2 → ((List.range count).map (site · y)).filter (·.2 ≠ 2) = (List.range count).map (site · y) :=
    fun count y other => List.filter_eq_self.mpr fun place member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; simp [site, other]
  have sums : ((List.range (size problem)).map (site · 2)).filter (·.2 ≠ 2) = [] :=
    List.filter_eq_nil_iff.mpr fun place member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; simp [site]
  have := carry_le problem.1 problem.2 (size problem)
  simp only [directBlanks, blanks, List.filter_append, row _ (-1) (by decide), row _ 3 (by decide), sums, List.length_append,
    List.length_map, List.length_range, List.length_nil]
  split <;> simp [site] <;> omega

theorem mem_inOneGo {step : Step Mark} : step ∈ inOneGo ↔ step = firstCarry ∨ step = lastCarry ∨
    ∃ first < 10, ∃ second < 10, ∃ carried < 2,
      step = see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))] (0, 3)
        (digit ((first + second + carried) % 10)) ∨
      step = see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))] (-1, -1)
        (carry ((first + second + carried) / 10)) := by
  simp only [inOneGo, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range, or_assoc]

theorem direct_fills (problem : Problem) : Completes inOneGo (page problem) (direct problem) (directBlanks problem) := by
  have right : ∀ sees target mark, see sees target mark ∈ inOneGo → ∀ now, Midway (page problem) now (direct problem) → ∀ place,
      (∀ look ∈ sees, now.at (shift place look.1) = look.2) →
      direct problem (shift place target) = some mark ∧
      ∀ far, (far, none) ∈ sees → direct problem (shift place far) = none := by
    rintro sees target mark member now ⟨becomes, kept⟩ ⟨x, y⟩ seen
    have becomes : ∀ site mark, now.at site = some mark → finished problem site = some mark := fun site mark here => by
      have := becomes _ _ here
      unfold direct at this; split at this <;> simp_all
    rcases mem_inOneGo.mp member with same | same | ⟨first, _, second, _, carried, _, same | same⟩ <;>
      (obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen)
    · obtain ⟨rfl, rfl⟩ := of_plus (becomes _ _ seen)
      exact ⟨(direct_eq (by decide)).trans (at_carry (x := -1) (by omega) (by simp)), by simp⟩
    · obtain ⟨one, two⟩ := seen
      obtain ⟨left, row, small, carried⟩ := of_carry (becomes _ _ one)
      obtain rfl : y = 0 := by omega
      have last : (-1 - x).toNat = size problem := by
        refine Nat.le_antisymm small (Nat.le_of_not_lt fun small => ?_)
        have shown : (page problem).at (x, 0) = _ := (given_at x 0).trans (ite_eq_left (.inr ⟨left, small, .inl rfl⟩))
        rw [at_first left small] at shown
        simp [kept _ _ shown] at two
      constructor
      · simp only [shift, Int.add_zero, Int.zero_add]
        rw [direct_eq (by decide), at_last left last, ite_eq_left (by rw [← last]; exact carried.symm)]
      · intro far member
        simp at member; subst member
        simp only [shift, Int.add_zero]
        rw [direct_eq (by decide)]
        exact (at_top last).resolve_right (by omega)
    all_goals
      obtain ⟨one, two, three⟩ := seen
      have one := of_digit (becomes _ _ one)
      have two := of_digit (becomes _ _ two)
      obtain ⟨left, row, small, carried⟩ := of_carry (becomes _ _ three)
      obtain rfl : y = 0 := by omega
      have small : (-1 - x).toNat < size problem := by omega
      obtain rfl : first = digitOf problem.1 (-1 - x).toNat := by omega
      obtain rfl : second = digitOf problem.2 (-1 - x).toNat := by omega
      subst carried
      refine ⟨?_, by simp⟩
      simp only [shift, Int.add_zero, Int.zero_add]
      rw [direct_eq (by decide)]
    · exact at_answer left small
    · rw [at_carry (by omega) (by omega)]
      have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
      rw [next, carryInto]
  refine ⟨?_, fun sees target mark member now midway place seen _ => right sees target mark member now midway place seen, ?_,
    (blanks_nodup problem).filter _, ?_, ?_⟩
  · intro step member
    rcases mem_inOneGo.mp member with rfl | rfl | ⟨_, _, _, _, _, _, rfl | rfl⟩ <;> exact ⟨_, _, _, _, _, rfl⟩
  · rintro ⟨x, y⟩ mark here
    rw [given_at] at here
    split at here
    · rwa [direct_eq (by omega)]
    · simp at here
  · rintro ⟨x, y⟩
    simp only [directBlanks, List.mem_filter, ((fills (fun _ => Iff.rfl) problem).listed (x, y)), direct]
    by_cases row : y = 2 <;> simp [row]
  · intro now ⟨becomes, kept⟩ ⟨⟨x, y⟩, member, empty⟩
    have fits : ∀ {sees target mark}, see sees target mark ∈ inOneGo → ∀ place,
        (∀ look ∈ sees, now.at (shift place look.1) = look.2) → now.at (shift place target) = none →
        ∃ sees target mark place, see sees target mark ∈ inOneGo ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
          now.at (shift place target) = none := fun member place seen blank => ⟨_, _, _, place, member, seen, blank⟩
    have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
    have digits : ∀ number place, digitOf number place < 10 := digit_lt
    have first : ∀ column : Nat, column < size problem → now.at (-1 - column, 0) = some (digit (digitOf problem.1 column)) :=
      fun column small => kept _ _ (((given_at _ _).trans (ite_eq_left (.inr ⟨by omega, by omega, .inl rfl⟩))).trans
        ((at_first (by omega) (by omega)).trans (by rw [back])))
    have second : ∀ column : Nat, column < size problem → now.at (-1 - column, 1) = some (digit (digitOf problem.2 column)) :=
      fun column small => kept _ _ (((given_at _ _).trans (ite_eq_left (.inr ⟨by omega, by omega, .inr rfl⟩))).trans
        ((at_second (by omega) (by omega)).trans (by rw [back])))
    have start : now.at (0, 0) = some plus := kept _ _ ((given_at 0 0).trans (ite_eq_left (.inl ⟨rfl, rfl⟩)))
    have full : ∀ column : Nat, column ≤ size problem → now.at (-1 - column, -1) ≠ none →
        now.at (-1 - column, -1) = some (carry (carryInto problem.1 problem.2 column)) := by
      intro column small there
      cases here : now.at (-1 - (column : Int), -1) with
      | none => exact absurd here there
      | some mark =>
        have := becomes _ _ here
        rw [direct_eq (by decide), at_carry (by omega) (by omega), back] at this
        exact this.symm
    have column_ : ∀ column : Nat, column < size problem → now.at (-1 - column, -1) ≠ none →
        ∀ look ∈ [((0, 0), some (digit (digitOf problem.1 column))), ((0, 1), some (digit (digitOf problem.2 column))),
          ((0, -1), some (carry (carryInto problem.1 problem.2 column)))], now.at (shift (-1 - column, 0) look.1) = look.2 := by
      intro column small there
      simpa [shift] using ⟨first column small, second column small, full column (by omega) there⟩
    have few : ∀ column, carryInto problem.1 problem.2 column < 2 := fun column => by
      have := carry_le problem.1 problem.2 column; omega
    /- If a carry is missing, the first missing one can be written. -/
    by_cases carries : ∀ column : Nat, column ≤ size problem → now.at (-1 - column, -1) ≠ none
    · obtain ⟨member, row⟩ := List.mem_filter.mp member
      simp only [ne_eq, decide_eq_true_eq] at row
      obtain ⟨left, member⟩ := mem_blanks.mp member
      have same : (-1 - (((-1 - x).toNat : Nat) : Int)) = x := by omega
      rcases member with ⟨rfl, small⟩ | ⟨rfl | rfl, small⟩ | ⟨rfl, last, carried⟩
      · have := carries _ small; rw [same] at this; exact absurd empty this
      · exact absurd rfl row
      · exact fits (mem_inOneGo.mpr (.inr (.inr ⟨_, digits _ _, _, digits _ _, _, few _, .inl rfl⟩))) _
          (column_ _ small (carries _ (by omega))) (by simp only [shift, same, Int.add_zero, Int.zero_add]; exact empty)
      · have one := full _ (Nat.le_of_eq last) (carries _ (Nat.le_of_eq last))
        rw [same, last, carried] at one
        have two : now.at (x, 0) = none := by
          cases here : now.at (x, 0) with
          | none => rfl
          | some mark =>
            have := becomes _ _ here
            rw [direct_eq (by decide)] at this
            rcases at_top (problem := problem) last with none_ | zero
            · simp [none_] at this
            · omega
        exact fits (sees := [((0, -1), some (carry 1)), ((0, 0), none)]) (mem_inOneGo.mpr (.inr (.inl rfl))) (x, 0)
          (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
    · simp only [Classical.not_forall, Decidable.not_not] at carries
      obtain ⟨column, small, empty⟩ := carries
      induction column with
      | zero =>
        exact fits (sees := [((0, 0), some plus)]) (mem_inOneGo.mpr (.inl rfl)) (0, 0) (by simpa [shift] using start)
              (by simpa [shift] using empty)
      | succ column ih =>
        by_cases earlier : now.at (-1 - (column : Int), -1) = none
        · exact ih (by omega) earlier
        · refine fits (mem_inOneGo.mpr (.inr (.inr ⟨_, digits _ _, _, digits _ _, _, few _, .inr rfl⟩))) _
            (column_ column (by omega) earlier) ?_
          have next : (-1 - (column : Int) + -1, (0 : Int) + -1) = (-1 - ((column + 1 : Nat) : Int), -1) := by ext <;> simp <;> omega
          simp only [shift, next]
          exact empty

/-- All of column addition as one skill, without writing the digit sums. -/
def withoutSums : Course model Unit := { oneSkill with part := fun _ => inOneGo }

theorem direct_lists {skills : Unit → Prop} (some_ : skills ()) : Drawing.Lists (withoutSums.parts skills) inOneGo := fun _ =>
  ⟨fun member => ⟨(), some_, member⟩, fun ⟨_, _, member⟩ => member⟩

/-- It adds numbers of any length. -/
theorem direct_right {skills : Unit → Prop} (some_ : skills ()) (problem : Problem) :
    model.right onPaper (withoutSums.parts skills) () problem := by
  refine (right_iff (writing := onPaper) (direct_lists some_)).mpr fun last reaches over => ?_
  have ends := (direct_fills problem).ends reaches over
  obtain ⟨digits, row, total, some_, small⟩ := row problem
  refine answers (fun place this here => ?_) (fun column => ?_) total some_ small
  · rw [ends] at here
    unfold direct at here; split at here
    · cases here
    · exact finished_drawn here
  · rw [ends]; exact (direct_eq (by decide)).trans (row column)

/-- Once it is mastered, a problem takes two marks for each column, the first carry, and the last carry if there is one. -/
theorem withoutSums_mastered (problem : Problem) (most : Rat) : withoutSums.WhenMastered () problem most ↔
    ((2 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  have here : withoutSums.all () := by simp [Course.all, withoutSums, oneSkill, alone]
  have lists := direct_lists here
  refine (attention_iff lists most).trans (((direct_fills problem).takes (price := fun _ => 0) (fun _ _ _ _ _ =>
    recognizing_automatic fun step member => ?_) most).trans ?_)
  · simp only [Drawing.among, decide_eq_true_eq]; exact (lists step).mp member
  · rw [sum_const _ 1 _ fun _ _ => rfl, directBlanks_length]; simp [carried]

/-- What recognizing a new step costs at each place. -/
def directPrice (problem : Problem) (place : Site) : Nat :=
  if place = site 0 (-1) then 1 else if place = site (size problem) 3 then 2 else 3

theorem direct_priced (problem : Problem) {automatic : Step Mark → Bool} (new : ∀ step ∈ inOneGo, automatic step = false) :
    Completes.Priced inOneGo automatic (page problem) (direct problem) (directPrice problem) := by
  rintro now ⟨becomes, kept⟩ target this can
  refine recognizing_eq can fun step member offers => ?_
  rw [new step member]
  have becomes : ∀ site mark, now.at site = some mark → finished problem site = some mark := fun site mark here => by
    have := becomes _ _ here
    unfold direct at this; split at this <;> simp_all
  rcases mem_inOneGo.mp member with rfl | rfl | ⟨first, _, second, _, carried, _, rfl | rfl⟩ <;>
    obtain ⟨⟨x, y⟩, seen, _, same⟩ := see_acts.mp offers <;>
    simp only [Act.mk.injEq, Done.written.injEq, true_and] at same <;>
    obtain ⟨rfl, _⟩ := same <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
  · obtain ⟨rfl, rfl⟩ := of_plus (becomes _ _ seen)
    simp [directPrice, shift, Step.cue, see, firstCarry, site]
  · obtain ⟨left, row, small, _⟩ := of_carry (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    have last : (-1 - x).toNat = size problem := by
      refine Nat.le_antisymm small (Nat.le_of_not_lt fun small => ?_)
      have shown : (page problem).at (x, 0) = _ := (given_at x 0).trans (ite_eq_left (.inr ⟨left, small, .inl rfl⟩))
      rw [at_first left small] at shown
      simp [kept _ _ shown] at seen
    have : x = -1 - (size problem : Int) := by omega
    subst this
    simp [directPrice, shift, Step.cue, see, lastCarry, site]
  all_goals
    obtain ⟨left, small, row⟩ : x < 0 ∧ (-1 - x).toNat < size problem ∧ y = 0 := by
      have one := of_digit (becomes _ _ seen.1)
      have two := of_digit (becomes _ _ seen.2.1)
      have three := of_carry (becomes _ _ seen.2.2)
      omega
    subst row
    have one : ¬ x = -1 - (size problem : Int) := by omega
    have two : ¬ x + -1 = -1 := by omega
    simp [directPrice, shift, Step.cue, see, site, one, two]

theorem direct_sum (problem : Problem) :
    ((directBlanks problem).map fun place => 1 + directPrice problem place).sum = 8 * size problem + 2 + 3 * carried problem := by
  have row : ∀ count (y : Int), y ≠ 2 → ((List.range count).map (site · y)).filter (·.2 ≠ 2) = (List.range count).map (site · y) :=
    fun count y other => List.filter_eq_self.mpr fun place member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; simp [site, other]
  have sums : ((List.range (size problem)).map (site · 2)).filter (·.2 ≠ 2) = [] :=
    List.filter_eq_nil_iff.mpr fun place member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; simp [site]
  have few := carry_le problem.1 problem.2 (size problem)
  have row3 : (((List.range (size problem)).map (site · 3)).map fun place => 1 + directPrice problem place).sum = size problem * 4 := by
    rw [sum_const _ 4]
    · simp
    · intro place member; obtain ⟨column, small, rfl⟩ := List.mem_map.mp member
      have := List.mem_range.mp small
      have : ¬ (-1 - (column : Int) = -1 - (size problem : Int)) := by omega
      simp [directPrice, site, this]
  have row1 : (((List.range (size problem + 1)).map (site · (-1))).map fun place => 1 + directPrice problem place).sum = 2 + size problem * 4 := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.map_map, List.map_map, sum_const _ 4]
    · simp [directPrice]
    · intro place _
      have : ¬ (-1 - ((place : Int) + 1) = -1) := by omega
      simp [directPrice, site, this]
  simp only [directBlanks, blanks, List.filter_append, row _ (-1) (by decide), row _ 3 (by decide), sums, List.append_nil, List.map_append,
    List.sum_append_nat, row1, row3, carried]
  split
  · rename_i one; rw [one]; simp [site, directPrice]; omega
  · rename_i none_; rw [show carryInto problem.1 problem.2 (size problem) = 0 by omega]; simp; omega

/-- While it is being learned, each of the two marks in a column takes four. -/
theorem withoutSums_learning (problem : Problem) (most : Rat) : withoutSums.WhileLearning () problem most ↔
    ((8 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
  have one : withoutSums.Learning () () problem most ↔ ((8 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
    refine (attention_iff (direct_lists (skills := withoutSums.program ()) (.inl rfl)) most).trans
      (((direct_fills problem).takes (direct_priced problem ?_) most).trans (by rw [direct_sum]))
    intro step _
    simp only [Drawing.among, decide_eq_false_iff_not]
    rintro ⟨_, never, _⟩; exact never
  exact ⟨fun each => one.mp (each () (.inl rfl)), fun enough _ _ => one.mpr enough⟩

theorem withoutSums_valid : withoutSums.Valid := by
  rintro ⟨⟩
  have here : withoutSums.all () := by simp [Course.all, withoutSums, oneSkill, alone]
  have lists := direct_lists (skills := withoutSums.program ()) (.inl rfl)
  exact ⟨direct_right (.inl rfl), direct_right here, fun problem =>
    ⟨⟨_, (attention_iff lists _).mpr ((takes_iff (direct_fills problem).over_within _).mpr Rat.le_refl)⟩,
      ⟨_, (withoutSums_mastered problem _).mpr Rat.le_refl⟩⟩⟩

theorem withoutSums_total : withoutSums.total = 1605 := by
  simp [Course.total, withoutSums, oneSkill, alone, model, paper, size_inOneGo]

/-- Less to learn on one side, and less attention on the other. -/
theorem sums_tradeoff : TradesOff withoutSums sumsFirst := by
  refine ⟨withoutSums_valid, sumsFirst_valid, fun better => ?_, fun better => ?_⟩
  · have : withoutSums.total ≤ sumsFirst.total := better.total
    rw [withoutSums_total, contents.2.2.1] at this; omega
  · have := (sumsFirst_mastered (0, 0) _).mp (better.mastered () (0, 0) _ ((withoutSums_mastered (0, 0) _).mpr Rat.le_refl))
    have : 3 * size (0, 0) + 1 + carried (0, 0) ≤ 2 * size (0, 0) + 1 + carried (0, 0) := by exact_mod_cast this
    have := Nat.lt_of_lt_of_le (width_pos 0) (Nat.le_max_left (width 0) (width 0))
    simp only [size] at *; omega

/-- On long enough numbers, whatever more there is to learn is repaid on every single problem. -/
theorem withoutSums_outpaces : Outpaces withoutSums sumsFirst := by
  refine ⟨withoutSums_valid, sumsFirst_valid, fun few => ?_, fun lead => ?_⟩
  · let most := (few.map fun problem => problem.2.1).sum
    refine ⟨⟨(), (most + 1, 0)⟩, fun member => ?_⟩
    have : ∀ list : List Nat, ∀ item ∈ list, item ≤ list.sum := by
      intro list; induction list with
      | nil => simp
      | cons first rest ih =>
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · simp
        · have := ih item member; simp; omega
    have := this (few.map fun problem => problem.2.1) (most + 1) (List.mem_map.mpr ⟨⟨(), (most + 1, 0)⟩, member, rfl⟩)
    simp only [most] at this; omega
  · let long := lead.ceil.toNat
    refine ⟨(List.range (10 ^ long)).flatMap fun first => (List.range (10 ^ long)).map fun second => ⟨(), (first, second)⟩, ?_⟩
    rintro ⟨⟩ ⟨first, second⟩ large most enough
    have wide : long < size (first, second) := by
      refine Nat.lt_of_not_le fun small => large ?_
      have fits : ∀ number, width number ≤ size (first, second) → number < 10 ^ long := fun number less =>
        Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (by decide) (Nat.le_trans less small))
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨first, fits _ (Nat.le_max_left _ _), second, fits _ (Nat.le_max_right _ _), rfl⟩
    refine (withoutSums_mastered _ _).mpr ?_
    have enough := (sumsFirst_mastered _ _).mp enough
    have near : lead ≤ (lead.ceil : Rat) := Rat.le_ceil
    have up : (lead.ceil : Rat) ≤ ((long : Int) : Rat) := by exact_mod_cast Int.self_le_toNat _
    have wide : ((long : Int) : Rat) ≤ (size (first, second) : Rat) := by exact_mod_cast Nat.le_of_lt wide
    push_cast at enough ⊢
    grind

#print axioms sumsFirst_better
#print axioms sums_tradeoff
#print axioms withoutSums_outpaces
end Ink.ColumnAddition
