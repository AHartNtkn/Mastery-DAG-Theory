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

/-- Whether digit sums are automatic, and whether the other steps are. -/
def Known (sums rest : Bool) (automatic : Step Mark → Bool) : Prop :=
  ∀ step, (step ∈ digitSums → automatic step = sums) ∧ (step ∈ columns → automatic step = rest)

/-- What recognizing the step that fills each place costs. -/
def price (sums rest : Bool) (place : Site) : Nat :=
  if place.2 = 2 then (if sums then 0 else 2) else if place = site 0 (-1) then (if rest then 0 else 1) else (if rest then 0 else 2)

theorem priced {all : List (Step Mark)} (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) {sums rest : Bool}
    {automatic : Step Mark → Bool} (known : Known sums rest automatic) :
    Completes.Priced all automatic (page problem) (finished problem) (price sums rest) := by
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
    rw [(known _).2 (by simp [columns])]
    simp [price, shift, Step.cue, see, firstCarry, site]
  · obtain ⟨left, row, _⟩ := of_carry (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2 (by simp [columns])]
    simp [price, shift, Step.cue, see, lastCarry, site]
  · obtain ⟨left, row, _⟩ := of_sum (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2 (by simp only [columns, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨value, by assumption, carried, by assumption, by simp⟩)]
    simp [price, shift, Step.cue, see, writeDigit, site]
  · obtain ⟨left, row, _⟩ := of_sum (becomes _ _ seen.1)
    obtain rfl : y = 0 := by omega
    rw [(known _).2 (by simp only [columns, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨value, by assumption, carried, by assumption, by simp⟩)]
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
def cost (sums rest : Bool) (problem : Problem) : Nat :=
  size problem * (if sums then 1 else 3) + (if rest then 1 else 2) + (2 * size problem + carried problem) * (if rest then 1 else 3)

theorem sum_price (sums rest : Bool) (problem : Problem) :
    ((blanks problem).map fun place => 1 + price sums rest place).sum = cost sums rest problem := by
  have few := carry_le problem.1 problem.2 (size problem)
  have row2 : (((List.range (size problem)).map (site · 2)).map fun place => 1 + price sums rest place).sum = size problem * (if sums then 1 else 3) := by
    rw [sum_const _ (if sums then 1 else 3)]
    · simp
    · intro place member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; cases sums <;> simp [price, site]
  have row3 : (((List.range (size problem)).map (site · 3)).map fun place => 1 + price sums rest place).sum = size problem * (if rest then 1 else 3) := by
    rw [sum_const _ (if rest then 1 else 3)]
    · simp
    · intro place member; obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; cases rest <;> simp [price, site]
  have row1 : (((List.range (size problem + 1)).map (site · (-1))).map fun place => 1 + price sums rest place).sum =
      (if rest then 1 else 2) + size problem * (if rest then 1 else 3) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.map_map, List.map_map, sum_const _ (if rest then 1 else 3)]
    · cases rest <;> simp [price, site]
    · intro place _
      have : ¬ (-1 - ((place : Int) + 1) = -1) := by omega
      cases rest <;> simp [price, site, this]
  simp only [blanks, List.map_append, List.sum_append_nat, row1, row2, row3, cost, carried]
  have : ((if carryInto problem.1 problem.2 (size problem) = 1 then [site (size problem) 3] else []).map fun place => 1 + price sums rest place).sum =
      carryInto problem.1 problem.2 (size problem) * (if rest then 1 else 3) := by
    split
    · rename_i one; rw [one]; cases rest <;> simp [price, site]
    · rename_i none_; rw [show carryInto problem.1 problem.2 (size problem) = 0 by omega]; simp
  rw [this]
  cases sums <;> cases rest <;> simp <;> omega

section Programs

variable {program automatic : List (Step Mark) → Prop} {all : List (Step Mark)}

theorem right_all (lists : Drawing.Lists program all) (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) :
    drawing.model.right program () problem := by
  refine (Drawing.right_iff lists).mpr fun last reaches over => ?_
  have ends := (fills same problem).ends reaches over
  obtain ⟨digits, row, total, some_, small⟩ := row problem
  exact answers (fun place this here => finished_drawn (by rwa [ends] at here)) (ends ▸ row) total some_ small

theorem attention_all (lists : Drawing.Lists program all) (same : ∀ step, step ∈ all ↔ step ∈ addition) {sums rest : Bool}
    (known : Known sums rest (Drawing.among automatic)) (problem : Problem) (most : Rat) :
    drawing.model.attention automatic program () problem most ↔ (cost sums rest problem : Rat) ≤ most := by
  rw [Drawing.attention_iff lists]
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
theorem attention_sums {program automatic : List (Step Mark) → Prop} (lists : Drawing.Lists program digitSums)
    (new : ∀ step ∈ digitSums, Drawing.among automatic step = false) (problem : Problem) (most : Rat) :
    drawing.model.attention automatic program () problem most ↔ ((3 * size problem : Nat) : Rat) ≤ most := by
  rw [Drawing.attention_iff lists]
  have cues : ∀ step ∈ digitSums, step.cue = 2 := by decide +kernel
  have := (sums_fill problem).takes (automatic := Drawing.among automatic) (price := fun _ => 2)
    (fun now _ place this can => recognizing_eq can fun step member _ => by rw [new step member, cues step member]; rfl) most
  refine this.trans ?_
  rw [sum_const _ 3 _ fun _ _ => rfl]; simp [Nat.mul_comm]

/-! Two DAGs for addition. -/

def alone : SkillModel.MasteryDAG Unit where
  vertices := [()]
  nodup := by simp
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp

/-- All of column addition as one skill. -/
def oneSkill : Mastery.Course Unit (List (Step Mark)) Unit := ⟨alone, fun _ => addition, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

inductive Skill where
  | digitSums
  | columns
deriving DecidableEq

/-- Digit sums first, and then the rest of column addition. -/
def sumsFirst : Mastery.Course Unit (List (Step Mark)) Skill where
  dag := {
    vertices := [.digitSums, .columns]
    nodup := by simp
    before := fun first second => first = .digitSums ∧ second = .columns
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; cases same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; cases same }
  part := fun | .digitSums => digitSums | .columns => columns
  anchor _ := .columns
  taught _ := by simp

theorem one_lists {skills : Unit → Prop} (some_ : skills ()) : Drawing.Lists (oneSkill.parts skills) addition := fun step =>
  ⟨fun member => ⟨_, ⟨(), some_, rfl⟩, member⟩, fun ⟨_, ⟨_, _, same⟩, member⟩ => by subst same; exact member⟩

theorem two_lists {skills : Skill → Prop} (one : skills .digitSums) (two : skills .columns) :
    Drawing.Lists (sumsFirst.parts skills) addition := fun step => by
  simp only [addition, List.mem_append]
  constructor
  · rintro (member | member)
    · exact ⟨_, ⟨_, one, rfl⟩, member⟩
    · exact ⟨_, ⟨_, two, rfl⟩, member⟩
  · rintro ⟨_, ⟨_ | _, _, rfl⟩, member⟩
    · exact .inl member
    · exact .inr member

theorem known_of {automatic : List (Step Mark) → Prop} {sums rest : Bool}
    (one : ∀ step ∈ digitSums, ((∃ part, automatic part ∧ step ∈ part) ↔ sums = true))
    (two : ∀ step ∈ columns, ((∃ part, automatic part ∧ step ∈ part) ↔ rest = true)) : Known sums rest (Drawing.among automatic) := by
  intro step
  constructor
  · intro member; have := one step member; cases sums <;> simp_all [Drawing.among]
  · intro member; have := two step member; cases rest <;> simp_all [Drawing.among]

theorem all_two : Known true true (Drawing.among (sumsFirst.parts sumsFirst.all)) :=
  known_of (fun _ member => iff_of_true ⟨_, ⟨.digitSums, by simp [Mastery.Course.all, sumsFirst], rfl⟩, member⟩ rfl)
    fun _ member => iff_of_true ⟨_, ⟨.columns, by simp [Mastery.Course.all, sumsFirst], rfl⟩, member⟩ rfl

theorem all_one : Known true true (Drawing.among (oneSkill.parts oneSkill.all)) := by
  have here : oneSkill.all () := by simp [Mastery.Course.all, oneSkill, alone]
  exact known_of (fun _ member => iff_of_true ⟨_, ⟨(), here, rfl⟩, List.mem_append_left _ member⟩ rfl)
    fun _ member => iff_of_true ⟨_, ⟨(), here, rfl⟩, List.mem_append_right _ member⟩ rfl

/-- While the rest of column addition is being learned, digit sums are automatic. -/
theorem sums_known {before : Skill → Prop} (one : before .digitSums) (two : ¬ before .columns) :
    Known true false (Drawing.among (sumsFirst.parts before)) := by
  refine known_of (fun _ member => iff_of_true ⟨_, ⟨.digitSums, one, rfl⟩, member⟩ rfl) fun step member => iff_of_false ?_ (by simp)
  rintro ⟨_, ⟨_ | _, holds, rfl⟩, inside⟩
  · exact disjoint inside member
  · exact two holds

theorem none_known {Any : Type} {course : Mastery.Course Unit (List (Step Mark)) Any} {before : Any → Prop} (none_ : ∀ skill, ¬ before skill) :
    Known false false (Drawing.among (course.parts before)) :=
  known_of (fun _ _ => iff_of_false (by rintro ⟨_, ⟨_, holds, _⟩, _⟩; exact none_ _ holds) (by simp))
    fun _ _ => iff_of_false (by rintro ⟨_, ⟨_, holds, _⟩, _⟩; exact none_ _ holds) (by simp)

open Mastery Course

/-- A plan is one of these DAGs, with paper and mind as its model of computation. -/
noncomputable def plan {Any : Type} (course : Course Unit (List (Step Mark)) Any) : Plan (fun _ : Unit => Problem) (List (Step Mark)) Any :=
  ⟨drawing.model, course⟩

theorem oneSkill_valid : (plan oneSkill).Valid := by
  rintro ⟨⟩ problem
  have one := one_lists (skills := oneSkill.program ()) (.inl rfl)
  have two := one_lists (skills := oneSkill.all) (by simp [Course.all, oneSkill, alone])
  exact ⟨⟨_, right_all one (fun _ => Iff.rfl) problem, (attention_all one (fun _ => Iff.rfl) (none_known (by simp)) problem _).mpr Rat.le_refl⟩,
    ⟨_, right_all two (fun _ => Iff.rfl) problem, (attention_all two (fun _ => Iff.rfl) all_one problem _).mpr Rat.le_refl⟩⟩

theorem columns_program : sumsFirst.program .columns .digitSums ∧ sumsFirst.program .columns .columns := ⟨.inr ⟨rfl, rfl⟩, .inl rfl⟩
theorem both : sumsFirst.all .digitSums ∧ sumsFirst.all .columns := by simp [Course.all, sumsFirst]

theorem sumsFirst_solves (problem : Problem) : sumsFirst.Learning drawing.model .columns (sumsFirst.program .columns) () problem (cost true false problem) :=
  have lists := two_lists columns_program.1 columns_program.2
  ⟨right_all lists (fun _ => Iff.rfl) problem, (attention_all lists (fun _ => Iff.rfl)
    (sums_known ⟨columns_program.1, by simp⟩ (by simp)) problem _).mpr Rat.le_refl⟩

theorem sumsFirst_valid : (plan sumsFirst).Valid := by
  rintro ⟨⟩ problem
  have two := two_lists both.1 both.2
  exact ⟨⟨_, sumsFirst_solves problem⟩,
    ⟨_, right_all two (fun _ => Iff.rfl) problem, (attention_all two (fun _ => Iff.rfl) all_two problem _).mpr Rat.le_refl⟩⟩

/-- Once everything is mastered, both take one for each mark: three in each column, the first carry, and the last carry if there
is one. -/
theorem oneSkill_mastered (problem : Problem) (most : Rat) : oneSkill.WhenMastered drawing.model () problem most ↔
    ((3 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  rw [show 3 * size problem + 1 + carried problem = cost true true problem by simp [cost]; omega]
  exact attention_all (one_lists (by simp [Course.all, oneSkill, alone])) (fun _ => Iff.rfl) all_one problem most

theorem sumsFirst_mastered (problem : Problem) (most : Rat) : sumsFirst.WhenMastered drawing.model () problem most ↔
    ((3 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  rw [show 3 * size problem + 1 + carried problem = cost true true problem by simp [cost]; omega]
  exact attention_all (two_lists both.1 both.2) (fun _ => Iff.rfl) all_two problem most

/-- While it is being learned as one skill, a problem takes nine for each column. -/
theorem oneSkill_learning (problem : Problem) (most : Rat) : oneSkill.WhileLearning drawing.model () problem most ↔
    ((9 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
  rw [show 9 * size problem + 2 + 3 * carried problem = cost false false problem by simp [cost]; omega]
  have one := attention_all (one_lists (skills := oneSkill.program ()) (.inl rfl)) (fun _ => Iff.rfl)
    (none_known (course := oneSkill) (before := (oneSkill.dag.before · ())) fun _ => id) problem most
  exact ⟨fun each => one.mp (each () (.inl rfl)), fun enough _ _ => one.mpr enough⟩

/-- With digit sums learned first, it takes at most seven. -/
theorem sumsFirst_learning (problem : Problem) (most : Rat) : sumsFirst.WhileLearning drawing.model () problem most ↔
    ((7 * size problem + 2 + 3 * carried problem : Nat) : Rat) ≤ most := by
  rw [show 7 * size problem + 2 + 3 * carried problem = cost true false problem by simp [cost]; omega]
  have two := attention_all (two_lists columns_program.1 columns_program.2) (fun _ => Iff.rfl)
    (sums_known (before := (sumsFirst.dag.before · .columns)) ⟨rfl, rfl⟩ (by rintro ⟨same, _⟩; cases same)) problem most
  refine ⟨fun each => two.mp (each .columns (.inl rfl)), fun enough skill _ => ?_⟩
  cases skill with
  | columns => exact two.mpr enough
  | digitSums =>
    refine (attention_sums (fun step => ⟨fun member => ⟨_, ⟨.digitSums, .inl rfl, rfl⟩, member⟩, ?_⟩) ?_ problem most).mpr ?_
    · rintro ⟨_, ⟨_, rfl | ⟨_, same⟩, rfl⟩, member⟩
      · exact member
      · cases same
    · intro step _
      simp only [Drawing.among, decide_eq_false_iff_not]
      rintro ⟨_, ⟨_, ⟨_, same⟩, _⟩, _⟩; cases same
    · refine Rat.le_trans ?_ enough
      exact_mod_cast (by simp [cost]; omega : 3 * size problem ≤ cost true false problem)

theorem size_sums : (digitSums.map (·.size)).sum = 300 := by decide +kernel
theorem size_columns : (columns.map (·.size)).sum = 233 := by decide +kernel
theorem size_addition : (addition.map (·.size)).sum = 533 := by decide +kernel

/-- There is the same to learn either way. Learning the digit sums first leaves less for the hardest skill. -/
theorem contents : oneSkill.total drawing.model = 533 ∧ oneSkill.hardest drawing.model = 533 ∧
    sumsFirst.total drawing.model = 533 ∧ sumsFirst.hardest drawing.model = 300 := by
  simp [Course.total, Course.hardest, oneSkill, alone, sumsFirst, Drawing.model, size_sums, size_columns, size_addition]

/-- Learning the digit sums before the rest is better than learning column addition as one skill. -/
theorem sumsFirst_better : Better (plan sumsFirst) (plan oneSkill) := by
  obtain ⟨one, two, three, four⟩ := contents
  refine ⟨sumsFirst_valid, oneSkill_valid, ⟨?_, ?_, ?_, ?_⟩, fun back => ?_⟩
  · exact Nat.le_of_eq (three.trans one.symm)
  · change sumsFirst.hardest drawing.model ≤ oneSkill.hardest drawing.model; omega
  · intro _ problem most enough
    refine (sumsFirst_learning problem most).mpr (Rat.le_trans ?_ ((oneSkill_learning problem most).mp enough))
    exact_mod_cast (by omega : 7 * size problem + 2 + 3 * carried problem ≤ 9 * size problem + 2 + 3 * carried problem)
  · exact fun _ problem most enough => (sumsFirst_mastered problem most).mpr ((oneSkill_mastered problem most).mp enough)
  · have : oneSkill.hardest drawing.model ≤ sumsFirst.hardest drawing.model := back.hardest
    omega

/-! The edge from digit sums. Without either skill, 7 + 8 gets no answer. -/

theorem shown_page : page (7, 8) = [((0, 0), plus), ((-1, 0), digit 7), ((-1, 1), digit 8)] := by
  have one : size (7, 8) = 1 := by simp [size, width]
  simp only [page, givenSites, finished, one]; decide +kernel

theorem fails {program : List (Step Mark) → Prop} {all : List (Step Mark)} (lists : Drawing.Lists program all)
    (stops : let last := run all 3 ⟨page (7, 8), []⟩; options all last = [] ∧ last.page.at (site 0 3) = none) :
    ¬ drawing.model.right program () (7, 8) := fun right =>
  no_answer stops.2 ((Drawing.right_iff lists).mp right _ (run_reaches _ _ _) stops.1)

theorem stops : ∀ all ∈ [[], digitSums, columns], let last := run all 3 ⟨page (7, 8), []⟩
    options all last = [] ∧ last.page.at (site 0 3) = none := by
  rw [shown_page]; decide +kernel

theorem needed (way : Skill → Prop) (solves : sumsFirst.Solves drawing.model .columns way ()) : way .digitSums ∧ way .columns := by
  classical
  obtain ⟨_, right, _⟩ := solves (7, 8)
  have lists : Drawing.Lists (sumsFirst.parts way) ((if way .digitSums then digitSums else []) ++ if way .columns then columns else []) := by
    intro step
    simp only [List.mem_append]
    constructor
    · rintro (member | member) <;> split at member
      · exact ⟨_, ⟨.digitSums, by assumption, rfl⟩, member⟩
      · cases member
      · exact ⟨_, ⟨.columns, by assumption, rfl⟩, member⟩
      · cases member
    · rintro ⟨_, ⟨_ | _, taken, rfl⟩, member⟩
      · exact .inl (by rw [ite_eq_left taken]; exact member)
      · exact .inr (by rw [ite_eq_left taken]; exact member)
  by_cases one : way .digitSums <;> by_cases two : way .columns
  · exact ⟨one, two⟩
  all_goals
    simp only [one, two, ite_true, ite_false, List.append_nil, List.nil_append] at lists
    exact absurd right (fails lists (stops _ (by simp)))

theorem sumsFirst_justified : sumsFirst.Justified drawing.model := by
  rintro _ _ ⟨⟨rfl, rfl⟩, _⟩
  have solves : ∃ way, sumsFirst.Way .columns way ∧ sumsFirst.Solves drawing.model .columns way () :=
    ⟨_, fun _ => id, fun problem => ⟨_, sumsFirst_solves problem⟩⟩
  exact ⟨⟨rfl, rfl⟩, (), earns_of_needed solves fun way _ solves => (needed way solves).1,
    earns_of_needed solves fun way _ solves => (needed way solves).2⟩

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
def withoutSums : Course Unit (List (Step Mark)) Unit := { oneSkill with part := fun _ => inOneGo }

theorem direct_lists {skills : Unit → Prop} (some_ : skills ()) : Drawing.Lists (withoutSums.parts skills) inOneGo := fun step =>
  ⟨fun member => ⟨_, ⟨(), some_, rfl⟩, member⟩, fun ⟨_, ⟨_, _, same⟩, member⟩ => by subst same; exact member⟩

/-- It adds numbers of any length. -/
theorem direct_right {skills : Unit → Prop} (some_ : skills ()) (problem : Problem) :
    drawing.model.right (withoutSums.parts skills) () problem := by
  refine (Drawing.right_iff (direct_lists some_)).mpr fun last reaches over => ?_
  have ends := (direct_fills problem).ends reaches over
  obtain ⟨digits, row, total, some_, small⟩ := row problem
  refine answers (fun place this here => ?_) (fun column => ?_) total some_ small
  · rw [ends] at here
    unfold direct at here; split at here
    · cases here
    · exact finished_drawn here
  · rw [ends]; exact (direct_eq (by decide)).trans (row column)

/-- Once it is mastered, a problem takes two marks for each column, the first carry, and the last carry if there is one. -/
theorem withoutSums_mastered (problem : Problem) (most : Rat) : withoutSums.WhenMastered drawing.model () problem most ↔
    ((2 * size problem + 1 + carried problem : Nat) : Rat) ≤ most := by
  have here : withoutSums.all () := by simp [Course.all, withoutSums, oneSkill, alone]
  have lists := direct_lists here
  refine (Drawing.attention_iff lists most).trans (((direct_fills problem).takes (price := fun _ => 0) (fun _ _ _ _ _ =>
    recognizing_automatic fun step member => ?_) most).trans ?_)
  · simp only [Drawing.among, decide_eq_true_eq]; exact (lists step).mp member
  · rw [sum_const _ 1 _ fun _ _ => rfl, directBlanks_length]; simp [carried]

theorem withoutSums_valid : (plan withoutSums).Valid := by
  rintro ⟨⟩ problem
  have here : withoutSums.all () := by simp [Course.all, withoutSums, oneSkill, alone]
  have lists := direct_lists (skills := withoutSums.program ()) (.inl rfl)
  refine ⟨?_, ⟨_, direct_right here problem, (withoutSums_mastered problem _).mpr Rat.le_refl⟩⟩
  exact ⟨_, direct_right (.inl rfl) problem, (Drawing.attention_iff lists _).mpr ((takes_iff (direct_fills problem).over_within _).mpr Rat.le_refl)⟩

theorem withoutSums_total : withoutSums.total drawing.model = 1605 := by
  simp [Course.total, withoutSums, oneSkill, alone, Drawing.model, size_inOneGo]

/-- Less to learn on one side, and less attention on the other. -/
theorem sums_tradeoff : TradesOff (plan withoutSums) (plan sumsFirst) := by
  refine ⟨withoutSums_valid, sumsFirst_valid, fun better => ?_, fun better => ?_⟩
  · have : withoutSums.total drawing.model ≤ sumsFirst.total drawing.model := better.total
    rw [withoutSums_total, contents.2.2.1] at this; omega
  · have := (sumsFirst_mastered (0, 0) _).mp (better.mastered () (0, 0) _ ((withoutSums_mastered (0, 0) _).mpr Rat.le_refl))
    have : 3 * size (0, 0) + 1 + carried (0, 0) ≤ 2 * size (0, 0) + 1 + carried (0, 0) := by exact_mod_cast this
    have := Nat.lt_of_lt_of_le (width_pos 0) (Nat.le_max_left (width 0) (width 0))
    simp only [size] at *; omega

/-- On long enough numbers, whatever more there is to learn is repaid on every single problem. -/
theorem withoutSums_outpaces : Outpaces (plan withoutSums) (plan sumsFirst) := by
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
#print axioms sumsFirst_justified
#print axioms sums_tradeoff
#print axioms withoutSums_outpaces
end Ink.ColumnAddition
