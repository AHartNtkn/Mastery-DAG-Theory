import Decimal
import Learner
import Sheets
import Filling

/-! Column addition, for numbers of any length.

The sum of two digits is written as one mark, such as a small 15 under the column. A carry is a mark over the column. The digits
of the problem are in rows 0 and 1, and the answer goes in row 3. Four DAGs that differ in their skills or in the order of them are
shown to cover addition. That says nothing about which of them is better. -/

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
  see [((0, 0), sum value), ((0, -3), carry carried)] (0, 1) (digit ((value + carried) % 10))

def writeCarry (value carried : Nat) : Step Mark :=
  see [((0, 0), sum value), ((0, -3), carry carried)] (-1, -3) (carry ((value + carried) / 10))

def firstCarry : Step Mark := see [((0, 0), plus)] (-1, -1) (carry 0)

def lastCarry : Step Mark := see [((0, 0), carry 1), ((0, 1), none)] (0, 4) (digit 1)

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

/-- Two numbers, both written with this many digits. The shorter one has zeros in front. -/
structure Problem where
  first : Nat
  second : Nat
  places : Nat
  fits : width first ≤ places ∧ width second ≤ places

def size (problem : Problem) : Nat := problem.places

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
  rintro sees target mark member now ⟨becomes, kept⟩ ⟨x, y⟩ seen _
  have top : ∀ x : Int, x < 0 → now.at (x, 0) = none → finished problem (x, 0) = none := by
    intro x left empty
    by_cases small : (-1 - x).toNat < size problem
    · have shown : (page problem).at (x, 0) = _ := (given_at x 0).trans (ite_eq_left (.inr ⟨left, small, .inl rfl⟩))
      rw [at_first left small] at shown
      simp [kept _ _ shown] at empty
    · unfold finished; grind
  rcases mem_addition.mp member with ⟨first, _, second, _, same⟩ | same | same | ⟨value, _, carried, _, same | same⟩ <;>
    obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen
  · obtain ⟨one, two⟩ := seen
    have one := of_digit (becomes _ _ one)
    have two := of_digit (becomes _ _ two)
    refine ⟨?_, by simp⟩
    obtain rfl : y = 0 := by omega
    simp only [shift, Int.add_zero, Int.zero_add]
    rw [at_sum one.1 (by omega)]
    congr 2; omega
  · obtain ⟨rfl, rfl⟩ := of_plus (becomes _ _ seen)
    exact ⟨at_carry (x := -1) (by omega) (by simp), by simp⟩
  · obtain ⟨one, two⟩ := seen
    obtain ⟨left, row, small, carried⟩ := of_carry (becomes _ _ one)
    subst row
    have empty := top x left two
    constructor
    · have last : (-1 - x).toNat = size problem := by
        refine Nat.le_antisymm small (Nat.le_of_not_lt fun small => ?_)
        rw [at_first left small] at empty; simp at empty
      simp only [shift, Int.add_zero, Int.reduceAdd, Int.reduceNeg]
      rw [at_last left last, ite_eq_left (by rw [← last]; exact carried.symm)]
    · intro far member
      simp at member
      subst member
      simpa [shift] using empty
  · obtain ⟨one, two⟩ := seen
    obtain ⟨left, row, small, sums⟩ := of_sum (becomes _ _ one)
    obtain ⟨_, _, _, carried⟩ := of_carry (becomes _ _ two)
    subst row
    refine ⟨?_, by simp⟩
    simp only [shift, Int.add_zero, Int.reduceAdd]
    rw [at_answer left small]; subst sums carried; rfl
  · obtain ⟨one, two⟩ := seen
    obtain ⟨left, row, small, sums⟩ := of_sum (becomes _ _ one)
    obtain ⟨_, _, _, carried⟩ := of_carry (becomes _ _ two)
    subst row
    refine ⟨?_, by simp⟩
    simp only [shift, Int.reduceAdd, Int.reduceNeg]
    rw [at_carry (by omega) (by omega)]
    have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
    rw [next, carryInto]; subst sums carried; rfl

theorem seeing : ∀ step ∈ addition, Seeing step := by
  intro step member
  rw [mem_addition] at member
  rcases member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩ <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩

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
    have fits : ∀ {target first mark rest}, see (((0, 0), some first) :: rest) target mark ∈ addition → ∀ place,
        (∀ look ∈ ((0, 0), some first) :: rest, now.at (shift place look.1) = look.2) → now.at (shift place target) = none →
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
          (rest := [((0, -3), carry (carryInto problem.1 problem.2 (-1 - x).toNat))])
          ((mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inl rfl⟩))))) (x, 2)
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
        exact fits (first := carry 1) (rest := [((0, 1), none)])
          ((mem_addition.mpr (.inr (.inr (.inl rfl))))) (x, -1) (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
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
          (rest := [((0, -3), carry (carryInto problem.1 problem.2 column))])
          ((mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inr rfl⟩))))) (-1 - column, 2)
          (by simpa [shift] using ⟨one, two⟩) ?_
        have next : (-1 - (column : Int) + -1, (-1 : Int)) = (-1 - ((column + 1 : Nat) : Int), -1) := by ext <;> simp <;> omega
        simp only [shift, Int.reduceAdd, Int.reduceNeg, next]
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
    (size problem ≤ digits.length ∧ ∀ column, size problem ≤ column → column < digits.length → digits[column]? = some 1) ∧ ∀ digit ∈ digits, digit < 10 := by
  have total := value_answer problem (size problem)
  have grows : ∀ number, width number ≤ size problem → number % 10 ^ size problem = number := fun number small =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (by decide) small))
  rw [grows _ problem.fits.1, grows _ problem.fits.2] at total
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
  · refine ⟨by simp [answerDigits], fun column past inside => ?_⟩
    rw [List.getElem?_append, length, ite_eq_right (by omega)]
    split at inside
    · rw [ite_eq_left (by assumption)]
      simp only [List.length_append, length, List.length_singleton] at inside
      rw [show column - size problem = 0 by omega]; rfl
    · simp [length] at inside; omega
  · intro digit member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact Nat.mod_lt _ (by decide)
    · split at member <;> simp at member; omega

/-! The questions, and how the task is asked. -/

inductive Question where
  | sum (first second : Nat)
  | add (problem : Problem)

/-- For an addition, the digits of the answer have to be in row 3, with nothing on either side of them. -/
def subject : Subject Mark Question where
  page
    | .sum first second => [((0, 0), digit first), ((0, 1), digit second)]
    | .add problem => page problem
  right
    | .sum first second, page => page.at (0, 2) = some (sum (first + second))
    | .add problem, page =>
      let answer := problem.1 + problem.2
      page.at (0, 3) = none ∧ (List.range (size problem + 2)).all fun column => page.at (site column 3) =
        if column < size problem ∨ answer / 10 ^ column ≠ 0 then some (digit (answer / 10 ^ column % 10)) else none

/-- Addition of natural numbers. -/
def adding (_ : Unit) : Contracts.Task (Nat × Nat) Nat := ⟨⟨(0, 0)⟩, fun numbers answer => answer = numbers.1 + numbers.2, fun _ => ⟨_, rfl⟩⟩

/-- The question gives two numbers and the answer is one. -/
def content : Content (fun _ : Unit => Nat × Nat) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ numbers := [⟨(), numbers.1⟩, ⟨(), numbers.2⟩]
  answer _ total := [⟨(), total⟩]

def tasks : Unit → Question → Prop := fun _ question => ∃ problem, question = .add problem

/-- The numbers go under each other, left of the plus sign, and the answer goes in row 3. -/
def sheet : Sheet Mark where
  sign := some ({ first := (0, 0) }, plus)
  value index := { first := (-1, index), step := (-1, 0) }
  answer index := { first := if index = 0 then (-1, 3) else (0, 3), step := (-1, 0) }

theorem drawn (problem : Problem) (site : Site) : (page problem).at site =
    (sheet.page problem.places [(List.range problem.places).map fun place => digit (digitOf problem.1 place), (List.range problem.places).map fun place => digit (digitOf problem.2 place)]).at site := by
  obtain ⟨x, y⟩ := site
  rw [given_at, at_two_rows digit rfl (fun _ => rfl) fun _ => rfl]
  unfold finished size
  grind

/-- With the right marks in the answer row, the answer is right. -/
theorem finished_right {problem : Problem} {page : Page Mark} (ends : ∀ x, page.at (x, 3) = finished problem (x, 3)) : subject.right (.add problem) page = true := by
  obtain ⟨digits, row, total, ⟨long, ones⟩, small⟩ := row problem
  simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by rw [ends]; rfl, fun column _ => ?_⟩
  rw [site, ends, ← site, row column, ← total]
  by_cases inside : column < digits.length
  · have get := value_get small column inside
    rw [get, ite_eq_left]
    · rfl
    · refine (Nat.lt_or_ge column (size problem)).imp id fun past none_ => ?_
      have := (ones column past inside).symm.trans get
      simp [digitOf, none_] at this
  · rw [List.getElem?_eq_none (by omega), ite_eq_right]
    · rfl
    · have : value digits < 10 ^ column := Nat.lt_of_lt_of_le (value_lt small) (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [Nat.div_eq_of_lt this, ne_eq, not_true_eq_false, or_false]; omega

abbrev written : ∀ kind : content.Kind, Notation Mark (content.Value kind) := fun _ => padded digit fun same => by injection same

theorem fits_iff {numbers : Nat × Nat} {room : Nat} : Fits written room (content.question () numbers) ↔ width numbers.1 ≤ room ∧ width numbers.2 ≤ room := by
  have least : ∀ number : Nat, (written ()).least number = width number := padded_least digit (fun same => by injection same)
  refine ⟨fun fits => ⟨least _ ▸ fits _ (.head _), least _ ▸ fits _ (.tail _ (.head _))⟩, fun ⟨one, two⟩ value member => ?_⟩
  cases member with
  | head => exact Nat.le_trans (Nat.le_of_eq (least _)) one
  | tail _ member => cases member with
    | head => exact Nat.le_trans (Nat.le_of_eq (least _)) two
    | tail _ member => cases member

theorem answers {room : Nat} (place : Nat) : (sheet.answer 0).at room place = (-1 - (place : Int), 3) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega

theorem reads_sum {page : Page Mark} {places total : Nat} (some_ : 0 < places) (small : total < 2 * 10 ^ places) (here : ∀ column < places + 2, page.at (site column 3) =
    if column < places ∨ total / 10 ^ column ≠ 0 then some (digit (total / 10 ^ column % 10)) else none) :
    ∃ room, width total ≤ room ∧ (sheet.answer 0).Reads places page ((written ()).writes room total) := by
  by_cases more : total / 10 ^ places = 0
  · have less := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp more
    refine ⟨places, width_le some_ less, reads_padded (width_le some_ less) answers fun column few => (here column (by omega)).trans ?_⟩
    by_cases inside : column < places
    · simp [inside, digitOf]
    · obtain rfl : column = places := by omega
      simp [more]
  · refine ⟨places + 1, width_le (by omega) (by rw [Nat.pow_succ]; omega), reads_padded (width_le (by omega) (by rw [Nat.pow_succ]; omega)) answers fun column few => (here column (by omega)).trans ?_⟩
    by_cases inside : column < places
    · simp [inside, Nat.lt_succ_of_lt inside, digitOf]
    · by_cases last : column = places
      · subst last; simp [more, digitOf]
      · obtain rfl : column = places + 1 := by omega
        have : total / 10 ^ (places + 1) = 0 := Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega)
        simp [this]

theorem written_two {numbers : Nat × Nat} {room : Nat} (enough : width numbers.1 ≤ room ∧ width numbers.2 ≤ room) : write written room (content.question () numbers) =
    [(List.range room).map fun place => digit (digitOf numbers.1 place), (List.range room).map fun place => digit (digitOf numbers.2 place)] := by
  have each : ∀ number : Nat, width number ≤ room → (written ()).writes room number = (List.range room).map fun place => digit (digitOf number place) := fun _ => padded_writes digit (fun same => by injection same)
  exact congr (congrArg List.cons (each _ enough.1)) (congrArg (· :: []) (each _ enough.2))

/-- The numbers are written with as many digits as there is room for. The learner has to cope with any number of zeros in front. -/
def asks : Asks adding content subject tasks where
  style := written
  sheet _ := sheet
  ask _ numbers room fits := .add ⟨numbers.1, numbers.2, room, fits_iff.mp fits⟩
  every _ question := ⟨fun ⟨problem, same⟩ => ⟨(problem.1, problem.2), problem.places, fits_iff.mpr problem.fits, same⟩,
    fun ⟨_, _, _, same⟩ => ⟨_, same⟩⟩
  drawn _ numbers room fits site := by rw [written_two (fits_iff.mp fits)]; exact drawn ⟨numbers.1, numbers.2, room, fits_iff.mp fits⟩ site
  apart _ _ room _ := two_rows_apart (fun _ => rfl) (fun _ => rfl) room _
  right _ numbers room fits last fine := by
    simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
    obtain ⟨after, fine⟩ := fine
    have fits' := fits_iff.mp fits
    have one := Nat.lt_of_lt_of_le (lt_width numbers.1) (Nat.pow_le_pow_right (by decide) fits'.1)
    have two := Nat.lt_of_lt_of_le (lt_width numbers.2) (Nat.pow_le_pow_right (by decide) fits'.2)
    have some_ : 0 < room := Nat.lt_of_lt_of_le (width_pos numbers.1) fits'.1
    obtain ⟨places, enough, reads⟩ := reads_sum some_ (show numbers.1 + numbers.2 < _ by omega) fine
    have positive := width_pos (numbers.1 + numbers.2)
    refine ⟨_, rfl, Sheet.shows_one written (places := places) (Nat.le_trans (Nat.le_of_eq (padded_least digit (fun same => by injection same) _)) enough)
      ⟨?_, reads, fun place _ => ?_, by decide, fun _ mark here => ?_⟩ (by simpa [sheet, Track.at, Place.site] using after)⟩
    · intro none_
      rw [show (written ()).writes places (numbers.1 + numbers.2) = _ from padded_writes digit (fun same => by injection same) enough] at none_
      have := congrArg List.length none_
      simp at this; omega
    · rw [written_two fits']
      exact two_rows_blank digit rfl (fun _ => rfl) (fun _ => rfl) (fun index place => by simp only [sheet, Track.at, Place.site]; split <;> simp) 0 place
    · rw [show (sheet.answer 0).front room = (0, 3) by simp [sheet, Track.front, Place.site], after] at here; cases here

/-- With these steps, every addition is solved. -/
theorem solved_all {all : List (Step Mark)} (same : ∀ step, step ∈ all ↔ step ∈ addition) (problem : Problem) :
    EndsRight (steps all) (subject.right (.add problem)) (blanks problem).length (subject.start (.add problem)) :=
  ends_of_over (fills same problem).over_within fun _ reaches over => finished_right fun _ => congrFun ((fills same problem).ends reaches over) _

/-! DAGs for addition. -/

open Mastery Course

def alone : SkillModel.MasteryDAG Unit where
  vertices := [()]
  nodup := by simp
  before := fun _ _ => False
  ends := by simp
  irrefl := by simp
  trans := by simp

/-- All of column addition as one skill. -/
def oneSkill : Course (learner subject tasks) Unit := ⟨⟨alone, fun _ => steps addition⟩, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

inductive Skill where
  | digitSums
  | columns
deriving DecidableEq

/-- The same two skills, with one before the other. -/
def two (first last : Skill) (different : first ≠ last) : Course (learner subject tasks) Skill where
  dag := {
    vertices := [first, last]
    nodup := by simp [different]
    before := fun one other => one = first ∧ other = last
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; exact different same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; exact absurd same.symm different }
  part := fun | .digitSums => steps digitSums | .columns => steps columns
  anchor _ := last
  taught _ := by simp

/-- Digit sums first, and then the rest of column addition. -/
def sumsFirst : Course (learner subject tasks) Skill := two .digitSums .columns (by decide)

/-- The wrong way round. -/
def sumsLast : Course (learner subject tasks) Skill := two .columns .digitSums (by decide)

theorem two_solves {skills : Skill → Prop} {first last : Skill} {different : first ≠ last} (one : skills .digitSums) (other : skills .columns) :
    (two first last different).Solves skills () := by
  rintro ⟨_, problem, rfl⟩
  refine ⟨steps addition, _, fun entry => ?_, solved_all (fun _ => Iff.rfl) problem⟩
  rw [addition, steps, List.map_append, List.mem_append]
  constructor
  · rintro (member | member)
    · exact ⟨_, one, member⟩
    · exact ⟨_, other, member⟩
  · rintro ⟨_ | _, _, member⟩
    · exact .inl member
    · exact .inr member

theorem oneSkill_valid : oneSkill.Valid := by
  rintro ⟨⟩
  have solves : ∀ {skills : Unit → Prop}, skills () → oneSkill.Solves skills () := by
    rintro skills some_ ⟨_, problem, rfl⟩
    exact ⟨steps addition, _, fun _ => ⟨fun member => ⟨(), some_, member⟩, fun ⟨_, _, member⟩ => member⟩, solved_all (fun _ => Iff.rfl) problem⟩
  exact ⟨solves (.inl rfl), solves (by simp [Course.all, oneSkill, alone])⟩

theorem sumsFirst_valid : sumsFirst.Valid := by
  rintro ⟨⟩
  exact ⟨two_solves (.inr ⟨rfl, rfl⟩) (.inl rfl), two_solves (by simp [Course.all, sumsFirst, two]) (by simp [Course.all, sumsFirst, two])⟩

/-- Covering the task says nothing about whether the order is a good one. -/
theorem sumsLast_valid : sumsLast.Valid := by
  rintro ⟨⟩
  exact ⟨two_solves (.inl rfl) (.inr ⟨rfl, rfl⟩), two_solves (by simp [Course.all, sumsLast, two]) (by simp [Course.all, sumsLast, two])⟩

/-! Adding both digits and the carry in one go, without writing the sums. -/

def inOneGo : List (Step Mark) := [firstCarry, lastCarry] ++ (List.range 10).flatMap fun first =>
  (List.range 10).flatMap fun second => (List.range 2).flatMap fun carried =>
    let seen := [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))]
    [see seen (0, 3) (digit ((first + second + carried) % 10)), see seen (-1, -1) (carry ((first + second + carried) / 10))]

/-- The page when it is finished: the same as before, without the digit sums. -/
def direct (problem : Problem) (place : Site) : Option Mark := if place.2 = 2 then none else finished problem place

theorem direct_eq {problem : Problem} {x y : Int} (row : y ≠ 2) : direct problem (x, y) = finished problem (x, y) := by
  simp [direct, row]

def directBlanks (problem : Problem) : List Site := (blanks problem).filter (·.2 ≠ 2)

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
      obtain rfl : y = -1 := by omega
      have last : (-1 - x).toNat = size problem := by
        refine Nat.le_antisymm small (Nat.le_of_not_lt fun small => ?_)
        have shown : (page problem).at (x, 0) = _ := (given_at x 0).trans (ite_eq_left (.inr ⟨left, small, .inl rfl⟩))
        rw [at_first left small] at shown
        simp [kept _ _ shown] at two
      constructor
      · simp only [shift, Int.add_zero, Int.reduceAdd, Int.reduceNeg]
        rw [direct_eq (by decide), at_last left last, ite_eq_left (by rw [← last]; exact carried.symm)]
      · intro far member
        simp at member; subst member
        simp only [shift, Int.add_zero, Int.reduceAdd, Int.reduceNeg]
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
    rcases mem_inOneGo.mp member with rfl | rfl | ⟨_, _, _, _, _, _, rfl | rfl⟩ <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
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
        exact fits (sees := [((0, 0), some (carry 1)), ((0, 1), none)]) (mem_inOneGo.mpr (.inr (.inl rfl))) (x, -1)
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
def withoutSums : Course (learner subject tasks) Unit := { oneSkill with part := fun _ => steps inOneGo }

/-- It adds numbers of any length. -/
theorem direct_solves {skills : Unit → Prop} (some_ : skills ()) : withoutSums.Solves skills () := by
  rintro ⟨_, problem, rfl⟩
  refine ⟨steps inOneGo, _, fun _ => ⟨fun member => ⟨(), some_, member⟩, fun ⟨_, _, member⟩ => member⟩,
    ends_of_over (direct_fills problem).over_within fun _ reaches over => finished_right fun x => ?_⟩
  rw [(direct_fills problem).ends reaches over]; exact direct_eq (by decide)

theorem withoutSums_valid : withoutSums.Valid := by
  rintro ⟨⟩
  exact ⟨direct_solves (.inl rfl), direct_solves (by simp [Course.all, withoutSums, oneSkill, alone])⟩

/-! All four DAGs cover the same task, on the same sheets. -/

def oneSkill_covers : Covers adding content oneSkill := ⟨asks, oneSkill_valid⟩
def sumsFirst_covers : Covers adding content sumsFirst := ⟨asks, sumsFirst_valid⟩
def sumsLast_covers : Covers adding content sumsLast := ⟨asks, sumsLast_valid⟩
def withoutSums_covers : Covers adding content withoutSums := ⟨asks, withoutSums_valid⟩

end Ink.ColumnAddition
