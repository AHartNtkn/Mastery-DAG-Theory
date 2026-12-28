import Filling
import Effort

/-! Column addition, for numbers of any length.

The sum of two digits is written as one mark, such as a small 15 under the column. A carry is a mark over the
column. The digits of the problem are in rows 0 and 1, and the answer goes in row 3. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ink.ColumnAddition

inductive Mark where
  | plus
  | digit (value : Nat)
  | sum (value : Nat)
  | carry (value : Nat)
deriving DecidableEq

open Mark

/-- See these marks, write that one. -/
def see (sees : List (Site × Option Mark)) (place : Site) (mark : Mark) : Step Mark where
  sees := sees.map fun look => (look.1, look.2.map .mark)
  makes := .write place (.mark mark)

/-- 7 over 8 gives 15, and so on for every two digits. -/
def digitSums : Skill Mark := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))

def writeDigit (value carried : Nat) : Step Mark :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (0, 3) (digit ((value + carried) % 10))

def writeCarry (value carried : Nat) : Step Mark :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (-1, -1) (carry ((value + carried) / 10))

def firstCarry : Step Mark := see [((0, 0), plus)] (-1, -1) (carry 0)

def lastCarry : Step Mark := see [((0, -1), carry 1), ((0, 0), none)] (0, 3) (digit 1)

def columns : Skill Mark :=
  [firstCarry, lastCarry] ++ (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [writeDigit value carried, writeCarry value carried]

def addition : Skill Mark := digitSums ++ columns

/-! The finished page. -/

def digitOf (number place : Nat) : Nat := number / 10 ^ place % 10

def carryInto (first second : Nat) : Nat → Nat
  | 0 => 0
  | place + 1 => (digitOf first place + digitOf second place + carryInto first second place) / 10

theorem carry_le (first second place : Nat) : carryInto first second place ≤ 1 := by
  induction place with
  | zero => simp [carryInto]
  | succ place ih => simp only [carryInto, digitOf]; omega

/-- The number of digits. -/
def width (number : Nat) : Nat := if number < 10 then 1 else width (number / 10) + 1
termination_by number

theorem lt_width (number : Nat) : number < 10 ^ width number := by
  induction number using Nat.strongRecOn with
  | ind number ih =>
    unfold width
    split
    · simpa
    · have := ih (number / 10) (by omega)
      rw [Nat.pow_succ]; omega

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

theorem at_built (marks : Site → Option Mark) (sites : List Site) (place : Site) :
    Page.at (sites.filterMap fun place => (marks place).map fun mark => (place, mark)) place =
      if place ∈ sites then marks place else none := by
  induction sites with
  | nil => rfl
  | cons other sites ih =>
    cases here : marks other with
    | none =>
      simp only [List.filterMap_cons, here, Option.map_none, ih, List.mem_cons]
      by_cases same : place = other
      · subst same; simp [here]
      · simp [same]
    | some mark =>
      simp only [List.filterMap_cons, here, Option.map_some, Page.at_cons, ih, List.mem_cons]
      by_cases same : other = place
      · subst same; simp [here]
      · simp [same, Ne.symm same]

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
  rw [page, at_built]; simp only [mem_given]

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

theorem looks_see (now : Page Mark) (place : Site) (names last : Names Mark) (sees : List (Site × Option Mark)) :
    looks now place (sees.map fun look => (look.1, look.2.map .mark)) names = some last ↔
      last = names ∧ ∀ look ∈ sees, now.at (shift place look.1) = look.2 := by
  induction sees with
  | nil => simp [looks, eq_comm]
  | cons look sees ih =>
    obtain ⟨far, sign⟩ := look
    cases sign with
    | none => cases here : now.at (shift place far) <;> simp [looks, here, ih]
    | some mark =>
      cases here : now.at (shift place far) with
      | none => simp [looks, here]
      | some seen =>
        by_cases same : mark = seen
        · subst same; simp [looks, here, Sign.read, ih]
        · simp [looks, here, Sign.read, same, Ne.symm same]

/-- A step is open wherever its situation is on the page and its place is blank. -/
theorem opens {steps : List (Step Mark)} (unstuck : ∀ step ∈ steps, step.stuck = false) {now : Page Mark} {far target : Site}
    {first mark : Mark} {rest : List (Site × Option Mark)} (member : see ((far, some first) :: rest) target mark ∈ steps)
    (place : Site) (seen : ∀ look ∈ (far, some first) :: rest, now.at (shift place look.1) = look.2)
    (blank : now.at (shift place target) = none) : options steps ⟨now, []⟩ ≠ [] := by
  refine List.ne_nil_of_mem (a := ⟨[], .written (shift place target) mark⟩)
    ((mem_options_plain unstuck).mpr ⟨_, member, (mem_ways_plain rfl rfl).mpr ⟨place, ?_, _, (looks_see ..).mpr ⟨rfl, seen⟩, mark, rfl, blank, rfl⟩⟩)
  have here := Page.mem_of_at (seen (far, some first) (by simp))
  simp only [Step.places, see, List.map_cons, Option.map_some, List.find?_cons, Option.isSome_some, List.mem_map]
  exact ⟨_, here, by simp [shift]⟩

theorem mem_addition {step : Step Mark} : step ∈ addition ↔
    (∃ first < 10, ∃ second < 10, step = see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))) ∨
    step = firstCarry ∨ step = lastCarry ∨
    ∃ value < 19, ∃ carried < 2, step = writeDigit value carried ∨ step = writeCarry value carried := by
  simp [addition, digitSums, columns, List.mem_flatMap, List.mem_map, eq_comm, or_assoc]

theorem fills {steps : List (Step Mark)} (same : ∀ step, step ∈ steps ↔ step ∈ addition) (problem : Problem) :
    Fills steps (page problem) (finished problem) (blanks problem) := by
  have plain : ∀ step ∈ steps, step.uses = [] ∧ step.stuck = false ∧ ∃ far sign, step.makes = .write far sign := by
    intro step member
    rw [same, mem_addition] at member
    rcases member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩ <;> exact ⟨rfl, rfl, _, _, rfl⟩
  refine ⟨plain, ?_, blanks_nodup problem, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ mark here
    rw [given_at] at here
    split at here <;> simp_all
  · rintro ⟨x, y⟩
    rw [mem_blanks, given_at]
    unfold finished
    grind
  · intro now becomes kept step member place names looked
    obtain ⟨x, y⟩ := place
    rw [same, mem_addition] at member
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
  · intro now becomes kept ⟨⟨x, y⟩, member, empty⟩
    have unstuck := fun step member => (plain step member).2.1
    have given : ∀ x y : Int, (x, y) ∈ givenSites problem → now.at (x, y) = finished problem (x, y) := by
      intro x y member
      cases here : finished problem (x, y) with
      | some mark => exact kept _ _ (((given_at x y).trans (ite_eq_left (mem_given.mp member))).trans here)
      | none => cases there : now.at (x, y) with
        | none => rfl
        | some mark => simp [becomes _ _ there] at here
    have digits : ∀ number place, digitOf number place < 10 := fun _ _ => Nat.mod_lt _ (by decide)
    have full : ∀ place, now.at place ≠ none → now.at place = finished problem place := by
      intro place there
      cases here : now.at place with
      | none => exact absurd here there
      | some mark => exact (becomes _ _ here).symm
    /- If a digit sum is missing, it can be written. -/
    by_cases sums : ∃ column : Nat, column < size problem ∧ now.at (site column 2) = none
    · obtain ⟨column, small, empty⟩ := sums
      have back : (-1 - (-1 - (column : Int))).toNat = column := by omega
      refine opens unstuck (first := digit (digitOf problem.1 column)) (rest := [((0, 1), digit (digitOf problem.2 column))])
        ((same _).mpr (mem_addition.mpr (.inl ⟨_, digits _ _, _, digits _ _, rfl⟩))) (-1 - column, 0) ?_ (by simpa [shift, site] using empty)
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
        exact opens unstuck (first := sum (digitOf problem.1 (-1 - x).toNat + digitOf problem.2 (-1 - x).toNat))
          (rest := [((0, -1), carry (carryInto problem.1 problem.2 (-1 - x).toNat))])
          ((same _).mpr (mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inl rfl⟩))))) (x, 0)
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
        exact opens unstuck (first := carry 1) (rest := [((0, 0), none)])
          ((same _).mpr (mem_addition.mpr (.inr (.inr (.inl rfl))))) (x, 0) (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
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
        refine opens unstuck (first := plus) (rest := []) ((same _).mpr (mem_addition.mpr (.inr (.inl rfl)))) (0, 0) ?_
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
        refine opens unstuck (first := sum (digitOf problem.1 column + digitOf problem.2 column))
          (rest := [((0, -1), carry (carryInto problem.1 problem.2 column))])
          ((same _).mpr (mem_addition.mpr (.inr (.inr (.inr ⟨_, by omega, _, by omega, .inr rfl⟩))))) (-1 - column, 0)
          (by simpa [shift] using ⟨one, two⟩) ?_
        have next : (-1 - (column : Int) + -1, (0 : Int) + -1) = (-1 - ((column + 1 : Nat) : Int), -1) := by ext <;> simp <;> omega
        simp only [shift, next]
        exact empty

/-! Reading the answer. -/

def value : List Nat → Nat
  | [] => 0
  | first :: rest => first + 10 * value rest

/-- The answer row holds exactly these digits, units first. -/
def Row (marks : Site → Option Mark) (digits : List Nat) : Prop :=
  ∀ column : Nat, marks (site column 3) = digits[column]?.map digit

theorem Row.unique {marks : Site → Option Mark} {one other : List Nat} (first : Row marks one) (second : Row marks other) :
    one = other := by
  refine List.ext_getElem? fun column => ?_
  have := (first column).symm.trans (second column)
  cases here : one[column]? <;> cases there : other[column]? <;> simp_all

open Classical in
/-- The number written in the answer row. -/
noncomputable def answer (marks : Site → Option Mark) : Option Nat :=
  if row : ∃ digits, Row marks digits then some (value row.choose) else none

theorem answer_eq {marks : Site → Option Mark} {digits : List Nat} (row : Row marks digits) :
    answer marks = some (value digits) := by
  have some_ : ∃ digits, Row marks digits := ⟨digits, row⟩
  rw [answer, dite_eq_left some_, some_.choose_spec.unique row]

theorem value_append (one other : List Nat) : value (one ++ other) = value one + 10 ^ one.length * value other := by
  induction one with
  | nil => simp [value]
  | cons first rest ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 10 (10 ^ _)]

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

theorem row (problem : Problem) : ∃ digits, Row (finished problem) digits ∧ value digits = problem.1 + problem.2 := by
  have total := value_answer problem (size problem)
  have grows : ∀ number, width number ≤ size problem → number % 10 ^ size problem = number := fun number small =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (by decide) small))
  rw [grows _ (Nat.le_max_left _ _), grows _ (Nat.le_max_right _ _)] at total
  have one_ := carry_le problem.1 problem.2 (size problem)
  have length : (answerDigits problem (size problem)).length = size problem := by simp [answerDigits]
  have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
  refine ⟨answerDigits problem (size problem) ++ if carryInto problem.1 problem.2 (size problem) = 1 then [1] else [], ?_, ?_⟩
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

/-! Two mastery DAGs for addition. -/

def tasks : Tasks where
  Tag := Unit
  Problem _ := Problem
  Answer _ := Nat
  task _ := ⟨⟨(0, 0)⟩, fun problem answer => answer = problem.1 + problem.2, fun _ => ⟨_, rfl⟩⟩

theorem apart : digitSums ≠ addition := by
  intro same
  have := congrArg List.length same
  simp [addition, columns] at this

/-- Digit sums first, and then column addition. -/
noncomputable def sumsFirst : Course tasks Mark where
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [digitSums, addition]
    nodup := by simp [apart]
    before := fun first second => first = digitSums ∧ second = addition
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; exact apart same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; exact absurd same.symm apart }

/-- All of column addition learned as one skill. -/
noncomputable def allAtOnce : Course tasks Mark where
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [addition]
    nodup := by simp
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }

theorem sumsFirst_steps (step : Step Mark) : step ∈ sumsFirst.steps ↔ step ∈ addition := by
  simp only [Course.steps, sumsFirst, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  exact ⟨fun either => either.elim (fun part => List.mem_append_left _ part) id, .inr⟩

theorem allAtOnce_steps (step : Step Mark) : step ∈ allAtOnce.steps ↔ step ∈ addition := by
  simp [Course.steps, allAtOnce]

theorem solves {course : Course tasks Mark} (shows : course.shows = fun _ => page) (reads : course.reads = fun _ => answer)
    (same : ∀ step, step ∈ course.steps ↔ step ∈ addition) : course.Solves := by
  intro _ problem
  have filled := fills same problem
  simp only [Course.start, shows, reads]
  refine ⟨⟨_, (filled.does _).mpr Rat.le_refl⟩, fun last reaches over => ?_⟩
  obtain ⟨digits, row, total⟩ := row problem
  exact ⟨_, answer_eq (filled.ends reaches over ▸ row), total⟩

/-- Doing a problem takes three marks for each column, the first carry, and the last carry if there is one. -/
theorem does {course : Course tasks Mark} (shows : course.shows = fun _ => page)
    (same : ∀ step, step ∈ course.steps ↔ step ∈ addition) (problem : Problem) (effort : Rat) :
    Does course.steps (course.start () problem) effort ↔
      ((3 * size problem + 1 + carryInto problem.1 problem.2 (size problem) : Nat) : Rat) ≤ effort := by
  rw [← blanks_length]
  simp only [Course.start, shows]
  exact (fills same problem).does effort

theorem costs {course : Course tasks Mark} (shows : course.shows = fun _ => page)
    (same : ∀ step, step ∈ course.steps ↔ step ∈ addition) (step : Step Mark) :
    Costs course.steps course.Shown step (step.cue + 1) :=
  Fills.costs (by rintro _ ⟨_, problem, rfl⟩; rw [shows]; exact ⟨_, _, fills same problem⟩) step

def bare (steps : List (Step Mark)) : Nat := total (fun step => step.cue + 1) steps

theorem bare_sums : bare digitSums = 300 := by decide +kernel
theorem bare_columns : bare (addition.new [digitSums]) = 233 := by decide +kernel
theorem bare_addition : bare addition = 533 := by decide +kernel

/-- When every step costs just its own size, that is what learning takes. -/
theorem learns_iff {course : Course tasks Mark} (shows : course.shows = fun _ => page)
    (same : ∀ step, step ∈ course.steps ↔ step ∈ addition) (mastered : List (Skill Mark)) (skill : Skill Mark) (effort : Nat) :
    course.Learns mastered skill effort ↔ bare (skill.new mastered) ≤ effort := by
  constructor
  · rintro ⟨cost, enough, sum⟩
    refine Nat.le_trans ?_ sum
    have more : ∀ list : List (Step Mark), (∀ step ∈ list, step.cue + 1 ≤ cost step) →
        (list.map fun step => step.cue + 1).sum ≤ (list.map cost).sum := by
      intro list; induction list with
      | nil => simp
      | cons first rest ih => intro all; simp at all ⊢; have := ih all.2; omega
    exact more _ fun step member => (enough step (List.mem_eraseDups.mp member)).1
  · exact fun enough => ⟨_, fun step _ => costs shows same step, enough⟩

theorem sumsFirst_all (effort : Nat) : sumsFirst.LearnsAll effort ↔ 533 ≤ effort := by
  have prior : digitSums.new (sumsFirst.before digitSums) = digitSums := by
    simp [Skill.new, Course.before, sumsFirst, apart, Ne.symm apart]
  have rest : addition.new (sumsFirst.before addition) = addition.new [digitSums] := by
    have : sumsFirst.before addition = [digitSums] := by simp [Course.before, sumsFirst, Ne.symm apart]
    rw [this]
  constructor
  · rintro ⟨share, learns, sum⟩
    have one := (learns_iff rfl sumsFirst_steps _ _ _).mp (learns digitSums (by simp [sumsFirst]))
    have two := (learns_iff rfl sumsFirst_steps _ _ _).mp (learns addition (by simp [sumsFirst]))
    rw [prior, bare_sums] at one
    rw [rest, bare_columns] at two
    simp [sumsFirst] at sum
    omega
  · intro enough
    refine ⟨fun skill => if skill = digitSums then 300 else 233, ?_, ?_⟩
    · intro skill member
      simp only [sumsFirst, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> refine (learns_iff rfl sumsFirst_steps _ _ _).mpr ?_
      · rw [prior, bare_sums]; simp
      · rw [rest, bare_columns]; simp [Ne.symm apart]
    · simpa [sumsFirst, Ne.symm apart] using enough

theorem sumsFirst_each (effort : Nat) : sumsFirst.LearnsEach effort ↔ 300 ≤ effort := by
  have prior : digitSums.new (sumsFirst.before digitSums) = digitSums := by
    simp [Skill.new, Course.before, sumsFirst, apart, Ne.symm apart]
  have rest : addition.new (sumsFirst.before addition) = addition.new [digitSums] := by
    have : sumsFirst.before addition = [digitSums] := by simp [Course.before, sumsFirst, Ne.symm apart]
    rw [this]
  have all : sumsFirst.LearnsEach effort ↔ ∀ skill, skill = digitSums ∨ skill = addition →
      bare (skill.new (sumsFirst.before skill)) ≤ effort := by
    simp only [Course.LearnsEach, learns_iff rfl sumsFirst_steps]
    simp [sumsFirst]
  rw [all]
  constructor
  · intro each; simpa [prior, bare_sums] using each _ (.inl rfl)
  · rintro enough _ (rfl | rfl)
    · rwa [prior, bare_sums]
    · rw [rest, bare_columns]; omega

theorem allAtOnce_new : addition.new (allAtOnce.before addition) = addition := by
  have none_ : allAtOnce.before addition = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun prior member => ?_
    exact (Course.mem_before _).mp member
  simp [Skill.new, none_]

theorem allAtOnce_all (effort : Nat) : allAtOnce.LearnsAll effort ↔ 533 ≤ effort := by
  simp only [Course.LearnsAll, learns_iff rfl allAtOnce_steps]
  constructor
  · rintro ⟨share, learns, sum⟩
    have one := learns addition (by simp [allAtOnce])
    rw [allAtOnce_new, bare_addition] at one
    simp [allAtOnce] at sum; omega
  · intro enough
    refine ⟨fun _ => 533, ?_, by simpa [allAtOnce] using enough⟩
    intro skill member
    obtain rfl : skill = addition := by simpa [allAtOnce] using member
    rw [allAtOnce_new, bare_addition]; exact Nat.le_refl _

theorem allAtOnce_each (effort : Nat) : allAtOnce.LearnsEach effort ↔ 533 ≤ effort := by
  have all : allAtOnce.LearnsEach effort ↔ bare (addition.new (allAtOnce.before addition)) ≤ effort := by
    simp only [Course.LearnsEach, learns_iff rfl allAtOnce_steps]
    simp [allAtOnce]
  rw [all, allAtOnce_new, bare_addition]

/-- Learning digit sums first is better: the hardest skill takes 300 instead of 533, and nothing else changes. -/
theorem better : sumsFirst.Better allAtOnce := by
  refine ⟨solves rfl rfl sumsFirst_steps, solves rfl rfl allAtOnce_steps, ⟨?_, ?_, ?_⟩, fun back => ?_⟩
  · intro effort; rw [sumsFirst_all, allAtOnce_all]; exact id
  · intro effort; rw [sumsFirst_each, allAtOnce_each]; omega
  · exact fun _ problem effort done => (does rfl sumsFirst_steps problem effort).mpr ((does rfl allAtOnce_steps problem effort).mp done)
  · have := (allAtOnce_each 300).mp (back.2.1 300 ((sumsFirst_each 300).mpr (Nat.le_refl _)))
    omega

/-- The edge helps: the digit sums come up in the same work as the rest of column addition. -/
theorem useful : sumsFirst.Useful := by
  rintro first second ⟨⟨rfl, rfl⟩, _⟩
  let shared := see [((0, 0), digit 7), ((0, 1), digit 8)] (0, 2) (sum 15)
  refine ⟨fun _ part => List.mem_append_left _ part, shared, by decide +kernel, firstCarry, by decide +kernel, by decide +kernel, ?_, (), (7, 8), ?_, ?_⟩
  · rintro ⟨part, prior, other, _⟩
    exact other ((Course.mem_before _).mp prior).1
  · refine ⟨_, ⟨[], .written (-1, 2) (sum 15)⟩, .refl, (mem_options_plain ?_).mpr ⟨shared, (sumsFirst_steps _).mpr (by decide +kernel), ?_⟩, ?_⟩
    · exact fun step member => ((fills sumsFirst_steps (7, 8)).plain step member).2.1
    all_goals change _ ∈ Step.ways _ ⟨page (7, 8), []⟩; decide +kernel
  · refine ⟨_, ⟨[], .written (-1, -1) (carry 0)⟩, .refl, (mem_options_plain ?_).mpr ⟨firstCarry, (sumsFirst_steps _).mpr (by decide +kernel), ?_⟩, ?_⟩
    · exact fun step member => ((fills sumsFirst_steps (7, 8)).plain step member).2.1
    all_goals change _ ∈ Step.ways _ ⟨page (7, 8), []⟩; decide +kernel

/-! Adding both digits and the carry in one go, without writing the sums, takes fewer marks and far more steps to learn. -/

def inOneGo : Skill Mark := [firstCarry, lastCarry] ++ (List.range 10).flatMap fun first =>
  (List.range 10).flatMap fun second => (List.range 2).flatMap fun carried =>
    let seen := [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))]
    [see seen (0, 3) (digit ((first + second + carried) % 10)), see seen (-1, -1) (carry ((first + second + carried) / 10))]

theorem bare_inOneGo : bare inOneGo = 1605 := by decide +kernel
#guard average inOneGo 6 ⟨page (47, 58), []⟩ = 6 ∧ OverWithin inOneGo 6 ⟨page (47, 58), []⟩
#guard average addition 8 ⟨page (47, 58), []⟩ = 8

#print axioms better
#print axioms useful
end Ink.ColumnAddition
