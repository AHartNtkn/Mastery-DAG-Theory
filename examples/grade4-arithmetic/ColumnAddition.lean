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

variable {Name : Type}

/-- See these marks, write that one. -/
def see (sees : List (Site × Option Mark)) (place : Site) (mark : Mark) : Step Mark Name where
  sees := sees.map fun look => (look.1, look.2.map .mark)
  does := .write place (.mark mark)

/-- 7 over 8 gives 15, and so on for every two digits. -/
def digitSums : List (Step Mark Name) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))

def writeDigit (value carried : Nat) : Step Mark Name :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (0, 3) (digit ((value + carried) % 10))

def writeCarry (value carried : Nat) : Step Mark Name :=
  see [((0, 2), sum value), ((0, -1), carry carried)] (-1, -1) (carry ((value + carried) / 10))

def firstCarry : Step Mark Name := see [((0, 0), plus)] (-1, -1) (carry 0)

def lastCarry : Step Mark Name := see [((0, -1), carry 1), ((0, 0), none)] (0, 3) (digit 1)

def columns : List (Step Mark Name) :=
  [firstCarry, lastCarry] ++ (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [writeDigit value carried, writeCarry value carried]

/-- All the steps for column addition. -/
def addition : List (Step Mark Name) := digitSums ++ columns

/-- This skill always applies. -/
def always (name : Name) : Step Mark Name := { does := .use name }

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

theorem mem_addition {step : Step Mark Name} : step ∈ addition ↔
    (∃ first < 10, ∃ second < 10, step = see [((0, 0), digit first), ((0, 1), digit second)] (0, 2) (sum (first + second))) ∨
    step = firstCarry ∨ step = lastCarry ∨
    ∃ value < 19, ∃ carried < 2, step = writeDigit value carried ∨ step = writeCarry value carried := by
  simp [addition, digitSums, columns, List.mem_flatMap, List.mem_map, eq_comm, or_assoc]

/-- One of the steps for column addition, perhaps by way of uses that always apply. -/
def Bare (route : Route Mark Name) (step : Step Mark Name) : Prop :=
  ∃ (before : Route Mark Name) (name : Name), route = before ++ [(name, step)] ∧ ∀ part ∈ before, ∃ other, part.2 = always other

/-- These are the steps for column addition, and all of them. -/
structure Together (all : List (Route Mark Name)) : Prop where
  each : ∀ route ∈ all, ∃ step ∈ addition, Bare route step
  every : ∀ step ∈ addition, ∃ route ∈ all, Bare route step

theorem Bare.here {route : Route Mark Name} {step : Step Mark Name} (bare : Bare route step) (now : Page Mark) (place : Site) :
    ∃ name, route.here ⟨now, []⟩ place = Route.here ⟨now, []⟩ place [(name, step)] := by
  obtain ⟨before, name, rfl, uses⟩ := bare
  refine ⟨name, ?_⟩
  induction before with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨label, part⟩ := first
    obtain ⟨other, rfl⟩ := uses (label, part) (by simp)
    have ih := ih fun part member => uses part (by simp [member])
    cases rest with
    | nil => simp [Route.here, Step.fits, always, looks, finds]
    | cons next rest => simpa [Route.here, Step.fits, always, looks, finds] using ih

theorem Bare.sees {route : Route Mark Name} {step : Step Mark Name} (bare : Bare route step) : route.flatMap (·.2.sees) = step.sees := by
  obtain ⟨before, name, rfl, uses⟩ := bare
  have : before.flatMap (·.2.sees) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun part member => ?_
    obtain ⟨other, same⟩ := uses part member
    rw [same]; rfl
  simp [this]

theorem mem_here {route : Route Mark Name} {step : Step Mark Name} (bare : Bare route step) (plain : Plain step) {far : Site} {sign : Sign Mark}
    (does : step.does = .write far sign) {now : Page Mark} {place : Site} {act : Act Mark} (shows : step.shows = []) :
    act ∈ route.here ⟨now, []⟩ place ↔ ∃ names, looks now place step.sees (fun _ => none) = some names ∧
      ∃ mark, sign.value names = some mark ∧ now.at (shift place far) = none ∧ act = ⟨[], .written (shift place far) mark⟩ := by
  obtain ⟨name, same⟩ := bare.here now place
  rw [same]
  simp only [Route.here, List.mem_filterMap, Option.map_eq_some_iff, mem_fits_plain plain, shows, does, Doing.here]
  constructor
  · rintro ⟨⟨names, drops⟩, ⟨_, _, looked⟩, done, made, rfl⟩
    obtain ⟨mark, value, made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · exact ⟨names, looked, mark, value, by assumption, by simpa using made.symm⟩
    · simp at made
  · rintro ⟨names, looked, mark, value, blank, rfl⟩
    exact ⟨(names, []), ⟨by simp, rfl, looked⟩, .written (shift place far) mark, by simp [value, blank], by simp⟩

/-- A step fits wherever its situation is on the page and its place is blank. -/
theorem opens {all : List (Route Mark Name)} (together : Together all) {now : Page Mark}
    {far target : Site} {first mark : Mark} {rest : List (Site × Option Mark)}
    (member : see ((far, some first) :: rest) target mark ∈ addition (Name := Name))
    (place : Site) (seen : ∀ look ∈ (far, some first) :: rest, now.at (shift place look.1) = look.2)
    (blank : now.at (shift place target) = none) : fitting all ⟨now, []⟩ ≠ [] := by
  obtain ⟨route, belongs, bare⟩ := together.every _ member
  refine List.ne_nil_of_mem (a := ⟨[], .written (shift place target) mark⟩)
    (mem_fitting.mpr ⟨route, belongs, place, ?_, (mem_here bare ⟨rfl, rfl⟩ rfl rfl).mpr ⟨_, (looks_see ..).mpr ⟨rfl, seen⟩, mark, rfl, blank, rfl⟩⟩)
  have here := Page.mem_of_at (seen (far, some first) (by simp))
  simp only [Route.places, bare.sees, see, List.map_cons, Option.map_some, List.find?_cons, Option.isSome_some, List.mem_map]
  exact ⟨_, here, by simp [shift]⟩

theorem plain {step : Step Mark Name} (member : step ∈ addition) :
    Plain step ∧ step.shows = [] ∧ ∃ far sign, step.does = .write far sign := by
  rw [mem_addition] at member
  rcases member with ⟨_, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩ <;> exact ⟨⟨rfl, rfl⟩, rfl, _, _, rfl⟩

theorem fills {all : List (Route Mark Name)} (together : Together all) (problem : Problem) :
    Completes all (page problem) (finished problem) (blanks problem) := by
  have right : ∀ step : Step Mark Name, step ∈ addition → ∀ now, Midway (page problem) now (finished problem) → ∀ place names,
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
  have fits := fun {now far target first mark rest} => opens (now := now) (far := far) (target := target) (first := first) (mark := mark) (rest := rest) together
  refine ⟨⟨?_, ?_, ?_⟩, blanks_nodup problem, ?_, ?_⟩
  · intro route member part inside
    obtain ⟨step, belongs, before, name, rfl, uses⟩ := together.each route member
    rcases List.mem_append.mp inside with early | last
    · obtain ⟨other, same⟩ := uses part early
      rw [same]; exact ⟨rfl, rfl⟩
    · obtain rfl : part = (name, step) := by simpa using last
      exact (plain belongs).1
  · intro route member now midway place act here
    obtain ⟨step, belongs, bare⟩ := together.each route member
    obtain ⟨plain, shows, far, sign, does⟩ := plain belongs
    obtain ⟨names, looked, mark, value, blank, rfl⟩ := (mem_here bare plain does shows).mp here
    have right := right step belongs now midway place names looked
    refine ⟨⟨_, _, rfl, right.1 far sign mark does value blank⟩, fun part inside far none_ => right.2 far ?_⟩
    rw [← bare.sees]
    exact List.mem_flatMap.mpr ⟨part, inside, none_⟩
  · rintro ⟨x, y⟩ mark here
    rw [given_at] at here
    split at here <;> simp_all
  · rintro ⟨x, y⟩
    rw [mem_blanks, given_at]
    unfold finished
    grind
  · intro now ⟨becomes, kept⟩ ⟨⟨x, y⟩, member, empty⟩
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

/-! Mastery DAGs for addition. -/

def tasks : Tasks where
  Tag := Unit
  Problem _ := Problem
  Answer _ := Nat
  task _ := ⟨⟨(0, 0)⟩, fun problem answer => answer = problem.1 + problem.2, fun _ => ⟨_, rfl⟩⟩

theorem not_use {step : Step Mark Name} (member : step ∈ addition) (other : Name) : step.does ≠ .use other := by
  obtain ⟨_, _, _, _, does⟩ := plain member
  simp [does]

section General

variable {course : Course tasks Mark Name}

theorem solves (together : Together (course.steps ())) (shows : course.shows = fun _ => page)
    (reads : course.reads = fun _ => answer) : course.Solves := by
  intro _ problem
  have filled := fills together problem
  simp only [Course.start, shows, reads]
  refine ⟨⟨_, (filled.does _).mpr Rat.le_refl⟩, fun last reaches over => ?_⟩
  obtain ⟨digits, row, total⟩ := row problem
  exact ⟨_, answer_eq (filled.ends reaches over ▸ row), total⟩

/-- However the steps are divided among skills, doing a problem takes three marks for each column, the first carry, and the
last carry if there is one. -/
theorem does (together : Together (course.steps ())) (shows : course.shows = fun _ => page)
    (problem : Problem) (effort : Rat) : Does (course.steps ()) (fun _ => true) (course.start () problem) effort ↔
      ((3 * size problem + 1 + carryInto problem.1 problem.2 (size problem) : Nat) : Rat) ≤ effort := by
  rw [← blanks_length]
  simp only [Course.start, shows]
  exact (fills together problem).does effort

/-- With whatever it uses already mastered, learning a skill takes only the sizes of its own parts. -/
theorem learns (together : Together (course.steps ())) (shows : course.shows = fun _ => page) {mastered : List Name} {name : Name}
    (own : ∀ step ∈ course.skills name, step.uses = [])
    (known : ∀ step ∈ course.skills name, ∀ other, step.does = .use other → course.skills.Mastered mastered other)
    {effort : Nat} (enough : course.size name ≤ effort) : course.Learns mastered name effort := by
  refine ⟨[name], fun _ => Step.size, by simp, ?_, ?_, by simpa [Course.size] using enough⟩
  · intro part needs
    have : part = name := by
      induction needs with
      | self => rfl
      | used _ member uses new ih => subst ih; exact absurd (known _ member _ uses) new
    simp [this]
  · intro part here step member
    obtain rfl : part = name := by simpa using here
    refine ⟨Nat.le_refl _, ?_⟩
    rintro ⟨⟩ work act ⟨problem, first, before, after⟩ can _
    have filled := (fills together problem).toFills
    simp only [Course.start, shows] at before
    have midway := filled.reaches before ⟨_, filled.begin, rfl⟩
    have some_ := filled.some (part := course.through () part) fun route member => (List.mem_filter.mp member).1
    obtain ⟨now, midway, rfl⟩ := some_.reaches after midway
    rw [some_.load midway can]
    simp [Step.size, own step member]

end General

/-- The two skills, by name. -/
inductive Part where
  | digitSums
  | addition
deriving DecidableEq

/-- Column addition has its own steps, and uses digit sums. -/
def parts : Library Mark Part
  | .digitSums => digitSums
  | .addition => always .digitSums :: columns

theorem parts_together : Together (routes parts 2 .addition) where
  each route member := by
    obtain ⟨step, belongs, ⟨writes, rfl⟩ | ⟨fewer, other, _, does, rest, inside, rfl⟩⟩ := mem_routes.mp member
    · rcases List.mem_cons.mp belongs with rfl | belongs
      · exact absurd rfl (writes .digitSums)
      · exact ⟨step, List.mem_append_right _ belongs, [], .addition, rfl, by simp⟩
    · rcases List.mem_cons.mp belongs with rfl | belongs
      · cases does
        obtain ⟨step, belongs, ⟨_, rfl⟩ | ⟨_, other, _, does, _⟩⟩ := mem_routes.mp inside
        · exact ⟨step, List.mem_append_left _ belongs, [(.addition, always .digitSums)], .digitSums, rfl, by simp only [List.mem_singleton, forall_eq]; exact ⟨_, rfl⟩⟩
        · exact absurd does (not_use (List.mem_append_left _ belongs) other)
      · exact absurd does (not_use (List.mem_append_right _ belongs) other)
  every step member := by
    rcases List.mem_append.mp member with part | part
    · exact ⟨[(.addition, always .digitSums), (.digitSums, step)], mem_routes.mpr ⟨always .digitSums, by simp [parts],
        .inr ⟨1, .digitSums, rfl, rfl, _, mem_routes.mpr ⟨step, part, .inl ⟨not_use member, rfl⟩⟩, rfl⟩⟩,
        [(.addition, always .digitSums)], .digitSums, rfl, by simp only [List.mem_singleton, forall_eq]; exact ⟨_, rfl⟩⟩
    · exact ⟨[(.addition, step)], mem_routes.mpr ⟨step, List.mem_cons_of_mem _ part, .inl ⟨not_use member, rfl⟩⟩, [], .addition, rfl, by simp⟩

theorem parts_uses {name other : Part} {step : Step Mark Part} (member : step ∈ parts name) (uses : step.does = .use other) :
    name = .addition ∧ other = .digitSums := by
  cases name with
  | digitSums =>
    obtain ⟨_, _, _, _, does⟩ := plain (List.mem_append_left _ member)
    simp [does] at uses
  | addition =>
    rcases List.mem_cons.mp member with rfl | member
    · simpa [always, eq_comm] using uses
    · obtain ⟨_, _, _, _, does⟩ := plain (List.mem_append_right _ member)
      simp [does] at uses

theorem parts_own {name : Part} {step : Step Mark Part} (member : step ∈ parts name) : step.uses = [] := by
  cases name with
  | digitSums => exact (plain (List.mem_append_left _ member)).1.1
  | addition =>
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact (plain (List.mem_append_right _ member)).1.1

/-- Digit sums first, and then column addition. -/
noncomputable def sumsFirst : Course tasks Mark Part where
  skills := parts
  solver _ := .addition
  taught _ := by simp
  within _ _ _ member _ uses := by rw [(parts_uses member uses).2]; simp
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [.digitSums, .addition]
    nodup := by simp
    before := fun first second => first = .digitSums ∧ second = .addition
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; cases same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; cases same }

/-- The same two skills without the edge. -/
noncomputable def noEdge : Course tasks Mark Part := { sumsFirst with
  dag := {
    vertices := [.digitSums, .addition]
    nodup := by simp
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }
  taught := fun _ => by simp [sumsFirst]
  within := fun _ _ _ member _ uses => by rw [(parts_uses member uses).2]; simp }

/-- All of column addition as one skill. -/
noncomputable def allAtOnce : Course tasks Mark Unit where
  skills _ := addition
  solver _ := ()
  taught _ := by simp
  within _ _ _ _ _ _ := by simp
  shows _ := page
  reads _ := answer
  dag := {
    vertices := [()]
    nodup := by simp
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }

theorem whole_together : Together (routes (fun _ : Unit => addition) 1 ()) where
  each route member := by
    obtain ⟨step, belongs, ⟨_, rfl⟩ | ⟨_, other, _, does, _⟩⟩ := mem_routes.mp member
    · exact ⟨step, belongs, [], (), rfl, by simp⟩
    · exact absurd does (not_use belongs other)
  every step member := ⟨[((), step)], mem_routes.mpr ⟨step, member, .inl ⟨not_use member, rfl⟩⟩, [], (), rfl, by simp⟩

theorem size_sums : sumsFirst.size .digitSums = 300 := by change ((parts .digitSums).map Step.size).sum = 300; decide +kernel
theorem size_addition : sumsFirst.size .addition = 234 := by change ((parts .addition).map Step.size).sum = 234; decide +kernel
theorem size_whole : allAtOnce.size () = 533 := by change ((addition (Name := Unit)).map Step.size).sum = 533; decide +kernel

theorem sums_learns (mastered : List Part) (effort : Nat) (enough : 300 ≤ effort) : sumsFirst.Learns mastered .digitSums effort :=
  learns (course := sumsFirst) (name := .digitSums) parts_together rfl (fun _ member => parts_own (name := .digitSums) member)
    (fun _ member _ uses => by cases (parts_uses (name := .digitSums) member uses).1) (by rw [size_sums]; exact enough)

theorem addition_learns (effort : Nat) (enough : 234 ≤ effort) : sumsFirst.Learns [.digitSums] .addition effort :=
  learns (course := sumsFirst) (name := .addition) parts_together rfl (fun _ member => parts_own (name := .addition) member)
    (fun _ member _ uses => by rw [(parts_uses (name := .addition) member uses).2]; exact ⟨_, by simp, .refl⟩)
    (by rw [size_addition]; exact enough)

theorem before_sums : sumsFirst.before .digitSums = [] := by simp [Course.before, sumsFirst]
theorem before_addition : sumsFirst.before .addition = [.digitSums] := by simp [Course.before, sumsFirst]

/-- Learning takes 300 for the digit sums and 234 for the rest. -/
theorem sumsFirst_all (effort : Nat) : sumsFirst.LearnsAll effort ↔ 534 ≤ effort := by
  constructor
  · intro all
    have := all.size_le _ (parts := [.digitSums, .addition]) (by simp) (by simp [sumsFirst])
    simpa [size_sums, size_addition] using this
  · refine fun enough => ⟨fun | .digitSums => 300 | .addition => 234, ?_, by simpa [sumsFirst] using enough⟩
    rintro (_ | _) _
    · exact sums_learns _ _ (Nat.le_refl _)
    · rw [before_addition]; exact addition_learns _ (Nat.le_refl _)

theorem sumsFirst_each (effort : Nat) : sumsFirst.LearnsEach effort ↔ 300 ≤ effort := by
  constructor
  · intro each
    have := (each .digitSums (by simp [sumsFirst])).size_le _ (parts := [.digitSums]) (by simp) (by simpa using .self)
    simpa [size_sums] using this
  · rintro enough (_ | _) _
    · exact sums_learns _ _ enough
    · rw [before_addition]; exact addition_learns _ (by omega)

/-- Without digit sums mastered, column addition takes the effort of learning them as well. -/
theorem addition_unprepared {effort : Nat} (learns : sumsFirst.Learns [] .addition effort) : 534 ≤ effort := by
  have := learns.size_le _ (parts := [.digitSums, .addition]) (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.used .self (step := always .digitSums) (by simp [sumsFirst, parts]) rfl (by simp [Library.Mastered]), .self⟩)
  simpa [size_sums, size_addition] using this

theorem shown_page : page (7, 8) = [((0, 0), plus), ((-1, 0), digit 7), ((-1, 1), digit 8)] := by
  have one : size (7, 8) = 1 := by simp [size, width]
  simp only [page, givenSites, finished, one]; decide +kernel

/-- The edge helps: column addition takes 234 with digit sums mastered, and at least 534 without. -/
theorem useful : sumsFirst.Useful := by
  rintro first second ⟨⟨rfl, rfl⟩, _⟩
  refine ⟨⟨(), (7, 8), _, .refl, ⟨[], .written (-1, 2) (sum 15)⟩, ?_⟩, 234, ?_, fun learns => ?_⟩
  · change _ ∈ options (routes parts 2 .addition) ⟨page (7, 8), []⟩ ∧ ∃ route ∈ routes parts 2 .addition, _ ∈ route.acts ⟨page (7, 8), []⟩ ∧ _
    rw [shown_page]; decide +kernel
  · rw [before_addition]; exact addition_learns _ (Nat.le_refl _)
  · rw [before_addition] at learns
    have := addition_unprepared (by simpa using learns)
    omega

theorem sumsFirst_solves : sumsFirst.Solves := solves parts_together rfl rfl

theorem noEdge_addition {effort : Nat} (learns : noEdge.Learns (noEdge.before .addition) .addition effort) : 534 ≤ effort := by
  have none_ : noEdge.before .addition = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun _ member => (Course.mem_before _).mp member
  rw [none_] at learns
  have := learns.size_le _ (parts := [.digitSums, .addition]) (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.used .self (step := always .digitSums) (by simp [noEdge, sumsFirst, parts]) rfl (by simp [Library.Mastered]), .self⟩)
  change sumsFirst.size .digitSums + (sumsFirst.size .addition + 0) ≤ effort at this
  simpa [size_sums, size_addition] using this

theorem noEdge_each {effort : Nat} (each : noEdge.LearnsEach effort) : 534 ≤ effort :=
  noEdge_addition (each .addition (by simp [noEdge]))

theorem noEdge_all {effort : Nat} (all : noEdge.LearnsAll effort) : 834 ≤ effort := by
  obtain ⟨share, learns, sum⟩ := all
  have one := (learns .digitSums (by simp [noEdge])).size_le _ (parts := [.digitSums]) (by simp) (by simpa using .self)
  change sumsFirst.size .digitSums + 0 ≤ share .digitSums at one
  have two := noEdge_addition (learns .addition (by simp [noEdge]))
  simp [noEdge] at sum
  rw [size_sums] at one
  omega

/-- Taking the edge away makes the DAG worse. -/
theorem edge_better : sumsFirst.Better noEdge := by
  refine ⟨sumsFirst_solves, solves parts_together rfl rfl, ⟨?_, ?_, fun _ _ _ => id⟩, fun back => ?_⟩
  · intro effort all; rw [sumsFirst_all]; have := noEdge_all all; omega
  · intro effort each; rw [sumsFirst_each]; have := noEdge_each each; omega
  · have := noEdge_each (back.2.1 300 ((sumsFirst_each 300).mpr (Nat.le_refl _)))
    omega

/-! Column addition as one skill is a tradeoff: there is no use of digit sums to learn, and the hardest skill takes 533. -/

theorem allAtOnce_learns (mastered : List Unit) (effort : Nat) (enough : 533 ≤ effort) : allAtOnce.Learns mastered () effort :=
  learns (course := allAtOnce) whole_together rfl (fun _ member => (plain (Name := Unit) member).1.1)
    (fun _ member other uses => absurd uses (not_use (Name := Unit) member other)) (by rw [size_whole]; exact enough)

theorem allAtOnce_all (effort : Nat) : allAtOnce.LearnsAll effort ↔ 533 ≤ effort := by
  constructor
  · intro all
    have := all.size_le _ (parts := [()]) (by simp) (by simp [allAtOnce])
    simpa [size_whole] using this
  · exact fun enough => ⟨fun _ => 533, fun _ _ => allAtOnce_learns _ _ (Nat.le_refl _), by simpa [allAtOnce] using enough⟩

theorem allAtOnce_each (effort : Nat) : allAtOnce.LearnsEach effort ↔ 533 ≤ effort := by
  constructor
  · intro each
    have := (each () (by simp [allAtOnce])).size_le _ (parts := [()]) (by simp) (fun _ _ => .self)
    simpa [size_whole] using this
  · exact fun enough _ _ => allAtOnce_learns _ _ enough

theorem tradeoff : ¬ sumsFirst.NoWorse allAtOnce ∧ ¬ allAtOnce.NoWorse sumsFirst := by
  constructor
  · intro no
    have := (sumsFirst_all 533).mp (no.1 533 ((allAtOnce_all 533).mpr (Nat.le_refl _)))
    omega
  · intro no
    have := (allAtOnce_each 300).mp (no.2.1 300 ((sumsFirst_each 300).mpr (Nat.le_refl _)))
    omega

/-! Dividing the same steps among many skills. -/

section Divided

variable (course : Course tasks Mark Name) {pieces : List Name}

theorem divided_size (whole : pieces.flatMap course.skills = addition) : (pieces.map course.size).sum = 533 := by
  have flat : ∀ list : List Name, (list.map course.size).sum = ((list.flatMap course.skills).map (·.size)).sum := by
    intro list; induction list with
    | nil => rfl
    | cons first rest ih => simp [Course.size, ih]
  rw [flat, whole]
  have same : (addition (Name := Name)).map (·.size) = (addition (Name := Unit)).map (·.size) := by
    simp only [addition, digitSums, columns, List.map_append, List.map_flatMap, List.map_map, List.map_cons, List.map_nil]; rfl
  rw [same]; exact size_whole

/-- A skill that uses all these others has a part for each. -/
theorem uses_size {name : Name} (distinct : pieces.Nodup) (uses : ∀ piece ∈ pieces, ∃ step ∈ course.skills name, step.does = .use piece) :
    pieces.length ≤ course.size name := by
  let used : Step Mark Name → Option Name := fun step => match step.does with | .use other => some other | _ => none
  have one : (pieces.map fun _ => 1).sum ≤ (((course.skills name).filterMap used).map fun _ => 1).sum :=
    Course.sum_le distinct (fun piece member => by
      obtain ⟨step, belongs, does⟩ := uses piece member
      exact List.mem_filterMap.mpr ⟨step, belongs, by simp [used, does]⟩) fun _ _ => Nat.le_refl _
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one] at one
  have two : ((course.skills name).filterMap used).length ≤ (course.skills name).length := List.length_filterMap_le _ _
  have three : ∀ list : List (Step Mark Name), list.length ≤ (list.map (·.size)).sum := by
    intro list; induction list with
    | nil => simp
    | cons first rest ih =>
      have : 1 ≤ first.size := by unfold Step.size; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := three (course.skills name)
  unfold Course.size; omega

variable {name : Name} (distinct : pieces.Nodup) (separate : name ∉ pieces) (whole : pieces.flatMap course.skills = addition)
  (uses : ∀ piece ∈ pieces, ∃ step ∈ course.skills name, step.does = .use piece)
include distinct separate whole uses

/-- Divide the steps for column addition among any skills, with one more skill that uses them all. In total, learning them
takes at least 533, and one more for each piece. -/
theorem divided_all (taught : ∀ part ∈ name :: pieces, part ∈ course.dag.vertices) {effort : Nat} (all : course.LearnsAll effort) :
    533 + pieces.length ≤ effort := by
  have := all.size_le _ (List.nodup_cons.mpr ⟨separate, distinct⟩) taught
  have := uses_size course distinct uses
  have := divided_size course whole
  simp only [List.map_cons, List.sum_cons] at *
  omega

/-- If the pieces aren't prerequisites, all that effort is needed for the one skill that uses them. -/
theorem divided_apart (taught : name ∈ course.dag.vertices) (none_ : course.before name = []) {effort : Nat}
    (each : course.LearnsEach effort) : 533 + pieces.length ≤ effort := by
  have learns := each name taught
  rw [none_] at learns
  have := learns.size_le _ (List.nodup_cons.mpr ⟨separate, distinct⟩) (by
    intro part member
    rcases List.mem_cons.mp member with rfl | member
    · exact .self
    · obtain ⟨step, belongs, does⟩ := uses part member
      exact .used .self belongs does (by simp [Library.Mastered]))
  have := uses_size course distinct uses
  have := divided_size course whole
  simp only [List.map_cons, List.sum_cons] at *
  omega

/-- So dividing the steps further never beats learning digit sums first. -/
theorem divided_not_better (more : 2 ≤ pieces.length) (taught : ∀ part ∈ name :: pieces, part ∈ course.dag.vertices) :
    ¬ course.Better sumsFirst := by
  intro better
  have := divided_all course distinct separate whole uses taught (better.2.2.1.1 534 ((sumsFirst_all 534).mpr (Nat.le_refl _)))
  omega

end Divided

/-! With nothing to bring them together, the steps as separate skills don't add numbers at all. -/

/-- Skill `number` has one step for column addition and nothing else. -/
def singles (number : Nat) : List (Step Mark Nat) := (addition[number]?).toList

/-- Take the first option, this many times. -/
def run (all : List (Route Mark Nat)) : Nat → Work Mark → Work Mark
  | 0, work => work
  | count + 1, work => match options all work with
    | [] => work
    | act :: _ => run all count (work.after act)

theorem run_reaches (all : List (Route Mark Nat)) : ∀ count work, Reaches all work (run all count work)
  | 0, _ => .refl
  | count + 1, work => by
    unfold run
    cases here : options all work with
    | nil => exact .refl
    | cons act rest => exact .step (by simp [here]) (run_reaches all count _)

theorem singles_stop : ∀ number < 178, let last := run (routes singles 0 number) 3 ⟨page (7, 8), []⟩
    options (routes singles 0 number) last = [] ∧ last.page.at (site 0 3) = none := by
  rw [shown_page]; decide +kernel

theorem singles_routes (number count : Nat) : routes singles count number = routes singles 0 number := by
  have write : ∀ step ∈ singles number, ∀ other, step.does ≠ .use other := fun step member =>
    not_use (List.mem_of_getElem? (by simpa [singles] using member))
  cases count with
  | zero => rfl
  | succ count =>
    simp only [routes]
    generalize singles number = list at write
    induction list with
    | nil => rfl
    | cons first rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih fun step member => write step (by simp [member])]
      have := write first (by simp)
      cases does : first.does <;> simp_all

theorem singles_fail (course : Course tasks Mark Nat) (skills : course.skills = singles) (shows : course.shows = fun _ => page)
    (reads : course.reads = fun _ => answer) (known : course.solver () < 178) : ¬ course.Solves := by
  intro solves
  obtain ⟨over, blank⟩ := singles_stop _ known
  have same : course.steps () = routes singles 0 (course.solver ()) := by
    rw [← singles_routes _ course.dag.vertices.length, ← skills]; rfl
  have := (solves () (7, 8)).2 _ (by simp only [Course.start, same, shows]; exact run_reaches _ 3 _) (by rw [same]; exact over)
  obtain ⟨number, read, right⟩ := this
  rw [reads] at read
  simp only [answer] at read
  split at read
  · rename_i row
    have first := row.choose_spec 0
    rw [blank] at first
    have none_ : row.choose = [] := by
      cases here : row.choose with
      | nil => rfl
      | cons => simp [here] at first
    rw [none_] at read
    cases read
    simp [tasks, value] at right
  · cases read

/-! Adding both digits and the carry in one go, without writing the sums, takes fewer marks and far more steps to learn. -/

def inOneGo : List (Step Mark Unit) := [firstCarry, lastCarry] ++ (List.range 10).flatMap fun first =>
  (List.range 10).flatMap fun second => (List.range 2).flatMap fun carried =>
    let seen := [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -1), some (carry carried))]
    [see seen (0, 3) (digit ((first + second + carried) % 10)), see seen (-1, -1) (carry ((first + second + carried) / 10))]

theorem size_inOneGo : (inOneGo.map (·.size)).sum = 1605 := by decide +kernel
#guard average (routes (fun _ => inOneGo) 0 ()) (fun _ => true) 6 ⟨page (47, 58), []⟩ = 6 ∧ OverWithin (routes (fun _ => inOneGo) 0 ()) 6 ⟨page (47, 58), []⟩
#guard average (routes parts 2 .addition) (fun _ => true) 8 ⟨page (47, 58), []⟩ = 8

#print axioms edge_better
#print axioms useful
#print axioms divided_not_better
#print axioms singles_fail
end Ink.ColumnAddition
