import Decimal
import ColumnMarks
import Filling

/-! Column subtraction with borrowing, for numbers of any length. The top number is at least as large as the bottom one. Both are written with the
same number of digits, so there can be zeros in front.

A learner works from the right. A small 1 over a column says that a ten was borrowed from it, and a small 0 that none was. The learner first
notes what is left of the top digit after that. If this is less than the bottom digit, they borrow from the next column. Then they write
down what they take the bottom digit from, such as 13, and recall the difference. When a ten has to come from a 0, the 0 becomes a 9, and
the ten is borrowed from the column after that.

Answers may have zeros in front, as in 103 − 98 = 005. -/

set_option autoImplicit false

namespace Ink.Subtracting

open Decimal Columns Columns.Mark

/-! The rules. The digits are in rows 0 and 1, and the answer goes in row 3. Row −1 has what was borrowed from a column, row −2 what is
left of its top digit, and row −3 what the bottom digit is taken from. -/

def firstLent : Step Mark := see [((0, 0), minus)] (-1, -1) (lent 0)
def keep (top : Nat) : Step Mark := see [((0, 0), digit top), ((0, -1), lent 0)] (0, -2) (left top)
def oneLess (rest : Nat) : Step Mark := see [((0, 0), digit (rest + 1)), ((0, -1), lent 1)] (0, -2) (left rest)
def fromZero : Step Mark := see [((0, 0), digit 0), ((0, -1), lent 1)] (0, -2) nine
/-- See whether the bottom digit is too large, and borrow if it is. -/
def lend (rest bottom : Nat) : Step Mark := see [((0, 0), left rest), ((0, 3), digit bottom)] (-1, 1) (lent (if rest < bottom then 1 else 0))
def lendNine : Step Mark := see [((0, 0), nine)] (-1, 1) (lent 1)
def take (rest borrowed : Nat) : Step Mark := see [((0, 0), left rest), ((-1, 1), lent borrowed)] (0, -1) (now (rest + 10 * borrowed))
def takeNine : Step Mark := see [((0, 0), nine)] (0, -1) (now 9)
def difference (value bottom : Nat) : Step Mark := see [((0, 0), now value), ((0, 4), digit bottom)] (0, 6) (digit (value - bottom))

/-- 15 − 8 = 7, and so on, when the answer is a single digit. -/
def differences : List (Step Mark) := (List.range 10).flatMap fun bottom => (List.range 10).map fun answer => difference (bottom + answer) bottom

/-- Subtracting when no digit is too large, as in 58 − 23. -/
def withoutBorrowing : List (Step Mark) := firstLent :: (List.range 10).map keep ++
  ((List.range 10).flatMap fun rest => (List.range (rest + 1)).map (lend rest)) ++ (List.range 10).map (take · 0)

/-- Borrowing from a digit that isn't 0, as in 53 − 28. -/
def borrowing : List (Step Mark) := (List.range 9).map oneLess ++
  ((List.range 10).flatMap fun bottom => (List.range bottom).map (lend · bottom)) ++ (List.range 9).map (take · 1)

/-- Borrowing from a 0, as in 503 − 128. -/
def borrowingFromZero : List (Step Mark) := [fromZero, lendNine, takeNine]

def inSteps : List (Step Mark) := differences ++ withoutBorrowing ++ borrowing ++ borrowingFromZero

/-! The question, and the finished page. -/

/-- Two numbers, both written with this many digits. The first is at least as large as the second. -/
structure Problem where
  first : Nat
  second : Nat
  less : second ≤ first
  places : Nat
  fits : width first ≤ places
deriving DecidableEq

/-- Two numbers that can be subtracted. -/
abbrev Numbers := {numbers : Nat × Nat // numbers.2 ≤ numbers.1}

/-- The problem without zeros in front of the first number. -/
def shortest (numbers : Numbers) : Problem := ⟨numbers.val.1, numbers.val.2, numbers.property, width numbers.val.1, Nat.le_refl _⟩

def top (problem : Problem) (column : Nat) : Nat := digitOf problem.first column
def bottom (problem : Problem) (column : Nat) : Nat := digitOf problem.second column
def size (problem : Problem) : Nat := problem.places

theorem lt_size (problem : Problem) : problem.first < 10 ^ size problem := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) problem.fits)
theorem size_pos (problem : Problem) : 0 < size problem := Nat.lt_of_lt_of_le (width_pos _) problem.fits

/-- Whether a ten is borrowed from this column. -/
def borrowed (problem : Problem) : Nat → Nat
  | 0 => 0
  | column + 1 => if top problem column < bottom problem column + borrowed problem column then 1 else 0

/-- What the bottom digit is taken from. -/
def taken (problem : Problem) (column : Nat) : Nat := top problem column + 10 * borrowed problem (column + 1) - borrowed problem column

/-- Column 0 is the units column, just left of the minus sign. -/
def site (column : Nat) (row : Int) : Site := (-1 - column, row)

/-- What belongs in this row of a column. -/
def cell (problem : Problem) (column : Nat) (row : Int) : Option Mark :=
  if row = -1 then if column ≤ size problem then some (lent (borrowed problem column)) else none
  else if column < size problem then
    if row = 0 then some (digit (top problem column))
    else if row = 1 then some (digit (bottom problem column))
    else if row = -2 then some (if borrowed problem column = 0 then left (top problem column) else if top problem column = 0 then nine else left (top problem column - 1))
    else if row = -3 then some (now (taken problem column))
    else if row = 3 then some (digit (taken problem column - bottom problem column))
    else none
  else none

def finished (problem : Problem) (place : Site) : Option Mark :=
  if place = (0, 0) then some minus else if 0 ≤ place.1 then none else cell problem (-1 - place.1).toNat place.2

def givenSites (problem : Problem) : List Site := (0, 0) :: (List.range (size problem)).flatMap fun column => [site column 0, site column 1]

/-- The question as shown. -/
def page (problem : Problem) : Page Mark := (givenSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

/-- The places that are left to fill. -/
def blanks (problem : Problem) : List Site :=
  (List.range (size problem + 1)).map (site · (-1)) ++ ([-2, -3, 3] : List Int).flatMap fun row => (List.range (size problem)).map (site · row)

/-- The rule that fills this place. -/
def ruleAt (problem : Problem) (place : Site) : Step Mark :=
  let column := (-1 - place.1).toNat
  let rest := top problem column - borrowed problem column
  let zero := borrowed problem column = 1 ∧ top problem column = 0
  if place.2 = -1 then match column with
    | 0 => firstLent
    | before + 1 => if borrowed problem before = 1 ∧ top problem before = 0 then lendNine else lend (top problem before - borrowed problem before) (bottom problem before)
  else if place.2 = -2 then if borrowed problem column = 0 then keep (top problem column) else if top problem column = 0 then fromZero else oneLess (top problem column - 1)
  else if place.2 = -3 then if zero then takeNine else take rest (borrowed problem (column + 1))
  else difference (taken problem column) (bottom problem column)

theorem borrowed_le (problem : Problem) : ∀ column, borrowed problem column = 0 ∨ borrowed problem column = 1
  | 0 => .inl rfl
  | column + 1 => by unfold borrowed; split <;> simp

theorem back (column : Nat) : (-1 - (-1 - (column : Int))).toNat = column := by omega

theorem finished_site (problem : Problem) (column : Nat) (row : Int) : finished problem (site column row) = cell problem column row := by
  unfold finished site
  rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), back]

/-- Every place left of the minus sign is in some column. -/
theorem site_of {x : Int} (left : x < 0) (y : Int) : (x, y) = site (-1 - x).toNat y := by simp only [site, Prod.mk.injEq, and_true]; omega

theorem mem_given {problem : Problem} {column : Nat} {row : Int} : site column row ∈ givenSites problem ↔ column < size problem ∧ (row = 0 ∨ row = 1) := by
  simp only [givenSites, List.mem_cons, List.mem_flatMap, List.mem_range, site, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (first | ⟨other, few, first | first⟩) <;> omega
  · rintro ⟨few, row⟩; exact .inr ⟨column, few, by omega⟩

theorem given_at (problem : Problem) (column : Nat) (row : Int) :
    (page problem).at (site column row) = if column < size problem ∧ (row = 0 ∨ row = 1) then cell problem column row else none := by
  rw [page, Page.at_built]; simp only [mem_given, finished_site]

theorem page_right (problem : Problem) (x y : Int) (right : 0 ≤ x) : (page problem).at (x, y) = finished problem (x, y) := by
  rw [page, Page.at_built]
  split
  · rfl
  · rename_i out
    unfold finished
    rw [ite_eq_right (by rintro same; exact out (same ▸ List.mem_cons_self)), ite_eq_left right]

theorem mem_blanks {problem : Problem} {x y : Int} : (x, y) ∈ blanks problem ↔ ∃ column : Nat, x = -1 - column ∧
    ((y = -1 ∧ column ≤ size problem) ∨ ((y = -2 ∨ y = -3 ∨ y = 3) ∧ column < size problem)) := by
  simp only [blanks, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, site, Prod.mk.injEq]
  constructor
  · rintro (⟨column, few, rfl, rfl⟩ | ⟨row, which, column, few, rfl, rfl⟩)
    · exact ⟨column, rfl, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨column, rfl, .inr ⟨which, few⟩⟩
  · rintro ⟨column, rfl, ⟨rfl, few⟩ | ⟨which, few⟩⟩
    · exact .inl ⟨column, by omega, rfl, rfl⟩
    · exact .inr ⟨y, which, column, few, rfl, rfl⟩

theorem blank_site {problem : Problem} {column : Nat} {row : Int} : site column row ∈ blanks problem ↔
    (row = -1 ∧ column ≤ size problem) ∨ ((row = -2 ∨ row = -3 ∨ row = 3) ∧ column < size problem) := by
  rw [site, mem_blanks]
  exact ⟨fun ⟨other, same, here⟩ => by obtain rfl : column = other := by omega
                                       exact here, fun here => ⟨column, rfl, here⟩⟩

theorem blanks_nodup (problem : Problem) : (blanks problem).Nodup := by
  have row : ∀ count y, ((List.range count).map (site · y)).Nodup := fun count y =>
    List.Pairwise.map _ (fun _ _ different same => different (by simp [site] at same; omega)) List.nodup_range
  refine List.nodup_append.mpr ⟨row _ _, List.pairwise_flatMap.mpr ⟨fun _ _ => row _ _, ?_⟩, ?_⟩
  · refine (by decide : ([-2, -3, 3] : List Int).Nodup).imp fun different => ?_
    intro one first other second same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp first; obtain ⟨_, _, rfl⟩ := List.mem_map.mp second
    simp [site] at same; exact different same.2
  · intro one first other second same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
    simp only [List.mem_flatMap, List.mem_map] at second
    obtain ⟨_, which, _, _, rfl⟩ := second
    simp [site] at same which; omega

/-! Every rule writes what belongs, and it is the rule for its place. -/

def Rule (step : Step Mark) : Prop := step = firstLent ∨ (∃ value, step = keep value) ∨ (∃ rest, step = oneLess rest) ∨ step = fromZero ∨
  (∃ rest bottom, step = lend rest bottom) ∨ step = lendNine ∨ (∃ rest borrowed, step = take rest borrowed) ∨ step = takeNine ∨
  ∃ value bottom, step = difference value bottom

theorem inSteps_rule : ∀ step ∈ inSteps, Rule step := by
  intro step member
  simp only [inSteps, differences, withoutBorrowing, borrowing, borrowingFromZero, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.not_mem_nil, or_false] at member
  unfold Rule
  grind

section Finished

variable {problem : Problem} {x y : Int}

theorem of_minus (here : finished problem (x, y) = some minus) : x = 0 ∧ y = 0 := by
  unfold finished cell at here; grind (splits := 25)

theorem of_lent {value : Nat} (here : finished problem (x, y) = some (lent value)) :
    ∃ column : Nat, x = -1 - column ∧ y = -1 ∧ column ≤ size problem ∧ value = borrowed problem column := by
  unfold finished cell at here; exact ⟨(-1 - x).toNat, by grind (splits := 25)⟩

theorem of_left {value : Nat} (here : finished problem (x, y) = some (left value)) : ∃ column : Nat, x = -1 - column ∧ y = -2 ∧ column < size problem ∧
    ¬ (borrowed problem column = 1 ∧ top problem column = 0) ∧ value = top problem column - borrowed problem column := by
  have := borrowed_le problem (-1 - x).toNat
  unfold finished cell at here; exact ⟨(-1 - x).toNat, by grind (splits := 25)⟩

theorem of_nine (here : finished problem (x, y) = some nine) : ∃ column : Nat, x = -1 - column ∧ y = -2 ∧ column < size problem ∧
    borrowed problem column = 1 ∧ top problem column = 0 := by
  have := borrowed_le problem (-1 - x).toNat
  unfold finished cell at here; exact ⟨(-1 - x).toNat, by grind (splits := 25)⟩

theorem of_now {value : Nat} (here : finished problem (x, y) = some (now value)) :
    ∃ column : Nat, x = -1 - column ∧ y = -3 ∧ column < size problem ∧ value = taken problem column := by
  unfold finished cell at here; exact ⟨(-1 - x).toNat, by grind (splits := 25)⟩

end Finished

section Cells

variable {problem : Problem} {column : Nat} (few : column < size problem)
include few

theorem top_cell : finished problem (site column 0) = some (digit (top problem column)) := by rw [finished_site]; simp [cell, few]
theorem bottom_cell : finished problem (site column 1) = some (digit (bottom problem column)) := by rw [finished_site]; simp [cell, few]
theorem now_cell : finished problem (site column (-3)) = some (now (taken problem column)) := by rw [finished_site]; simp [cell, few]
theorem answer_cell : finished problem (site column 3) = some (digit (taken problem column - bottom problem column)) := by rw [finished_site]; simp [cell, few]

theorem nine_cell (zero : borrowed problem column = 1 ∧ top problem column = 0) : finished problem (site column (-2)) = some nine := by
  rw [finished_site]; simp [cell, few, zero]

theorem left_cell (zero : ¬ (borrowed problem column = 1 ∧ top problem column = 0)) :
    finished problem (site column (-2)) = some (left (top problem column - borrowed problem column)) := by
  rw [finished_site]
  rcases borrowed_le problem column with same | same <;> simp [cell, few, same]
  simpa [same] using zero

end Cells

theorem top_inside {problem : Problem} {column : Nat} {mark : Mark} (here : finished problem (site column 0) = some mark) : column < size problem := by
  refine Nat.lt_of_not_le fun past => ?_
  have := (finished_site problem column 0).symm.trans here; simp [cell, Nat.not_lt.mpr past] at this

theorem lent_cell {problem : Problem} {column : Nat} (few : column ≤ size problem) :
    finished problem (site column (-1)) = some (lent (borrowed problem column)) := by rw [finished_site]; simp [cell, few]

/-- What is borrowed next, if the column isn't a 0 that something was borrowed from. -/
theorem borrowed_next {problem : Problem} {column : Nat} (zero : ¬ (borrowed problem column = 1 ∧ top problem column = 0)) :
    borrowed problem (column + 1) = if top problem column - borrowed problem column < bottom problem column then 1 else 0 := by
  have := borrowed_le problem column
  rw [borrowed]; split <;> split <;> omega

theorem borrowed_zero {problem : Problem} {column : Nat} (zero : borrowed problem column = 1 ∧ top problem column = 0) : borrowed problem (column + 1) = 1 := by
  rw [borrowed, ite_eq_left (by omega)]

theorem rule_lent {problem : Problem} {column : Nat} : ruleAt problem (site (column + 1) (-1)) = if borrowed problem column = 1 ∧ top problem column = 0 then lendNine
    else lend (top problem column - borrowed problem column) (bottom problem column) := by simp only [ruleAt, site, back]; simp
theorem rule_first {problem : Problem} : ruleAt problem (site 0 (-1)) = firstLent := by simp only [ruleAt, site, back]; simp
theorem rule_left {problem : Problem} {column : Nat} : ruleAt problem (site column (-2)) = if borrowed problem column = 0 then keep (top problem column)
    else if top problem column = 0 then fromZero else oneLess (top problem column - 1) := by simp only [ruleAt, site, back]; simp
theorem rule_now {problem : Problem} {column : Nat} : ruleAt problem (site column (-3)) = if borrowed problem column = 1 ∧ top problem column = 0 then takeNine
    else take (top problem column - borrowed problem column) (borrowed problem (column + 1)) := by simp only [ruleAt, site, back]; simp
theorem rule_answer {problem : Problem} {column : Nat} : ruleAt problem (site column 3) = difference (taken problem column) (bottom problem column) := by
  simp only [ruleAt, site, back]; simp

theorem next (column : Nat) (row : Int) : ((-1 - (column : Int)) + -1, row) = site (column + 1) row := by simp only [site, Prod.mk.injEq, and_true]; omega

theorem fit {problem : Problem} {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (rule : Rule (see sees target mark)) {place : Site}
    (seen : ∀ look ∈ sees, finished problem (shift place look.1) = look.2) :
    finished problem (shift place target) = some mark ∧ ruleAt problem (shift place target) = see sees target mark := by
  obtain ⟨x, y⟩ := place
  rcases rule with same | ⟨value, same⟩ | ⟨rest, same⟩ | same | ⟨rest, low, same⟩ | same | ⟨rest, more, same⟩ | same | ⟨value, low, same⟩ <;>
    rw [same] <;> obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;> clear same <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen ⊢
  · obtain ⟨rfl, rfl⟩ := of_minus seen
    exact ⟨lent_cell (Nat.zero_le _), rule_first⟩
  · obtain ⟨here, over⟩ := seen
    obtain ⟨column, rfl, row, _, held⟩ := of_lent over
    obtain rfl : y = 0 := by omega
    have few := top_inside here
    cases (top_cell few).symm.trans here
    exact ⟨by have := left_cell few (by omega); rwa [← held] at this, (rule_left (column := column)).trans (by simp [← held])⟩
  · obtain ⟨here, over⟩ := seen
    obtain ⟨column, rfl, row, _, held⟩ := of_lent over
    obtain rfl : y = 0 := by omega
    have few := top_inside here
    have is_ := (top_cell few).symm.trans here
    simp only [Option.some.injEq, digit.injEq] at is_
    exact ⟨by have := left_cell few (by omega); rwa [← held, is_] at this, (rule_left (column := column)).trans (by simp [← held, is_])⟩
  · obtain ⟨here, over⟩ := seen
    obtain ⟨column, rfl, row, _, held⟩ := of_lent over
    obtain rfl : y = 0 := by omega
    have few := top_inside here
    have is_ := (top_cell few).symm.trans here
    simp only [Option.some.injEq, digit.injEq] at is_
    exact ⟨nine_cell few ⟨held.symm, is_⟩, (rule_left (column := column)).trans (by simp [← held, is_])⟩
  · obtain ⟨here, under⟩ := seen
    obtain ⟨column, rfl, rfl, few, zero, rfl⟩ := of_left here
    cases (bottom_cell few).symm.trans under
    rw [show ((-2 : Int) + 1) = -1 from rfl, next, lent_cell (by omega), borrowed_next zero, rule_lent, ite_eq_right zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨column, rfl, rfl, few, zero⟩ := of_nine seen
    rw [show ((-2 : Int) + 1) = -1 from rfl, next, lent_cell (by omega), borrowed_zero zero, rule_lent, ite_eq_left zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨here, over⟩ := seen
    obtain ⟨column, rfl, rfl, few, zero, rfl⟩ := of_left here
    rw [show ((-2 : Int) + 1) = -1 from rfl, next, lent_cell (by omega)] at over
    simp only [Option.some.injEq, lent.injEq] at over
    subst over
    refine ⟨(now_cell few).trans ?_, rule_now.trans (ite_eq_right zero)⟩
    have := borrowed_le problem column
    simp only [Option.some.injEq, now.injEq, taken]; omega
  · obtain ⟨column, rfl, rfl, few, zero⟩ := of_nine seen
    refine ⟨(now_cell few).trans ?_, rule_now.trans (ite_eq_left zero)⟩
    simp only [taken, borrowed_zero zero, zero.1, zero.2]
  · obtain ⟨here, under⟩ := seen
    obtain ⟨column, rfl, rfl, few, rfl⟩ := of_now here
    cases (bottom_cell few).symm.trans under
    exact ⟨answer_cell few, rule_answer⟩

theorem seeing {step : Step Mark} (rule : Rule step) : Seeing step := by
  rcases rule with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩

/-! Every way of working fills in the page. -/

/-- An order in which the places can be filled. -/
def rank (place : Site) : Nat :=
  let column := (-1 - place.1).toNat
  if place.2 = -1 then 10 * column else if place.2 = -2 then 10 * column + 1 else if place.2 = -3 then 10 * column + 11 else 10 * column + 12

theorem rank_site (column : Nat) (row : Int) :
    rank (site column row) = if row = -1 then 10 * column else if row = -2 then 10 * column + 1 else if row = -3 then 10 * column + 11 else 10 * column + 12 := by
  simp only [rank, site, back]

/-- The rule for a place goes by marks that belong there, each given or in a place that comes earlier. -/
theorem cue {problem : Problem} {place : Site} (due : place ∈ blanks problem) : ∃ from_ sees target mark, ruleAt problem place = see sees target mark ∧
    shift from_ target = place ∧ ∀ look ∈ sees, finished problem (shift from_ look.1) = look.2 ∧
      (shift from_ look.1 ∈ givenSites problem ∨ shift from_ look.1 ∈ blanks problem ∧ rank (shift from_ look.1) < rank place) := by
  obtain ⟨x, y⟩ := place
  obtain ⟨column, rfl, here⟩ := mem_blanks.mp due
  change ∃ from_ sees target mark, ruleAt problem (site column y) = _ ∧ shift from_ target = site column y ∧
    ∀ look ∈ sees, _ ∧ (_ ∨ _ ∧ rank _ < rank (site column y))
  have down : ∀ (column : Nat) (from_ row : Int), shift (site column from_) (0, row) = site column (from_ + row) := by intros; simp [shift, site]
  have over : ∀ (column : Nat) (from_ row : Int), shift (site column from_) (-1, row) = site (column + 1) (from_ + row) := by
    intros; simp only [shift, site, Prod.mk.injEq, and_true]; omega
  have borrowed_ := borrowed_le problem column
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
  · cases column with
    | zero => exact ⟨(0, 0), _, _, _, rule_first, rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact ⟨rfl, .inl List.mem_cons_self⟩⟩
    | succ column =>
      have few : column < size problem := by omega
      rw [rule_lent]
      split
      · rename_i zero
        refine ⟨site column (-2), _, _, _, rfl, over _ _ _, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, down, rank_site, blank_site]
        exact ⟨nine_cell few zero, .inr ⟨by simp [few], by simp; omega⟩⟩
      · rename_i zero
        refine ⟨site column (-2), _, _, _, rfl, over _ _ _, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, down, rank_site, blank_site, mem_given]
        exact ⟨⟨left_cell few zero, .inr ⟨by simp [few], by simp; omega⟩⟩, bottom_cell few, .inl (by simp [few])⟩
  · have both : ∀ {mark other}, digit (top problem column) = mark → lent (borrowed problem column) = other → ∀ look ∈ [(((0, 0) : Site), some mark), ((0, -1), some other)],
        finished problem (shift (site column 0) look.1) = look.2 ∧ (shift (site column 0) look.1 ∈ givenSites problem ∨
          shift (site column 0) look.1 ∈ blanks problem ∧ rank (shift (site column 0) look.1) < rank (site column (-2))) := by
      rintro _ _ rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, down, rank_site, blank_site, mem_given]
      exact ⟨⟨top_cell few, .inl (by simp [few])⟩, lent_cell (by omega), .inr ⟨.inl ⟨rfl, by omega⟩, by simp⟩⟩
    rw [rule_left]
    split
    · exact ⟨site column 0, _, _, _, rfl, down _ _ _, both rfl (by simp [*])⟩
    · split
      · exact ⟨site column 0, _, _, _, rfl, down _ _ _, both (by simp [*]) (by congr 1; omega)⟩
      · exact ⟨site column 0, _, _, _, rfl, down _ _ _, both (by congr 1; omega) (by congr 1; omega)⟩
  · rw [rule_now]
    split
    · rename_i zero
      refine ⟨site column (-2), _, _, _, rfl, down _ _ _, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, down, rank_site, blank_site]
      exact ⟨nine_cell few zero, .inr ⟨by simp [few], by simp⟩⟩
    · rename_i zero
      refine ⟨site column (-2), _, _, _, rfl, down _ _ _, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, down, over, rank_site, blank_site]
      exact ⟨⟨left_cell few zero, .inr ⟨by simp [few], by simp⟩⟩, lent_cell (by omega), .inr ⟨.inl ⟨rfl, by omega⟩, by simp; omega⟩⟩
  · rw [rule_answer]
    refine ⟨site column (-3), _, _, _, rfl, down _ _ _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, down, rank_site, blank_site, mem_given]
    exact ⟨⟨now_cell few, .inr ⟨by simp [few], by simp⟩⟩, bottom_cell few, .inl (by simp [few])⟩

theorem fills {all : List (Step Mark)} (rules : ∀ step ∈ all, Rule step) {problem : Problem} (enough : ∀ place ∈ blanks problem, ruleAt problem place ∈ all) :
    Completes all (page problem) (finished problem) (blanks problem) := by
  have start : (page problem).Becomes (finished problem) := by
    rintro ⟨x, y⟩ mark here
    by_cases right : 0 ≤ x
    · rwa [page_right problem x y right] at here
    · rw [site_of (by omega) y] at here ⊢
      rw [given_at] at here; rw [finished_site]; split at here <;> simp_all
  have fits : ∀ {step}, Rule step → ∀ {sees target mark}, step = see sees target mark → ∀ look ∈ sees, look.2 ≠ none := by
    rintro step rule sees target mark same
    rcases rule with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> obtain ⟨rfl, _, _⟩ := see_inj.mp same <;> simp
  refine ⟨fun step member => seeing (rules step member), fun sees target mark member now midway place seen _ => ?_, start, blanks_nodup _, ?_, ?_⟩
  · have some_ := fits (rules _ member) rfl
    refine ⟨(fit (rules _ member) (place := place) fun look there => ?_).1, fun far there => absurd rfl (some_ _ there)⟩
    obtain ⟨far, mark⟩ := look
    cases mark with
    | none => exact absurd rfl (some_ _ there)
    | some mark => exact midway.right _ _ (seen _ there)
  · rintro ⟨x, y⟩
    by_cases right : 0 ≤ x
    · rw [page_right problem x y right]
      exact ⟨fun due => by obtain ⟨_, _, _⟩ := mem_blanks.mp due; omega, fun ⟨one, two⟩ => absurd one two⟩
    · rw [site_of (by omega) y, blank_site, given_at, finished_site]
      generalize (-1 - x).toNat = column
      unfold cell; grind (splits := 20)
  · intro now midway missing
    obtain ⟨place, ⟨due, empty⟩, first⟩ : ∃ place, (place ∈ blanks problem ∧ now.at place = none) ∧ ∀ other, rank other < rank place → other ∈ blanks problem → now.at other ≠ none := by
      obtain ⟨place, due, empty⟩ := missing
      generalize bound : rank place = least
      induction least using Nat.strongRecOn generalizing place with
      | ind least ih =>
        by_cases more : ∃ other, rank other < rank place ∧ other ∈ blanks problem ∧ now.at other = none
        · obtain ⟨other, less, due, empty⟩ := more; exact ih _ (bound ▸ less) other due empty rfl
        · exact ⟨place, ⟨due, empty⟩, fun other less due empty => more ⟨other, less, due, empty⟩⟩
    obtain ⟨from_, sees, target, mark, rule, rfl, looks⟩ := cue due
    refine ⟨sees, target, mark, from_, rule ▸ enough _ due, fun look there => ?_, empty⟩
    obtain ⟨belongs, given | ⟨due, less⟩⟩ := looks look there
    · rw [← belongs]
      cases here : finished problem (shift from_ look.1) with
      | none =>
        have := fits (rules _ (rule ▸ enough _ due)) rfl look there
        rw [← belongs, here] at this; exact absurd rfl this
      | some mark => exact midway.kept _ _ (by rw [page, Page.at_built, ite_eq_left given, here])
    · cases here : now.at (shift from_ look.1) with
      | none => exact absurd here (first _ less due)
      | some mark => rw [← belongs, midway.right _ _ here]

/-! The answer is right. -/

theorem borrowed_is (problem : Problem) (count : Nat) :
    problem.first % 10 ^ count + 10 ^ count * borrowed problem count = problem.second % 10 ^ count + value ((List.range count).map fun column => taken problem column - bottom problem column) ∧
      ∀ column < count, taken problem column - bottom problem column < 10 := by
  induction count with
  | zero => simp [borrowed, value, Nat.mod_one]
  | succ count ih =>
    obtain ⟨ih, small⟩ := ih
    have here : taken problem count - bottom problem count < 10 ∧
        top problem count + 10 * borrowed problem (count + 1) = bottom problem count + borrowed problem count + (taken problem count - bottom problem count) := by
      have := borrowed_le problem count
      have := digit_lt problem.first count
      have := digit_lt problem.second count
      unfold taken; rw [borrowed]; unfold top bottom at *; split <;> omega
    refine ⟨?_, fun column few => ?_⟩
    · rw [List.range_succ, List.map_append, value_append, List.length_map, List.length_range, Nat.pow_succ, Nat.mod_mul, Nat.mod_mul]
      simp only [List.map_cons, List.map_nil, value, Nat.mul_zero, Nat.add_zero]
      change problem.first % 10 ^ count + 10 ^ count * top problem count + _ = problem.second % 10 ^ count + 10 ^ count * bottom problem count + _
      have := congrArg (10 ^ count * ·) here.2
      simp only [Nat.mul_add] at this
      grind
    · by_cases last : column = count
      · exact last ▸ here.1
      · exact small column (by omega)

theorem borrowed_last (problem : Problem) : borrowed problem (size problem) = 0 := by
  have := (borrowed_is problem (size problem)).1
  have fits := lt_size problem
  have less := problem.less
  have digits := value_lt (digits := (List.range (size problem)).map fun column => taken problem column - bottom problem column) (by
    intro digit member; obtain ⟨column, few, rfl⟩ := List.mem_map.mp member; exact (borrowed_is problem (size problem)).2 _ (List.mem_range.mp few))
  rw [List.length_map, List.length_range] at digits
  rw [Nat.mod_eq_of_lt (show problem.first < 10 ^ size problem from fits), Nat.mod_eq_of_lt (show problem.second < 10 ^ size problem from Nat.lt_of_le_of_lt less fits)] at this
  rcases borrowed_le problem (size problem) with none_ | one
  · exact none_
  · rw [one] at this; omega

/-- The digits in the answer row are those of the difference. -/
theorem answer_right (problem : Problem) {column : Nat} (few : column < size problem) :
    finished problem (site column 3) = some (digit (digitOf (problem.first - problem.second) column)) := by
  have total := (borrowed_is problem (size problem)).1
  have small := (borrowed_is problem (size problem)).2
  have fits := lt_size problem
  have less := problem.less
  rw [borrowed_last, Nat.mod_eq_of_lt (show problem.first < 10 ^ size problem from fits), Nat.mod_eq_of_lt (show problem.second < 10 ^ size problem from Nat.lt_of_le_of_lt less fits)] at total
  have := value_get (digits := (List.range (size problem)).map fun column => taken problem column - bottom problem column)
    (by intro digit member; obtain ⟨column, few, rfl⟩ := List.mem_map.mp member; exact small _ (List.mem_range.mp few)) column (by simpa using few)
  rw [show value _ = problem.first - problem.second by omega] at this
  rw [answer_cell few]
  simpa [few] using this

/-! All the rules together are enough. -/

theorem all_enough {problem : Problem} : ∀ place ∈ blanks problem, ruleAt problem place ∈ inSteps := by
  rintro ⟨x, y⟩ due
  obtain ⟨column, rfl, here⟩ := mem_blanks.mp due
  change ruleAt problem (site column y) ∈ _
  have small : top problem column < 10 := digit_lt _ _
  have small_ : bottom problem column < 10 := digit_lt _ _
  have over := borrowed_le problem column
  simp only [inSteps, differences, withoutBorrowing, borrowing, borrowingFromZero, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_range, List.not_mem_nil, or_false]
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
  · cases column with
    | zero => exact .inl (.inl (.inr (.inl (.inl (.inl rule_first)))))
    | succ column =>
      have small : top problem column < 10 := digit_lt _ _
      have small_ : bottom problem column < 10 := digit_lt _ _
      rw [rule_lent]
      split
      · simp
      · by_cases more : top problem column - borrowed problem column < bottom problem column
        · exact .inl (.inr (.inl (.inr ⟨_, small_, _, more, rfl⟩)))
        · exact .inl (.inl (.inr (.inl (.inr ⟨_, by omega, _, by omega, rfl⟩))))
  · rw [rule_left]
    split
    · exact .inl (.inl (.inr (.inl (.inl (.inr ⟨_, small, rfl⟩)))))
    · split
      · simp
      · exact .inl (.inr (.inl (.inl ⟨_, by omega, rfl⟩)))
  · rw [rule_now]
    split
    · simp
    · rename_i zero
      rcases borrowed_le problem (column + 1) with none_ | one
      · rw [none_]; exact .inl (.inl (.inr (.inr ⟨_, by omega, rfl⟩)))
      · rw [borrowed_next zero] at one
        have more : top problem column - borrowed problem column < bottom problem column := by split at one <;> first | assumption | cases one
        rw [borrowed_next zero, ite_eq_left more]
        exact .inl (.inr (.inr ⟨_, by omega, rfl⟩))
  · rw [rule_answer]
    refine .inl (.inl (.inl ⟨_, small_, taken problem column - bottom problem column, (borrowed_is problem (column + 1)).2 column (by omega), ?_⟩))
    congr 1
    have := borrowed_le problem column
    unfold taken; rw [borrowed]; split <;> omega

theorem all_fill (problem : Problem) : Completes inSteps (page problem) (finished problem) (blanks problem) := fills inSteps_rule all_enough

/-- The rules for borrowing from a 0 only come up if some column has a 0 that a ten was borrowed from. -/
theorem from_zero {problem : Problem} {place : Site} (due : place ∈ blanks problem) (rule : ruleAt problem place ∈ borrowingFromZero) :
    ∃ column < size problem, borrowed problem column = 1 ∧ top problem column = 0 := by
  obtain ⟨x, y⟩ := place
  obtain ⟨column, rfl, here⟩ := mem_blanks.mp due
  change ruleAt problem (site column y) ∈ _ at rule
  simp only [borrowingFromZero, List.mem_cons, List.not_mem_nil, or_false] at rule
  have over := borrowed_le problem column
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
  · cases column with
    | zero => rw [rule_first] at rule; simp [firstLent, fromZero, lendNine, takeNine, see_inj] at rule
    | succ column =>
      rw [rule_lent] at rule; split at rule
      · exact ⟨column, few, ‹_›⟩
      · simp [lend, fromZero, lendNine, takeNine, see_inj] at rule
  · rw [rule_left] at rule; split at rule
    · simp [keep, fromZero, lendNine, takeNine, see_inj] at rule
    · split at rule
      · exact ⟨column, few, by omega, ‹_›⟩
      · simp [oneLess, fromZero, lendNine, takeNine, see_inj] at rule
  · rw [rule_now] at rule; split at rule
    · exact ⟨column, few, ‹_›⟩
    · simp [take, fromZero, lendNine, takeNine, see_inj] at rule
  · rw [rule_answer] at rule; simp [difference, fromZero, lendNine, takeNine, see_inj] at rule

/-- A number below 100 never calls for borrowing from a 0, so the other skills are enough. When a divisor below 10 is fitted into a number, and the
quotient is a single digit, the number is below 90, and this is how to find what is left over. -/
theorem below_hundred {problem : Problem} (small : problem.first < 100) (tight : problem.places = width problem.first) :
    Completes (differences ++ withoutBorrowing ++ borrowing) (page problem) (finished problem) (blanks problem) := by
  refine fills (fun step member => inSteps_rule step (List.mem_append_left _ member)) fun place due => ?_
  refine (List.mem_append.mp (all_enough place due)).resolve_right fun rule => ?_
  obtain ⟨column, few, one, zero⟩ := from_zero due rule
  cases column with
  | zero => cases one
  | succ column =>
    rw [size, tight, width] at few
    split at few
    · omega
    · rw [width, ite_eq_left (by omega)] at few
      obtain rfl : column = 0 := by omega
      simp [top, digitOf] at zero; omega

/-! The question sheet of the task. -/


/-- The digits of the difference have to be in the answer row, with nothing on either side of them. -/
def subject : Subject Mark Problem where
  page := page
  right problem page := page.at (0, 3) = none ∧ (List.range (size problem + 1)).all fun column =>
    page.at (site column 3) = if column < size problem then some (digit (digitOf (problem.first - problem.second) column)) else none

theorem finished_right {problem : Problem} {page : Page Mark} (ends : page.at = finished problem) : subject.right problem page = true := by
  simp only [subject, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  refine ⟨rfl, fun column _ => ?_⟩
  split
  · exact answer_right problem ‹_›
  · rw [finished_site]; simp [cell, *]

/-- The task is to subtract a number of any length from one that is at least as large. -/
def subtraction (_ : Unit) : Contracts.Task Numbers Nat := ⟨⟨⟨(0, 0), by decide⟩⟩, fun numbers answer => answer = numbers.val.1 - numbers.val.2, fun _ => ⟨_, rfl⟩⟩

/-- The question gives two numbers and the answer is one. -/
def content : Content (fun _ : Unit => Numbers) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ numbers := [⟨(), numbers.val.1⟩, ⟨(), numbers.val.2⟩]
  answer _ rest := [⟨(), rest⟩]

/-- Every problem belongs to the task, whatever the number of zeros in front. -/
def tasks : Unit → Problem → Prop := fun _ _ => True

/-- The numbers go under each other, left of the minus sign, and the answer goes in row 3. -/
def sheet : Sheet Mark where
  sign := some ({ first := (0, 0) }, minus)
  value index := { first := (-1, index), step := (-1, 0) }
  answer index := { first := if index = 0 then (-1, 3) else (0, 3), step := (-1, 0) }

theorem drawn (problem : Problem) (site : Site) : (page problem).at site =
    (sheet.page problem.places [(List.range problem.places).map fun place => digit (digitOf problem.first place), (List.range problem.places).map fun place => digit (digitOf problem.second place)]).at site := by
  obtain ⟨x, y⟩ := site
  rw [at_two_rows digit rfl (fun _ => rfl) fun _ => rfl]
  by_cases left : x < 0
  · rw [site_of left y, given_at, ite_eq_right (show ¬ (x = 0 ∧ y = 0) by omega)]
    unfold cell top bottom size
    grind
  · rw [page_right problem x y (by omega)]
    unfold finished
    grind

abbrev written_ : ∀ kind : content.Kind, Notation Mark (content.Value kind) := fun _ => padded digit fun same => by injection same

theorem fits_iff {numbers : Numbers} {room : Nat} : Fits written_ room (content.question () numbers) ↔ width numbers.val.1 ≤ room ∧ width numbers.val.2 ≤ room := by
  have least : ∀ number : Nat, (written_ ()).least number = width number := padded_least digit (fun same => by injection same)
  refine ⟨fun fits => ⟨least _ ▸ fits _ (.head _), least _ ▸ fits _ (.tail _ (.head _))⟩, fun ⟨one, two⟩ value member => ?_⟩
  cases member with
  | head => exact Nat.le_trans (Nat.le_of_eq (least _)) one
  | tail _ member => cases member with
    | head => exact Nat.le_trans (Nat.le_of_eq (least _)) two
    | tail _ member => cases member

theorem shorter {one other room : Nat} (less : other ≤ one) (fits : width one ≤ room) : width other ≤ room :=
  width_le (Nat.lt_of_lt_of_le (width_pos _) fits) (Nat.lt_of_le_of_lt less (Nat.lt_of_lt_of_le (lt_width one) (Nat.pow_le_pow_right (by decide) fits)))

theorem written_two {numbers : Numbers} {room : Nat} (enough : width numbers.val.1 ≤ room ∧ width numbers.val.2 ≤ room) : write written_ room (content.question () numbers) =
    [(List.range room).map fun place => digit (digitOf numbers.val.1 place), (List.range room).map fun place => digit (digitOf numbers.val.2 place)] := by
  have each : ∀ number : Nat, width number ≤ room → (written_ ()).writes room number = (List.range room).map fun place => digit (digitOf number place) := fun _ => padded_writes digit (fun same => by injection same)
  exact congr (congrArg List.cons (each _ enough.1)) (congrArg (· :: []) (each _ enough.2))

/-- The numbers are written with as many digits as there is room for, and so is the answer. -/
def asks : Asks subtraction content subject tasks where
  style := written_
  sheet _ := sheet
  ask _ numbers room fits := ⟨numbers.val.1, numbers.val.2, numbers.property, room, (fits_iff.mp fits).1⟩
  every _ question := ⟨fun _ => ⟨⟨(question.first, question.second), question.less⟩, question.places, fits_iff.mpr ⟨question.fits, shorter question.less question.fits⟩, rfl⟩, fun _ => trivial⟩
  drawn _ numbers room fits site := by
    rw [written_two (fits_iff.mp fits)]; exact drawn ⟨numbers.val.1, numbers.val.2, numbers.property, room, (fits_iff.mp fits).1⟩ site
  apart _ _ room _ := two_rows_apart (fun _ => rfl) (fun _ => rfl) room _
  right _ numbers room fits last fine := by
    simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
    obtain ⟨after, fine⟩ := fine
    have enough := shorter (Nat.sub_le numbers.val.1 numbers.val.2) (fits_iff.mp fits).1
    have positive := width_pos (numbers.val.1 - numbers.val.2)
    refine ⟨_, rfl, Sheet.shows_one written_ (places := room) (Nat.le_trans (Nat.le_of_eq (padded_least digit (fun same => by injection same) _)) enough)
      ⟨?_, reads_padded enough (fun place => by simp only [sheet, Track.at, Place.site]; ext <;> simp; omega) fun column few => fine column (Nat.lt_succ_of_le few),
        fun place _ => ?_, by decide, fun _ mark here => ?_⟩ (by simpa [sheet, Track.at, Place.site] using after)⟩
    · intro none_
      rw [show (written_ ()).writes room (numbers.val.1 - numbers.val.2) = _ from padded_writes digit (fun same => by injection same) enough] at none_
      have := congrArg List.length none_
      simp at this; omega
    · rw [written_two (fits_iff.mp fits)]
      exact two_rows_blank digit rfl (fun _ => rfl) (fun _ => rfl) (fun index place => by simp only [sheet, Track.at, Place.site]; try split <;> simp) 0 place
    · rw [show (sheet.answer 0).front room = (0, 3) by simp [sheet, Track.front, Place.site], after] at here; cases here

end Ink.Subtracting
