import Decimal
import ColumnMarks
import Filling
import Judging
import Learner

/-! Multiplying a number of any length by one digit, from 2 to 9.

The question is written as on paper: the number, the multiplier with a cross under the units, and a line. The learner notes the
multiplier over each digit, so that every column can be done where it stands. That stands for keeping in mind what to multiply by.
Products, and sums such as 56 + 7 = 63, are written as one mark.

Multiplying by 0 or 1 needs no carrying and is left out.

Three DAGs are shown to cover this task. All of them teach the times tables first.

- `short` teaches the rest at once, and the learner never forms the sum. A product of 56 and a carry of 7 lead straight to writing 3,
  and separately to carrying 6.
- `whole` also teaches the rest at once, and the learner forms the sum 63 first.
- `gradual` has the same rules as `whole`, split into adding the carry, multiplying without carrying, and multiplying with carrying.

That says nothing about which of them is better. A comparison of `short` with
`gradual` mixes two changes, and one of `whole` with `gradual` shows what the split does. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ink.Multiplying

open Decimal Columns Columns.Mark

def multipliers : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

/-! The rules. Places are counted from the digit of the column: its carry is above it, and the line, the product, the sum and the answer
are below. -/

def fact (value multiplier : Nat) : Step Mark :=
  see [((0, 0), digit value), ((0, -2), times multiplier)] (0, 3) (product (value * multiplier))

/-- Recall the product of a digit and the multiplier. -/
def timesTables : List (Step Mark) := multipliers.flatMap fun multiplier => (List.range 10).map (fact · multiplier)

def firstCarry : Step Mark := see [((0, 0), cross)] (-1, -2) (carry 0)
def note (multiplier : Nat) : Step Mark := see [((0, 0), cross), ((-1, 0), digit multiplier)] (-1, -3) (times multiplier)
def noteNext (multiplier : Nat) : Step Mark := see [((0, 0), times multiplier), ((-1, 4), line)] (-1, 0) (times multiplier)

/-- Start with nothing to carry, and multiply every digit by the same number. -/
def everyDigit : List (Step Mark) := firstCarry :: multipliers.flatMap fun multiplier => [note multiplier, noteNext multiplier]

/-- After the leftmost digit, write the carry in front. The line under that digit tells the learner that this is a multiplication, because additions
are written without a line here. They can end with a carried 1 too. -/
def lastCarry (value : Nat) : Step Mark := see [((0, 0), carry value), ((0, 3), none), ((1, 3), line)] (0, 6) (digit value)
def lastCarries : List (Step Mark) := (List.range 8).map fun value => lastCarry (value + 1)

/-- Every product with a carry that can be added to it. A carry is always smaller than the multiplier. -/
def carried : List (Nat × Nat) := (List.range 82).flatMap fun value => (List.range 9).filterMap fun over =>
  if multipliers.any fun multiplier => value % multiplier = 0 ∧ value / multiplier < 10 ∧ over < multiplier then some (value, over) else none

def add (value over : Nat) : Step Mark := see [((0, 0), product value), ((0, -4), carry over)] (0, 1) (sum (value + over))

/-- See 63, write 3 below and carry 6. -/
def split (value : Nat) : List (Step Mark) :=
  [see [((0, 0), sum value)] (0, 1) (digit (value % 10)), see [((0, 0), sum value)] (-1, -5) (carry (value / 10))]

/-- See 56 and a carry of 7, write 3 below and carry 6. -/
def splitAtOnce (value over : Nat) : List (Step Mark) :=
  let seen := [((0, 0), some (product value)), ((0, -4), some (carry over))]
  [see seen (0, 2) (digit ((value + over) % 10)), see seen (-1, -4) (carry ((value + over) / 10))]

/-! The skills. -/

/-- Multiplying by one digit, without forming the sum of a product and its carry. -/
def allAtOnce : List (Step Mark) := everyDigit ++ lastCarries ++ carried.flatMap fun (value, over) => splitAtOnce value over

/-- The products below 10. There is no 1, because the multiplier is at least 2. -/
def small : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Multiplying when every product is below 10, as in 32 × 3. The learner still writes a carry of 0 over each column and adds it. It is not
proved here that these rules and the times tables solve such questions by themselves. -/
def withoutCarrying : List (Step Mark) := everyDigit ++ small.map (add · 0) ++ small.flatMap split

/-- Adding the carry to a product in its column, as in 56 + 7 = 63. -/
def addingTheCarry : List (Step Mark) := (carried.filter fun (value, over) => !(over = 0 && value ∈ small)).map fun (value, over) => add value over

/-- The other sums: 10 and more, and 1, which only comes from a carry. -/
def otherSums : List Nat := ((carried.map fun (value, over) => value + over).eraseDups).filter (· ∉ small)

/-- Multiplying with carrying, when the carry can already be added. -/
def withCarrying : List (Step Mark) := lastCarries ++ otherSums.flatMap split

/-- All the rules of the DAGs that form the sums. -/
def inSteps : List (Step Mark) := timesTables ++ addingTheCarry ++ withoutCarrying ++ withCarrying

/-- All the rules of the DAG that doesn't. -/
def atOnce : List (Step Mark) := timesTables ++ allAtOnce

/-! The question, and the finished page. -/

abbrev Problem := Nat × {multiplier : Nat // multiplier ∈ multipliers}

def size (problem : Problem) : Nat := width problem.1
theorem size_pos (problem : Problem) : 0 < size problem := width_pos problem.1

def carryInto (problem : Problem) : Nat → Nat
  | 0 => 0
  | place + 1 => (digitOf problem.1 place * problem.2.val + carryInto problem place) / 10

/-- The product of this column, with the carry. -/
def columnSum (problem : Problem) (column : Nat) : Nat := digitOf problem.1 column * problem.2.val + carryInto problem column

/-- Column 0 is the units column. -/
def site (column : Nat) (row : Int) : Site := (-1 - column, row)

/-- With `sums`, the page for the DAG that writes them. -/
def finished (sums : Bool) (problem : Problem) (place : Site) : Option Mark :=
  let column := (-1 - place.1).toNat
  if place = (0, 1) then some cross
  else if 0 ≤ place.1 then none
  else if place = (-1, 1) then some (digit problem.2.val)
  else if place.2 = -1 then if column ≤ size problem then some (carry (carryInto problem column)) else none
  else if column < size problem then
    if place.2 = -2 then some (times problem.2.val)
    else if place.2 = 0 then some (digit (digitOf problem.1 column))
    else if place.2 = 2 then some line
    else if place.2 = 3 then some (product (digitOf problem.1 column * problem.2.val))
    else if place.2 = 4 ∧ sums = true then some (sum (columnSum problem column))
    else if place.2 = 5 then some (digit (columnSum problem column % 10))
    else none
  else if column = size problem ∧ place.2 = 5 ∧ carryInto problem column ≠ 0 then some (digit (carryInto problem column))
  else none

def givenSites (problem : Problem) : List Site :=
  (0, 1) :: (-1, 1) :: (List.range (size problem)).flatMap fun column => [site column 0, site column 2]

/-- The question as shown. -/
def page (problem : Problem) : Page Mark :=
  (givenSites problem).filterMap fun place => (finished true problem place).map fun mark => (place, mark)

/-- The places that are left to fill. -/
def blanks (sums : Bool) (problem : Problem) : List Site :=
  (List.range (size problem + 1)).map (site · (-1)) ++
    (([-2, 3, 5] ++ if sums then [4] else []) : List Int).flatMap (fun row => (List.range (size problem)).map (site · row)) ++
    if carryInto problem (size problem) ≠ 0 then [site (size problem) 5] else []

theorem multiplier_bounds (problem : Problem) : 2 ≤ problem.2.val ∧ problem.2.val ≤ 9 := by
  have : ∀ multiplier ∈ multipliers, 2 ≤ multiplier ∧ multiplier ≤ 9 := by decide
  exact this _ problem.2.property

theorem carry_lt (problem : Problem) (place : Nat) : carryInto problem place < problem.2.val := by
  obtain ⟨low, high⟩ := multiplier_bounds problem
  induction place with
  | zero => simp only [carryInto]; omega
  | succ place ih =>
    have := Nat.mul_le_mul_right problem.2.val (Nat.le_of_lt_succ (digit_lt problem.1 place))
    simp only [carryInto]; omega

theorem mem_given {problem : Problem} {x y : Int} : (x, y) ∈ givenSites problem ↔
    (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = 1) ∨ (x < 0 ∧ (-1 - x).toNat < size problem ∧ (y = 0 ∨ y = 2)) := by
  simp only [givenSites, List.mem_cons, List.mem_flatMap, List.mem_range, site, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (first | first | ⟨column, few, first | first⟩)
    · exact .inl first
    · exact .inr (.inl first)
    all_goals exact .inr (.inr ⟨by omega, by omega, by omega⟩)
  · rintro (first | first | ⟨left, few, row⟩)
    · exact .inl first
    · exact .inr (.inl first)
    · exact .inr (.inr ⟨(-1 - x).toNat, few, by omega⟩)

theorem given_at {problem : Problem} (sums : Bool) (x y : Int) : (page problem).at (x, y) =
    if (x = 0 ∧ y = 1) ∨ (x = -1 ∧ y = 1) ∨ (x < 0 ∧ (-1 - x).toNat < size problem ∧ (y = 0 ∨ y = 2)) then finished sums problem (x, y) else none := by
  rw [page, Page.at_built]; simp only [mem_given]
  split
  · rename_i here
    have : (y = 4 ∧ sums = true) ↔ (y = 4 ∧ true = true) := by omega
    simp only [finished, this]
  · rfl

theorem mem_blanks {sums : Bool} {problem : Problem} {x y : Int} : (x, y) ∈ blanks sums problem ↔
    x < 0 ∧ ((y = -1 ∧ (-1 - x).toNat ≤ size problem) ∨ ((y = -2 ∨ y = 3 ∨ y = 5 ∨ (y = 4 ∧ sums = true)) ∧ (-1 - x).toNat < size problem) ∨
      (y = 5 ∧ (-1 - x).toNat = size problem ∧ carryInto problem (size problem) ≠ 0)) := by
  have each : ∀ (count : Nat) (row : Int), (x, y) ∈ (List.range count).map (site · row) ↔ x < 0 ∧ (-1 - x).toNat < count ∧ y = row := by
    intro count row
    simp only [List.mem_map, List.mem_range, site, Prod.mk.injEq]
    exact ⟨fun ⟨column, few, side, row⟩ => ⟨by omega, by omega, row.symm⟩, fun ⟨side, few, row⟩ => ⟨(-1 - x).toNat, few, by omega, row.symm⟩⟩
  have last : (x, y) ∈ (if carryInto problem (size problem) ≠ 0 then [site (size problem) 5] else []) ↔
      x < 0 ∧ y = 5 ∧ (-1 - x).toNat = size problem ∧ carryInto problem (size problem) ≠ 0 := by
    split <;> simp [site, *]; omega
  simp only [blanks, List.mem_append, List.mem_flatMap, each, last]
  cases sums <;> simp <;> omega

theorem blanks_nodup (sums : Bool) (problem : Problem) : (blanks sums problem).Nodup := by
  have row : ∀ count y, ((List.range count).map (site · y)).Nodup := fun count y =>
    List.Pairwise.map _ (fun _ _ different same => different (by simp [site] at same; omega)) List.nodup_range
  have rows : ∀ list : List Int, list.Nodup → (list.flatMap fun row => (List.range (size problem)).map (site · row)).Nodup := by
    intro list distinct
    refine List.pairwise_flatMap.mpr ⟨fun _ _ => row _ _, distinct.imp fun different => ?_⟩
    intro one first other second
    simp only [List.mem_map, site] at first second
    obtain ⟨_, _, rfl⟩ := first; obtain ⟨_, _, rfl⟩ := second
    intro same; simp at same; exact different same.2
  simp only [blanks, List.nodup_append]
  refine ⟨⟨row _ _, rows _ (by cases sums <;> decide), ?_⟩, by split <;> simp, ?_⟩
  · intro one first other second
    simp only [List.mem_flatMap, List.mem_map, site] at first second
    obtain ⟨_, _, rfl⟩ := first; obtain ⟨row, member, _, _, rfl⟩ := second
    intro same; simp at same
    cases sums <;> simp at member <;> omega
  · intro one first other second
    split at second <;> simp at second
    subst second
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, site] at first
    rintro rfl
    simp only [site, Prod.mk.injEq] at first
    rcases first with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega

/-! What is where on the finished page. -/

section Finished

variable {sums : Bool} {problem : Problem} {x y : Int}

theorem of_cross (here : finished sums problem (x, y) = some cross) : x = 0 ∧ y = 1 := by
  unfold finished at here; grind (splits := 20)

theorem of_line (here : finished sums problem (x, y) = some line) : x < 0 ∧ y = 2 ∧ (-1 - x).toNat < size problem := by
  unfold finished at here; grind (splits := 20)

theorem of_times {value : Nat} (here : finished sums problem (x, y) = some (times value)) :
    x < 0 ∧ y = -2 ∧ (-1 - x).toNat < size problem ∧ value = problem.2.val := by
  unfold finished at here; grind (splits := 20)

theorem of_carry {value : Nat} (here : finished sums problem (x, y) = some (carry value)) :
    x < 0 ∧ y = -1 ∧ (-1 - x).toNat ≤ size problem ∧ value = carryInto problem (-1 - x).toNat := by
  unfold finished at here; grind (splits := 20)

theorem of_product {value : Nat} (here : finished sums problem (x, y) = some (product value)) :
    x < 0 ∧ y = 3 ∧ (-1 - x).toNat < size problem ∧ value = digitOf problem.1 (-1 - x).toNat * problem.2.val := by
  unfold finished at here; grind (splits := 20)

theorem of_sum {value : Nat} (here : finished sums problem (x, y) = some (sum value)) :
    sums = true ∧ x < 0 ∧ y = 4 ∧ (-1 - x).toNat < size problem ∧ value = columnSum problem (-1 - x).toNat := by
  unfold finished at here; grind (splits := 20)

theorem of_digit {value : Nat} (here : finished sums problem (x, y) = some (digit value)) :
    x < 0 ∧ ((x = -1 ∧ y = 1 ∧ value = problem.2.val) ∨ (y = 0 ∧ (-1 - x).toNat < size problem ∧ value = digitOf problem.1 (-1 - x).toNat) ∨ y = 5) := by
  unfold finished at here; grind (splits := 20)

theorem at_cross : finished sums problem (0, 1) = some cross := rfl

theorem at_multiplier : finished sums problem (-1, 1) = some (digit problem.2.val) := by simp [finished]

theorem at_times (left : x < 0) (few : (-1 - x).toNat < size problem) : finished sums problem (x, -2) = some (times problem.2.val) := by
  unfold finished; grind

theorem at_carry (left : x < 0) (few : (-1 - x).toNat ≤ size problem) :
    finished sums problem (x, -1) = some (carry (carryInto problem (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_digit (left : x < 0) (few : (-1 - x).toNat < size problem) :
    finished sums problem (x, 0) = some (digit (digitOf problem.1 (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_line (left : x < 0) (few : (-1 - x).toNat < size problem) : finished sums problem (x, 2) = some line := by
  unfold finished; grind

theorem no_line (past : size problem ≤ (-1 - x).toNat) : finished sums problem (x, 2) = none := by
  unfold finished; grind

theorem at_product (left : x < 0) (few : (-1 - x).toNat < size problem) :
    finished sums problem (x, 3) = some (product (digitOf problem.1 (-1 - x).toNat * problem.2.val)) := by
  unfold finished; grind

theorem at_sum (left : x < 0) (few : (-1 - x).toNat < size problem) :
    finished true problem (x, 4) = some (sum (columnSum problem (-1 - x).toNat)) := by
  unfold finished; grind

theorem at_answer (left : x < 0) (few : (-1 - x).toNat < size problem) :
    finished sums problem (x, 5) = some (digit (columnSum problem (-1 - x).toNat % 10)) := by
  unfold finished; grind

theorem at_last (left : x < 0) (last : (-1 - x).toNat = size problem) : finished sums problem (x, 5) =
    if carryInto problem (size problem) ≠ 0 then some (digit (carryInto problem (size problem))) else none := by
  unfold finished; grind

end Finished

/-! Which rules there are. -/

/-- The rules of either DAG. -/
def Rule (sums : Bool) (step : Step Mark) : Prop :=
  (∃ value multiplier, step = fact value multiplier) ∨ step = firstCarry ∨ (∃ multiplier, step = note multiplier) ∨
  (∃ multiplier, step = noteNext multiplier) ∨ (∃ value, step = lastCarry (value + 1)) ∨
  if sums then (∃ value over, step = add value over) ∨ ∃ value, step ∈ split value else ∃ value over, step ∈ splitAtOnce value over

/-- The rules that the finished page of some question calls for. -/
structure Enough (sums : Bool) (all : List (Step Mark)) : Prop where
  rule : ∀ step ∈ all, Rule sums step
  facts : ∀ value < 10, ∀ multiplier ∈ multipliers, fact value multiplier ∈ all
  first : firstCarry ∈ all
  note : ∀ multiplier ∈ multipliers, note multiplier ∈ all
  next : ∀ multiplier ∈ multipliers, noteNext multiplier ∈ all
  last : ∀ value < 8, lastCarry (value + 1) ∈ all
  column : ∀ multiplier ∈ multipliers, ∀ value < 10, ∀ over < multiplier, if sums
    then add (value * multiplier) over ∈ all ∧ ∀ step ∈ split (value * multiplier + over), step ∈ all
    else ∀ step ∈ splitAtOnce (value * multiplier) over, step ∈ all

theorem everyDigit_rule {step : Step Mark} (member : step ∈ everyDigit) (sums : Bool) : Rule sums step := by
  simp only [everyDigit, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at member
  rcases member with rfl | ⟨multiplier, _, rfl | rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨_, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))

theorem lastCarries_rule {step : Step Mark} (member : step ∈ lastCarries) (sums : Bool) : Rule sums step := by
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
  exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))

theorem timesTables_rule {step : Step Mark} (member : step ∈ timesTables) (sums : Bool) : Rule sums step := by
  simp only [timesTables, List.mem_flatMap, List.mem_map] at member
  obtain ⟨multiplier, _, value, _, rfl⟩ := member
  exact .inl ⟨_, _, rfl⟩

theorem split_rule {step : Step Mark} {values : List Nat} (member : step ∈ values.flatMap split) : Rule true step := by
  obtain ⟨value, _, member⟩ := List.mem_flatMap.mp member
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, member⟩)))))

theorem add_rule (value over : Nat) : Rule true (add value over) := .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))

theorem inSteps_rule {step : Step Mark} (member : step ∈ inSteps) : Rule true step := by
  simp only [inSteps, withoutCarrying, withCarrying, addingTheCarry, List.mem_append] at member
  rcases member with ((member | member) | (member | member) | member) | member | member
  · exact timesTables_rule member _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact add_rule _ _
  · exact everyDigit_rule member _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; exact add_rule _ _
  · exact split_rule member
  · exact lastCarries_rule member _
  · exact split_rule member

theorem atOnce_rule {step : Step Mark} (member : step ∈ atOnce) : Rule false step := by
  simp only [atOnce, allAtOnce, List.mem_append] at member
  rcases member with member | (member | member) | member
  · exact timesTables_rule member _
  · exact everyDigit_rule member _
  · exact lastCarries_rule member _
  · obtain ⟨⟨value, over⟩, _, member⟩ := List.mem_flatMap.mp member
    exact .inr (.inr (.inr (.inr (.inr ⟨_, _, member⟩))))

theorem fact_mem {value multiplier : Nat} (digit : value < 10) (known : multiplier ∈ multipliers) : fact value multiplier ∈ timesTables :=
  List.mem_flatMap.mpr ⟨_, known, List.mem_map.mpr ⟨_, List.mem_range.mpr digit, rfl⟩⟩

theorem note_mem {multiplier : Nat} (known : multiplier ∈ multipliers) : note multiplier ∈ everyDigit ∧ noteNext multiplier ∈ everyDigit :=
  ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, known, by simp⟩), List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, known, by simp⟩)⟩

theorem last_mem {value : Nat} (few : value < 8) : lastCarry (value + 1) ∈ lastCarries := List.mem_map.mpr ⟨_, List.mem_range.mpr few, rfl⟩

theorem carried_mem : ∀ multiplier ∈ multipliers, ∀ value < 10, ∀ over < multiplier, (value * multiplier, over) ∈ carried := by decide +kernel

theorem add_mem {value over : Nat} (there : (value, over) ∈ carried) : add value over ∈ addingTheCarry ∨ add value over ∈ withoutCarrying := by
  by_cases easy : over = 0 ∧ value ∈ small
  · obtain ⟨rfl, easy⟩ := easy
    exact .inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, easy, rfl⟩)))
  · exact .inl (List.mem_map.mpr ⟨(value, over), List.mem_filter.mpr ⟨there, by simpa [Decidable.imp_iff_not_or] using easy⟩, rfl⟩)

theorem split_mem {value over : Nat} (there : (value, over) ∈ carried) {step : Step Mark} (member : step ∈ split (value + over)) :
    step ∈ withoutCarrying ∨ step ∈ withCarrying := by
  by_cases easy : value + over ∈ small
  · exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, easy, member⟩))
  · refine .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨?_, by simpa using easy⟩, member⟩))
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, there, rfl⟩)

theorem inSteps_enough : Enough true inSteps := by
  have plain : ∀ {step}, step ∈ everyDigit → step ∈ inSteps := fun member => by simp [inSteps, withoutCarrying, member]
  refine ⟨fun _ => inSteps_rule, fun _ digit _ known => ?_, plain (List.mem_cons_self ..), fun _ known => plain (note_mem known).1,
    fun _ known => plain (note_mem known).2, fun _ few => ?_, fun _ known _ digit _ less => ?_⟩
  · simp [inSteps, fact_mem digit known]
  · simp [inSteps, withCarrying, last_mem few]
  · have there := carried_mem _ known _ digit _ less
    refine ⟨?_, fun _ member => ?_⟩
    · rcases add_mem there with member | member <;> simp [inSteps, member]
    · rcases split_mem there member with member | member <;> simp [inSteps, member]

theorem atOnce_enough : Enough false atOnce := by
  have plain : ∀ {step}, step ∈ everyDigit → step ∈ atOnce := fun member => by simp [atOnce, allAtOnce, member]
  refine ⟨fun _ => atOnce_rule, fun _ digit _ known => ?_, plain (List.mem_cons_self ..), fun _ known => plain (note_mem known).1,
    fun _ known => plain (note_mem known).2, fun _ few => ?_, fun _ known _ digit _ less _ member => ?_⟩
  · simp [atOnce, fact_mem digit known]
  · simp [atOnce, allAtOnce, last_mem few]
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, carried_mem _ known _ digit _ less, member⟩))

/-! Every way of working fills in the page. -/

theorem right {sums : Bool} (problem : Problem) {sees : List (Site × Option Mark)} {target : Site} {mark : Mark}
    (rule : Rule sums (see sees target mark)) : Right (page problem) (finished sums problem) sees target mark := by
  rintro now ⟨becomes, kept⟩ ⟨x, y⟩ seen blank
  have known : ∀ {look : Site × Mark}, (look.1, some look.2) ∈ sees → finished sums problem (shift (x, y) look.1) = some look.2 :=
    fun member => becomes _ _ (seen _ member)
  have none_ : ∀ {far : Site}, (far, none) ∈ sees → x + far.1 < 0 → y + far.2 = 2 → size problem ≤ (-1 - (x + far.1)).toNat := by
    intro far member left row
    refine Nat.le_of_not_lt fun few => ?_
    have shown : (page problem).at (x + far.1, 2) = some line :=
      (given_at sums _ _).trans ((ite_eq_left (.inr (.inr ⟨left, few, .inr rfl⟩))).trans (at_line left few))
    have empty := seen _ member
    simp only [shift, row, kept _ _ shown] at empty
    cases empty
  unfold Rule at rule
  rcases rule with ⟨value, multiplier, same⟩ | same | ⟨multiplier, same⟩ | ⟨multiplier, same⟩ | ⟨value, same⟩ | rule
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    have one := of_digit (known (look := ((0, 0), digit value)) (by simp))
    obtain ⟨left, row, few, rfl⟩ := of_times (known (look := ((0, -2), times multiplier)) (by simp))
    simp only [Int.add_zero] at left few one row ⊢
    obtain rfl : y = 0 := by omega
    refine ⟨?_, by simp⟩
    simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
    obtain rfl : value = digitOf problem.1 (-1 - x).toNat := by omega
    exact at_product left few
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 0), cross)) (by simp))
    simp only [Int.add_zero] at one two
    obtain rfl : y = 1 := by omega
    subst one
    exact ⟨at_carry (x := -1) (by omega) (by simp), by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    obtain ⟨one, two⟩ := of_cross (known (look := ((0, 0), cross)) (by simp))
    have three := of_digit (known (look := ((-1, 0), digit multiplier)) (by simp))
    simp only [Int.add_zero] at one two three
    obtain rfl : y = 1 := by omega
    subst one
    obtain rfl : multiplier = problem.2.val := by omega
    exact ⟨at_times (x := -1) (by omega) (by have := width_pos problem.1; simpa [size] using this), by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    obtain ⟨_, row, _, rfl⟩ := of_times (known (look := ((0, 0), times multiplier)) (by simp))
    obtain ⟨left, _, few⟩ := of_line (known (look := ((-1, 4), line)) (by simp))
    simp only [Int.add_zero] at row
    obtain rfl : y = -2 := by omega
    exact ⟨at_times left few, by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
    obtain ⟨left, row, few, over⟩ := of_carry (known (look := ((0, 0), carry (value + 1))) (by simp))
    simp only [Int.add_zero] at left row few over
    obtain rfl : y = -1 := by omega
    have past := none_ (far := (0, 3)) (by simp) (by simpa using left) (by simp)
    simp only [Int.add_zero] at past
    have last : (-1 - x).toNat = size problem := by omega
    rw [last] at over
    refine ⟨?_, fun far member => ?_⟩
    · simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
      rw [at_last left last, ite_eq_left (by omega), over]
    · simp at member; subst member
      simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
      exact no_line past
  · cases sums with
    | true =>
      rcases rule with ⟨value, over, same⟩ | ⟨value, member⟩
      · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 0), product value)) (by simp))
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -4), carry over)) (by simp))
        simp only [Int.add_zero] at left row few one two
        obtain rfl : y = 3 := by omega
        subst one two
        refine ⟨?_, by simp⟩
        simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
        exact at_sum left few
      · simp only [split, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same <;>
          obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;>
          obtain ⟨_, left, row, few, one⟩ := of_sum (known (look := ((0, 0), sum value)) (by simp)) <;>
          simp only [Int.add_zero] at left row few one <;>
          obtain rfl : y = 4 := by omega
        all_goals subst one
        · refine ⟨?_, by simp⟩
          simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
          exact at_answer left few
        · refine ⟨?_, by simp⟩
          have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
          simp only [shift, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
          rw [at_carry (by omega) (by omega), next]; rfl
    | false =>
      obtain ⟨value, over, member⟩ := rule
      simp only [splitAtOnce, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with same | same <;>
        obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same <;>
        obtain ⟨left, row, few, one⟩ := of_product (known (look := ((0, 0), product value)) (by simp)) <;>
        obtain ⟨_, _, _, two⟩ := of_carry (known (look := ((0, -4), carry over)) (by simp)) <;>
        simp only [Int.add_zero] at left row few one two <;>
        obtain rfl : y = 3 := by omega
      all_goals subst one two
      · refine ⟨?_, by simp⟩
        simp only [shift, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
        exact at_answer left few
      · refine ⟨?_, by simp⟩
        have next : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
        simp only [shift, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
        rw [at_carry (by omega) (by omega), next]; rfl

theorem seeing {sums : Bool} {step : Step Mark} (rule : Rule sums step) : Seeing step := by
  unfold Rule at rule
  rcases rule with ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rule
  any_goals first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
  cases sums with
  | true =>
    rcases rule with ⟨_, _, rfl⟩ | ⟨_, member⟩
    · first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
    · simp only [split, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩
  | false =>
    obtain ⟨_, _, member⟩ := rule
    simp only [splitAtOnce, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> first | exact ⟨_, _, _, rfl, _, .head _⟩ | exact ⟨_, _, _, rfl, _, .tail _ (.head _)⟩

theorem first_missing {here : Nat → Prop} {count : Nat} (missing : ¬ ∀ place < count, here place) :
    ∃ place < count, ¬ here place ∧ ∀ other < place, here other := by
  obtain ⟨place, few, gone⟩ : ∃ place < count, ¬ here place := by simpa using missing
  induction place using Nat.strongRecOn with
  | ind place ih =>
    by_cases earlier : ∃ other < place, ¬ here other
    · obtain ⟨other, less, gone⟩ := earlier
      exact ih other less (by omega) gone
    · exact ⟨place, few, gone, fun other less => Classical.not_not.mp fun gone => earlier ⟨other, less, gone⟩⟩

theorem fills {sums : Bool} {all : List (Step Mark)} (enough : Enough sums all) (problem : Problem) :
    Completes all (page problem) (finished sums problem) (blanks sums problem) := by
  refine ⟨fun step member => seeing (enough.rule step member), fun sees target mark member => right problem (enough.rule _ member), ?_,
    blanks_nodup _ _, ?_, ?_⟩
  · rintro ⟨x, y⟩ mark here
    rw [given_at sums] at here
    split at here <;> simp_all
  · rintro ⟨x, y⟩
    rw [mem_blanks, given_at sums]
    have := width_pos problem.1
    change 0 < size problem at this
    unfold finished
    grind (splits := 20)
  · intro now ⟨becomes, kept⟩ ⟨⟨x, y⟩, member, empty⟩
    have back : ∀ column : Nat, (-1 - (-1 - (column : Int))).toNat = column := by omega
    have given : ∀ {x y : Int} {mark}, (x, y) ∈ givenSites problem → finished sums problem (x, y) = some mark → now.at (x, y) = some mark :=
      fun member here => kept _ _ (((given_at sums _ _).trans (ite_eq_left (mem_given.mp member))).trans here)
    have full : ∀ {place mark}, now.at place ≠ none → finished sums problem place = some mark → now.at place = some mark := by
      intro place mark there here
      cases seen : now.at place with
      | none => exact absurd seen there
      | some other => rw [← becomes _ _ seen, here]
    have fits : ∀ {sees target mark}, see sees target mark ∈ all → ∀ (column : Nat) (row : Int),
        (∀ look ∈ sees, now.at (shift (-1 - column, row) look.1) = look.2) → now.at (shift (-1 - column, row) target) = none →
        ∃ sees target mark place, see sees target mark ∈ all ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
          now.at (shift place target) = none := fun member _ _ seen blank => ⟨_, _, _, _, member, seen, blank⟩
    have cross_ : now.at (0, 1) = some cross := given (mem_given.mpr (.inl ⟨rfl, rfl⟩)) at_cross
    have positive : 0 < size problem := width_pos _
    have next : ∀ (column : Nat) (row : Int), (-1 - (column : Int) + -1, row) = (-1 - ((column + 1 : Nat) : Int), row) := by
      intro column row; ext <;> simp; omega
    have small_ := digit_lt problem.1
    have over := carry_lt problem
    /- The multiplier can be noted over the first digit that doesn't have it. -/
    by_cases noted : ∀ column < size problem, now.at (-1 - (column : Int), -2) ≠ none
    case neg =>
      obtain ⟨column, few, empty, before⟩ := first_missing noted
      have empty : now.at (-1 - (column : Int), -2) = none := by simpa using empty
      cases column with
      | zero =>
        refine ⟨_, _, _, (0, 1), enough.note _ problem.2.property, ?_, by simpa [shift] using empty⟩
        simpa [shift] using ⟨cross_, given (mem_given.mpr (.inr (.inl ⟨rfl, rfl⟩))) at_multiplier⟩
      | succ column =>
        refine fits (enough.next _ problem.2.property) column (-2) ?_ (by simp only [shift, Int.reduceAdd, Int.reduceNeg, next]; exact empty)
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, next, Int.add_zero, Int.zero_add, Int.reduceAdd, Int.reduceNeg]
        exact ⟨full (before column (by omega)) (at_times (by omega) (by omega)),
          given (mem_given.mpr (.inr (.inr ⟨by omega, by omega, .inr rfl⟩))) (at_line (by omega) (by omega))⟩
    /- Then every product can be written. -/
    by_cases products : ∀ column < size problem, now.at (-1 - (column : Int), 3) ≠ none
    case neg =>
      simp only [Classical.not_forall, Decidable.not_not] at products
      obtain ⟨column, few, empty⟩ := products
      refine fits (enough.facts _ (small_ column) _ problem.2.property) column 0 ?_ (by simpa [shift] using empty)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero, Int.zero_add]
      exact ⟨given (mem_given.mpr (.inr (.inr ⟨by omega, by omega, .inl rfl⟩))) (by rw [at_digit (by omega) (by omega), back]),
        full (noted column few) (at_times (by omega) (by omega))⟩
    have product_ : ∀ column < size problem, now.at (-1 - (column : Int), 3) = some (product (digitOf problem.1 column * problem.2.val)) :=
      fun column few => full (products column few) (by rw [at_product (by omega) (by omega), back])
    have carry_ : ∀ column ≤ size problem, now.at (-1 - (column : Int), -1) ≠ none → now.at (-1 - (column : Int), -1) = some (carry (carryInto problem column)) :=
      fun column few there => full there (by rw [at_carry (by omega) (by omega), back])
    /- In a column that has its carry, everything else can be written. -/
    have column_ : ∀ column < size problem, now.at (-1 - (column : Int), -1) ≠ none →
        ((sums = true ∧ now.at (-1 - (column : Int), 4) = none) ∨ now.at (-1 - (column : Int), 5) = none ∨
          now.at (-1 - ((column + 1 : Nat) : Int), -1) = none) →
        ∃ sees target mark place, see sees target mark ∈ all ∧ (∀ look ∈ sees, now.at (shift place look.1) = look.2) ∧
          now.at (shift place target) = none := by
      intro column few there missing
      have can := enough.column _ problem.2.property _ (small_ column) _ (over column)
      have one := product_ column few
      have two := carry_ column (by omega) there
      cases sums with
      | false =>
        rcases missing with ⟨no, _⟩ | empty | empty
        · cases no
        · exact fits (can _ (List.mem_cons_self ..)) column 3 (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using empty)
        · exact fits (can _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) column 3 (by simpa [shift] using ⟨one, two⟩) (by simp only [shift, Int.reduceAdd, Int.reduceNeg, next]; exact empty)
      | true =>
        by_cases blank : now.at (-1 - (column : Int), 4) = none
        · exact fits can.1 column 3 (by simpa [shift] using ⟨one, two⟩) (by simpa [shift] using blank)
        have three : now.at (-1 - (column : Int), 4) = some (sum (columnSum problem column)) :=
          full blank (by rw [at_sum (by omega) (by omega), back])
        rcases missing with ⟨_, empty⟩ | empty | empty
        · exact absurd empty blank
        · exact fits (can.2 _ (List.mem_cons_self ..)) column 4 (by simpa [shift, columnSum] using three) (by simpa [shift] using empty)
        · exact fits (can.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) column 4 (by simpa [shift, columnSum] using three) (by simp only [shift, Int.reduceAdd, Int.reduceNeg, next]; exact empty)
    by_cases carries : ∀ column < size problem + 1, now.at (-1 - (column : Int), -1) ≠ none
    case neg =>
      obtain ⟨column, few, empty, before⟩ := first_missing carries
      have empty : now.at (-1 - (column : Int), -1) = none := by simpa using empty
      cases column with
      | zero => exact ⟨_, _, _, (0, 1), enough.first, by simpa [shift] using cross_, by simpa [shift] using empty⟩
      | succ column => exact column_ column (by omega) (before column (by omega)) (.inr (.inr empty))
    obtain ⟨left, member⟩ := mem_blanks.mp member
    have same : -1 - (((-1 - x).toNat : Nat) : Int) = x := by omega
    rcases member with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, yes⟩, few⟩ | ⟨rfl, last, some_⟩
    · exact absurd empty (same ▸ carries _ (by omega))
    · exact absurd empty (same ▸ noted _ few)
    · exact absurd empty (same ▸ products _ few)
    · exact column_ _ few (carries _ (by omega)) (.inr (.inl (by rw [same]; exact empty)))
    · exact column_ _ few (carries _ (by omega)) (.inl ⟨yes, by rw [same]; exact empty⟩)
    · have there := carry_ (size problem) (Nat.le_refl _) (carries _ (by omega))
      have bounds := multiplier_bounds problem
      have less := over (size problem)
      have pred : carryInto problem (size problem) = (carryInto problem (size problem) - 1) + 1 := by omega
      rw [pred] at there
      refine fits (enough.last (carryInto problem (size problem) - 1) (by omega)) (size problem) (-1) ?_ (by rw [← last, same]; simpa [shift] using empty)
      have blank : now.at (-1 - (size problem : Int), 2) = none := by
        cases here : now.at (-1 - (size problem : Int), 2) with
        | none => rfl
        | some mark => have := becomes _ _ here; rw [no_line (by omega)] at this; cases this
      have under : now.at (-1 - (size problem : Int) + 1, 2) = some line :=
        kept _ _ ((given_at sums _ _).trans ((ite_eq_left (.inr (.inr ⟨by have := size_pos problem; omega, by have := size_pos problem; omega, .inr rfl⟩))).trans
          (at_line (by have := size_pos problem; omega) (by have := size_pos problem; omega))))
      simpa [shift] using ⟨there, blank, under⟩

/-! Reading the answer. -/

def answerDigits (problem : Problem) (count : Nat) : List Nat := (List.range count).map fun column => columnSum problem column % 10

theorem value_answer (problem : Problem) (count : Nat) :
    value (answerDigits problem count) + 10 ^ count * carryInto problem count = problem.1 % 10 ^ count * problem.2.val := by
  induction count with
  | zero => simp [answerDigits, value, carryInto, Nat.mod_one]
  | succ count ih =>
    have length : (answerDigits problem count).length = count := by simp [answerDigits]
    have split : answerDigits problem (count + 1) = answerDigits problem count ++ [columnSum problem count % 10] := by
      simp [answerDigits, List.range_succ]
    have whole := congrArg (10 ^ count * ·) (Nat.mod_add_div (columnSum problem count) 10)
    have next : carryInto problem (count + 1) = columnSum problem count / 10 := rfl
    rw [split, value_append, length, next, Nat.pow_succ, Nat.mod_mul]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    change _ = (problem.1 % 10 ^ count + 10 ^ count * digitOf problem.1 count) * _
    simp only [columnSum] at whole ⊢
    generalize carryInto problem count = over at *
    generalize digitOf problem.1 count = here at *
    generalize value (answerDigits problem count) = low at *
    generalize 10 ^ count = power at *
    generalize problem.1 % power = rest at *
    generalize (here * problem.2.val + over) % 10 = kept at *
    generalize (here * problem.2.val + over) / 10 = moved at *
    grind

/-! The question sheet of the task. -/

/-- The digits of the product have to be in the answer row, with nothing on either side of them. -/
def subject : Subject Mark Problem where
  page := page
  right problem page :=
    let answer := problem.1 * problem.2.val
    page.at (0, 5) = none ∧ (List.range (size problem + 2)).all fun column => page.at (site column 5) =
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

theorem finished_right {sums : Bool} {problem : Problem} {page : Page Mark} (ends : page.at = finished sums problem) :
    subject.right problem page = true := by
  simp only [subject, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  refine ⟨rfl, fun column few => ?_⟩
  by_cases inside : column < size problem
  · rw [ite_eq_left (.inl inside), ← digit_is]
    exact (at_answer (by omega) (by omega)).trans (by rw [show (-1 - (-1 - (column : Int))).toNat = column by omega])
  by_cases last : column = size problem + 1
  · subst last
    have : problem.1 * problem.2.val / 10 ^ (size problem + 1) = 0 := by
      refine Nat.div_eq_of_lt ?_
      rw [Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le (lt_width problem.1) (by have := (multiplier_bounds problem).2; omega) (by decide)
    rw [ite_eq_right (by simp only [this]; omega)]
    simp only [finished, site]
    grind
  · obtain rfl : column = size problem := by omega
    have over := carry_is problem (size problem)
    rw [show problem.1 % 10 ^ size problem = problem.1 from Nat.mod_eq_of_lt (lt_width problem.1)] at over
    have := carry_lt problem (size problem)
    have := (multiplier_bounds problem).2
    refine (at_last (by omega) (by omega)).trans ?_
    rw [← over, Nat.mod_eq_of_lt (by omega)]
    simp

/-- Multiplying a number by one digit from 2 to 9. -/
def multiplication (_ : Unit) : Contracts.Task Problem Nat := ⟨⟨(0, ⟨2, by decide⟩)⟩, fun problem answer => answer = problem.1 * problem.2.val, fun _ => ⟨_, rfl⟩⟩

inductive Kind where
  | number
  | multiplier

def Value : Kind → Type
  | .number => Nat
  | .multiplier => {multiplier : Nat // multiplier ∈ multipliers}

def content : Content (fun _ : Unit => Problem) (fun _ => Nat) where
  Kind := Kind
  Value := Value
  question _ problem := [⟨.number, problem.1⟩, ⟨.multiplier, problem.2⟩]
  answer _ result := [⟨.number, result⟩]

def tasks : Unit → Problem → Prop := fun _ _ => True

/-- The multiplier goes under the units, next to a cross, and there is a line under each digit of the number. The answer goes in row 5. -/
def sheet : Sheet Mark where
  sign := some ({ first := (0, 1) }, cross)
  value index := { first := (-1, index), step := (-1, 0) }
  beside index := if index = 0 then some ((0, 2), line) else none
  answer index := { first := (if index = 0 then -1 else 0, 5), step := (-1, 0) }

theorem along (index place : Nat) : (sheet.value index).at 0 place = (-1 - (place : Int), (index : Int)) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega
theorem answers (place : Nat) : (sheet.answer 0).at 0 place = (-1 - (place : Int), 5) := by
  simp only [sheet, Track.at, Place.site]; ext <;> simp; omega

theorem drawn (problem : Problem) (site : Site) : (page problem).at site = (sheet.page 0 [(digits problem.1).map digit, [digit problem.2.val]]).at site := by
  obtain ⟨x, y⟩ := site
  simp only [Sheet.page, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.at_append,
    Sheet.at_underlined (sheet := sheet) (index := 0) (right := -1) (row := 0) (along 0) rfl, Sheet.at_draw (sheet := sheet) (index := 0 + 1) (right := -1) (row := 1) (along 1) rfl]
  rw [given_at true]
  have sign : Page.at (sheet.printed 0) (x, y) = if x = 0 ∧ y = 1 then some cross else none := by
    rw [show sheet.printed 0 = [((0, 1), cross)] from rfl]; simp only [Page.at_cons, Page.at_nil, Prod.mk.injEq, eq_comm (a := (0 : Int)), eq_comm (a := (1 : Int))]
  rw [sign]
  by_cases here : x = 0 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := here; simp [at_cross]
  rw [ite_eq_right here, Option.none_or]
  by_cases second : x = -1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := second; simp [at_multiplier]
  have rest : (if y = 1 ∧ x ≤ -1 then [digit problem.2.val][(-1 - x).toNat]? else none) = none := by
    split
    · rw [List.getElem?_eq_none]; simp; omega
    · rfl
  refine Eq.trans ?_ ((show ∀ one other : Option Mark, other = none → one = one.or other from fun _ _ none_ => by rw [none_, Option.or_none]) _ _ rest)
  by_cases left : x < 0
  · by_cases few : (-1 - x).toNat < size problem
    · have few' : (-1 - x).toNat < width problem.1 := few
      by_cases top : y = 0
      · subst top
        rw [ite_eq_left (.inr (.inr ⟨left, few, .inl rfl⟩)), at_digit left few]
        simp [show x ≤ -1 by omega, digits, few']
      · by_cases low : y = 2
        · subst low
          rw [ite_eq_left (.inr (.inr ⟨left, few, .inr rfl⟩)), at_line left few]
          simp [show x ≤ -1 by omega, digits, few']
        · rw [ite_eq_right (by omega)]; simp [top, low]
    · have past : width problem.1 ≤ (-1 - x).toNat := Nat.le_of_not_lt few
      rw [ite_eq_right (by omega)]
      simp [digits, List.getElem?_eq_none, past]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Numbers are written with no more digits than they need. -/
def word : ∀ kind, Value kind → List Mark
  | .number, number => (digits number).map digit
  | .multiplier, multiplier => [digit multiplier.val]

def asks : Asks multiplication content subject tasks := .plain word
  (fun kind value other same => match kind, value, other, same with
    | .number, one, two, same => word_apart digit (fun same => by injection same) one two same
    | .multiplier, _, _, same => Subtype.ext (by injection List.singleton_inj.mp same))
  (fun _ => sheet) (fun _ => ⟨fun _ same => (by cases same; rfl), fun _ => ⟨rfl, rfl⟩⟩) (fun _ problem => problem) (fun _ question => ⟨fun _ => ⟨question, rfl⟩, fun _ => trivial⟩) (fun _ problem site => drawn problem site) (by
    intro _ problem one other first second ⟨x, y⟩ here there less
    match one, other with
    | 0, 1 =>
      rw [Sheet.at_underlined (sheet := sheet) (index := 0) (right := -1) (row := 0) (along 0) rfl, Sheet.at_draw (sheet := sheet) (index := 1) (right := -1) (row := 1) (along 1) rfl]
      by_cases row : y = 1
      · left; subst row; simp
      · right; rw [ite_eq_right (by omega)]
    | _ + 1, 1 => omega
    | _, 0 => omega
    | _, _ + 2 => cases there) (by
    intro _ problem last fine
    simp only [subject, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fine
    obtain ⟨after, fine⟩ := fine
    refine ⟨_, rfl, fun index value here => ?_, Sheet.separate_one, after⟩
    match index with
    | _ + 1 => cases here
    | 0 =>
      cases here
      have high := (multiplier_bounds problem).2
      have low := (multiplier_bounds problem).1
      have wide : width (problem.1 * problem.2.val) ≤ size problem + 1 := by
        refine width_le (by omega) ?_
        rw [Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le (lt_width problem.1) (by omega) (by decide)
      refine ⟨fun same => by have := congrArg List.length same; simp [word, digits] at this; have := width_pos (problem.1 * problem.2.val); omega, ?_, fun place _ => ?_, by decide,
        fun _ mark here => absurd (here.symm.trans after) nofun⟩
      rotate_left
      · refine (drawn problem _).symm.trans ?_
        rw [show (sheet.answer 0).at 0 place = (((sheet.answer 0).at 0 place).1, ((sheet.answer 0).at 0 place).2) from rfl, given_at true]
        rw [ite_eq_right (by simp [sheet, Track.at, Place.site])]
      refine reads_digits answers fun column few => (fine column (by have : column ≤ width (problem.1 * problem.2.val) := few; omega)).trans ?_
      have same : (column < size problem ∨ problem.1 * problem.2.val / 10 ^ column ≠ 0) ↔ column < width (problem.1 * problem.2.val) := by
        refine ⟨fun which => ?_, fun inside => (lt_width_iff.mp inside).imp (fun zero => by have := size_pos problem; omega) id⟩
        refine lt_width_iff.mpr (which.elim (fun inside => (lt_width_iff.mp inside).imp id fun some_ none_ => some_ ?_) .inr)
        have := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp none_
        exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) this)
      by_cases inside : column < width (problem.1 * problem.2.val)
      · rw [ite_eq_left (same.mpr inside), ite_eq_left inside]; rfl
      · rw [ite_eq_right (mt same.mp inside), ite_eq_right inside])

/-! The DAGs. -/

open Mastery

inductive Skill where
  | timesTables
  | multiplying
deriving DecidableEq

/-- Times tables, and then multiplying by one digit without forming the sums. -/
def short : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.timesTables, .multiplying]
    nodup := by decide
    before := fun one other => one = .timesTables ∧ other = .multiplying
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; cases same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; cases same }
  part := fun | .timesTables => steps timesTables | .multiplying => steps allAtOnce
  anchor _ := .multiplying
  taught _ := by simp

/-- Times tables, and then multiplying by one digit, with the sums. -/
def whole : Course (learner subject tasks) Skill :=
  { short with part := fun | .timesTables => steps timesTables | .multiplying => steps (addingTheCarry ++ withoutCarrying ++ withCarrying) }

inductive SmallSkill where
  | timesTables
  | addingTheCarry
  | withoutCarrying
  | withCarrying
deriving DecidableEq

/-- Times tables and then multiplying without carrying. With these and with adding the carry, multiplying with carrying. -/
def gradual : Course (learner subject tasks) SmallSkill where
  dag := {
    vertices := [.timesTables, .addingTheCarry, .withoutCarrying, .withCarrying]
    nodup := by decide
    before := fun one other => (one = .timesTables ∧ other = .withoutCarrying) ∨ (one ≠ .withCarrying ∧ other = .withCarrying)
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; cases one <;> simp
    trans := by intro one other third; cases one <;> cases other <;> cases third <;> simp }
  part := fun
    | .timesTables => steps timesTables | .addingTheCarry => steps addingTheCarry
    | .withoutCarrying => steps withoutCarrying | .withCarrying => steps withCarrying
  anchor _ := .withCarrying
  taught _ := by simp

/-- With one of these sets of rules, every multiplication ends right. -/
theorem solved {sums : Bool} {all : List (Step Mark)} (enough : Enough sums all) {program : Entry Mark → Prop} (same : ∀ entry, entry ∈ steps all ↔ program entry)
    (problem : Problem) : ∃ all count, (∀ entry, entry ∈ all ↔ program entry) ∧ EndsRight all (subject.right problem) count (subject.start problem) :=
  ⟨_, _, same, ends_of_over (fills enough problem).over_within fun _ reaches over => finished_right ((fills enough problem).ends reaches over)⟩

theorem short_valid : short.Valid := by
  have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → short.Solves skills () := fun every problem =>
    solved atOnce_enough (fun entry => by
      simp only [atOnce, steps, List.map_append, List.mem_append]
      constructor
      · rintro (member | member)
        · exact ⟨.timesTables, every _, member⟩
        · exact ⟨.multiplying, every _, member⟩
      · rintro ⟨_ | _, _, member⟩
        · exact .inl member
        · exact .inr member) problem.val
  rintro ⟨⟩
  exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, short]), solves (by intro skill; cases skill <;> simp [Course.all, short])⟩

theorem whole_valid : whole.Valid := by
  have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → whole.Solves skills () := fun every problem =>
    solved inSteps_enough (fun entry => by
      simp only [inSteps, steps, List.map_append, List.append_assoc, List.mem_append (s := timesTables.map _)]
      constructor
      · rintro (member | member)
        · exact ⟨.timesTables, every _, member⟩
        · exact ⟨.multiplying, every _, by simpa [whole, steps] using member⟩
      · rintro ⟨_ | _, _, member⟩
        · exact .inl member
        · exact .inr (by simpa [whole, steps] using member)) problem.val
  rintro ⟨⟩
  exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, whole, short]), solves (by intro skill; cases skill <;> simp [Course.all, whole, short])⟩

theorem gradual_valid : gradual.Valid := by
  have solves : ∀ {skills : SmallSkill → Prop}, (∀ skill, skills skill) → gradual.Solves skills () := fun every problem =>
    solved inSteps_enough (fun entry => by
      simp only [inSteps, steps, List.map_append, List.mem_append]
      constructor
      · rintro (((member | member) | member) | member)
        · exact ⟨.timesTables, every _, member⟩
        · exact ⟨.addingTheCarry, every _, member⟩
        · exact ⟨.withoutCarrying, every _, member⟩
        · exact ⟨.withCarrying, every _, member⟩
      · rintro ⟨_ | _ | _ | _, _, member⟩
        · exact .inl (.inl (.inl member))
        · exact .inl (.inl (.inr member))
        · exact .inl (.inr member)
        · exact .inr member) problem.val
  rintro ⟨⟩
  exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, gradual]), solves (by intro skill; cases skill <;> simp [Course.all, gradual])⟩

/-! All three cover the same task, on the same sheets. -/

def short_covers : Covers multiplication content short := ⟨asks, short_valid⟩
def whole_covers : Covers multiplication content whole := ⟨asks, whole_valid⟩
def gradual_covers : Covers multiplication content gradual := ⟨asks, gradual_valid⟩

end Ink.Multiplying
