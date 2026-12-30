import Sheets

/-! Ordinary decimal numerals, with any marks for the ten digits. -/

set_option autoImplicit false

namespace Ink.Decimal

/-- The digit at this place, counted from the units. -/
def digitOf (number place : Nat) : Nat := number / 10 ^ place % 10

theorem digit_lt (number place : Nat) : digitOf number place < 10 := Nat.mod_lt _ (by decide)

/-- The number of digits. -/
def width (number : Nat) : Nat := if number < 10 then 1 else width (number / 10) + 1
termination_by number

theorem width_pos (number : Nat) : 0 < width number := by unfold width; split <;> omega

theorem lt_width (number : Nat) : number < 10 ^ width number := by
  induction number using Nat.strongRecOn with
  | ind number ih =>
    unfold width
    split
    · simpa
    · have := ih (number / 10) (by omega)
      rw [Nat.pow_succ]; omega

theorem width_le {number count : Nat} (some_ : 0 < count) (small : number < 10 ^ count) : width number ≤ count := by
  induction count generalizing number with
  | zero => omega
  | succ count ih =>
    unfold width
    split
    · omega
    · have : 0 < count := by
        rcases count with _ | count
        · simp at small; omega
        · omega
      have := ih (number := number / 10) this (by rw [Nat.pow_succ] at small; omega)
      omega

/-- A number has a digit in the units, and in each further place that it is large enough for. -/
theorem lt_width_iff {number place : Nat} : place < width number ↔ place = 0 ∨ number / 10 ^ place ≠ 0 := by
  induction place generalizing number with
  | zero => simp [width_pos]
  | succ place ih =>
    unfold width
    have down : number / 10 ^ (place + 1) = number / 10 / 10 ^ place := by rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    split
    · have : number / 10 = 0 := by omega
      simp [down, this]
    · rw [Nat.succ_lt_succ_iff, ih, down]
      refine ⟨fun which => .inr (which.elim (fun zero => by subst zero; simp; omega) id), fun which => .inr (which.resolve_left (by omega))⟩

theorem beyond {number place : Nat} (past : width number ≤ place) : digitOf number place = 0 := by
  have := Nat.lt_of_lt_of_le (lt_width number) (Nat.pow_le_pow_right (n := 10) (by decide) past)
  simp [digitOf, Nat.div_eq_of_lt this]

/-- The number that these digits stand for, units first. -/
def value : List Nat → Nat
  | [] => 0
  | first :: rest => first + 10 * value rest

theorem value_append (one other : List Nat) : value (one ++ other) = value one + 10 ^ one.length * value other := by
  induction one with
  | nil => simp [value]
  | cons first rest ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 10 (10 ^ _)]

theorem value_zeros (count : Nat) : value (List.replicate count 0) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, value, ih]

theorem value_lt : ∀ {digits : List Nat}, (∀ digit ∈ digits, digit < 10) → value digits < 10 ^ digits.length
  | [], _ => by simp [value]
  | first :: rest, small => by
    have := value_lt fun digit member => small digit (List.mem_cons_of_mem _ member)
    have := small first (by simp)
    simp only [value, List.length_cons, Nat.pow_succ]; omega

theorem value_get : ∀ {digits : List Nat}, (∀ digit ∈ digits, digit < 10) → ∀ place < digits.length,
    digits[place]? = some (digitOf (value digits) place)
  | first :: rest, small, 0, _ => by
    have := small first (by simp)
    simp only [List.getElem?_cons_zero, value, digitOf, Nat.pow_zero, Nat.div_one]
    congr 1; omega
  | first :: rest, small, place + 1, inside => by
    have rest_ := value_get (fun digit member => small digit (List.mem_cons_of_mem _ member)) place (by simpa using inside)
    have := small first (by simp)
    simp only [List.getElem?_cons_succ, rest_, value, digitOf, Nat.pow_succ]
    rw [Nat.mul_comm (10 ^ place), ← Nat.div_div_eq_div_mul]
    congr 3; omega

/-- The digits of a number, units first. -/
def digits (number : Nat) : List Nat := (List.range (width number)).map (digitOf number)

theorem value_range (number count : Nat) : value ((List.range count).map (digitOf number)) = number % 10 ^ count := by
  induction count with
  | zero => simp [value, Nat.mod_one]
  | succ count ih =>
    rw [List.range_succ, List.map_append, value_append, ih, Nat.pow_succ, Nat.mod_mul]
    simp [value, digitOf]

theorem value_digits (number : Nat) : value (digits number) = number := by
  rw [digits, value_range, Nat.mod_eq_of_lt (lt_width number)]

theorem digits_lt {number : Nat} : ∀ digit ∈ digits number, digit < 10 := by
  intro digit member
  obtain ⟨place, _, rfl⟩ := List.mem_map.mp member
  exact digit_lt _ _

/-- Any digits are those of the number that they stand for, and then zeros. -/
theorem digits_padded {list : List Nat} (some_ : 0 < list.length) (small : ∀ digit ∈ list, digit < 10) :
    list = digits (value list) ++ List.replicate (list.length - width (value list)) 0 := by
  have fits := width_le some_ (value_lt small)
  refine List.ext_getElem? fun place => ?_
  by_cases inside : place < list.length
  · rw [value_get small place inside, List.getElem?_append]
    have length : (digits (value list)).length = width (value list) := by simp [digits]
    rw [length]
    split
    · simp [digits, *]
    · rename_i past
      rw [List.getElem?_replicate, ite_eq_left (by omega), beyond (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [digits]; omega)]

/-! Writing numbers with ten marks for the digits, units first. -/

section Numerals

variable {Mark : Type} (mark : Nat → Mark) (apart : ∀ {one other}, mark one = mark other → one = other)
include apart

/-- With as many digits as there is room for, so that zeros fill up the front. -/
def padded : Notation Mark Nat where
  word number := (digits number).map mark
  pad := some (mark 0)
  readable {room more one other} same := by
    have undo : ∀ room number, fill (some (mark 0)) room ((digits number).map mark) = (digits number ++ List.replicate (room - width number) 0).map mark := fun room number => by
      simp [fill, digits]
    rw [undo, undo] at same
    have all := congrArg value ((List.map_inj_right fun _ _ => apart).mp same)
    simpa [value_append, value_digits, value_zeros] using all

/-- The digit in each place, up to the room. -/
theorem padded_writes {room number : Nat} (enough : width number ≤ room) : (padded mark apart).writes room number = (List.range room).map fun place => mark (digitOf number place) := by
  refine List.ext_getElem? fun place => ?_
  simp only [Notation.writes, padded, fill, digits, List.getElem?_append, List.length_map, List.length_range, Option.map_some, Option.getD_some, List.getElem?_map, List.getElem?_replicate]
  by_cases short : place < width number
  · rw [ite_eq_left short, List.getElem?_range short, List.getElem?_range (by omega)]; rfl
  · rw [ite_eq_right short]
    by_cases inside : place < room
    · rw [ite_eq_left (by omega), List.getElem?_range inside]; simp [beyond (Nat.le_of_not_lt short)]
    · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

theorem padded_least (number : Nat) : (padded mark apart).least number = width number := by simp [Notation.least, padded, digits]

/-- With no more digits than are needed, whatever the room. -/
theorem word_apart (one other : Nat) (same : (digits one).map mark = (digits other).map mark) : one = other := by
  have := (List.map_inj_right fun _ _ => apart).mp same
  rw [← value_digits one, this, value_digits]

end Numerals

/-- An answer in a row, from right to left, with some zeros in front. -/
theorem reads_padded {Mark : Type} [DecidableEq Mark] {mark : Nat → Mark} {apart} {track : Track} {room : Nat} {right row : Int} {page : Page Mark} {number count : Nat} (enough : width number ≤ count)
    (along : ∀ place : Nat, track.at room place = (right - place, row))
    (here : ∀ column : Nat, column ≤ count → page.at (right - column, row) = if column < count then some (mark (digitOf number column)) else none) :
    track.Reads room page ((padded mark apart).writes count number) := by
  rw [padded_writes mark apart enough]
  intro place few
  have := here place (by simpa using few)
  simp only [List.getElem?_map, List.length_map, List.length_range] at few ⊢
  rw [along, this]
  split <;> simp [*]

/-- An answer in a row, from right to left, with nothing in front. -/
theorem reads_digits {Mark : Type} [DecidableEq Mark] {mark : Nat → Mark} {track : Track} {room : Nat} {right row : Int} {page : Page Mark} {number : Nat}
    (along : ∀ place : Nat, track.at room place = (right - place, row))
    (here : ∀ column : Nat, column ≤ width number → page.at (right - column, row) = if column < width number then some (mark (digitOf number column)) else none) :
    track.Reads room page ((digits number).map mark) := by
  intro place few
  have := here place (by simpa [digits] using few)
  simp only [digits, List.getElem?_map, List.length_map, List.length_range] at few ⊢
  rw [along, this]
  split <;> simp [*]

/-- Two numbers under each other, to the left of a sign. -/
theorem at_two_rows {Mark : Type} {sheet : Sheet Mark} {sign : Mark} (mark : Nat → Mark) (signs : sheet.sign = some (⟨(0, 0), (0, 0)⟩, sign))
    (value : ∀ index : Nat, sheet.value index = { first := (-1, index), step := (-1, 0) }) (plain : ∀ index, sheet.beside index = none) (room one two places : Nat) (x y : Int) :
    (sheet.page room [(List.range places).map fun place => mark (digitOf one place), (List.range places).map fun place => mark (digitOf two place)]).at (x, y) =
      if x = 0 ∧ y = 0 then some sign else if x < 0 ∧ (-1 - x).toNat < places then
        if y = 0 then some (mark (digitOf one (-1 - x).toNat)) else if y = 1 then some (mark (digitOf two (-1 - x).toNat)) else none
      else none := by
  have along : ∀ index place : Nat, (sheet.value index).at room place = (-1 - (place : Int), (index : Int)) := fun index place => by
    rw [value]; simp only [Track.at, Place.site]; ext <;> simp; omega
  simp only [Sheet.page, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Page.at_append,
    Sheet.at_draw (sheet := sheet) (index := 0) (right := -1) (row := 0) (fun place => along 0 place) (plain 0),
    Sheet.at_draw (sheet := sheet) (index := 0 + 1) (right := -1) (row := 1) (fun place => along 1 place) (plain _)]
  have there : Page.at (sheet.printed room) (x, y) = if x = 0 ∧ y = 0 then some sign else none := by
    by_cases here : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := here; simp [Sheet.printed, Place.site, signs, Page.at]
    · rw [ite_eq_right here]; simp [Sheet.printed, Place.site, signs, Page.at]; omega
  rw [there]
  by_cases here : x = 0 ∧ y = 0
  · simp [here]
  rw [ite_eq_right here, ite_eq_right here, Option.none_or]
  by_cases inside : x < 0 ∧ (-1 - x).toNat < places
  · have left : x ≤ -1 := by omega
    rw [ite_eq_left inside]
    by_cases top : y = 0
    · simp [top, left, inside.2]
    · by_cases low : y = 1 <;> simp [top, low, left, inside.2]
  · rw [ite_eq_right inside]
    by_cases left : x ≤ -1
    · have past : places ≤ (-1 - x).toNat := by omega
      simp [past]
    · simp [left]

/-- The answer can go in any row from 2 on. -/
theorem two_rows_blank {Mark : Type} [DecidableEq Mark] {sheet : Sheet Mark} {sign : Mark} (mark : Nat → Mark) (signs : sheet.sign = some (⟨(0, 0), (0, 0)⟩, sign))
    (value : ∀ index : Nat, sheet.value index = { first := (-1, index), step := (-1, 0) }) (plain : ∀ index, sheet.beside index = none) {room one two places : Nat}
    (low : ∀ index place : Nat, 1 < ((sheet.answer index).at room place).2) :
    ∀ index place : Nat, (sheet.page room [(List.range places).map fun place => mark (digitOf one place), (List.range places).map fun place => mark (digitOf two place)]).at
      ((sheet.answer index).at room place) = none := by
  intro index place
  have := low index place
  rw [show (sheet.answer index).at room place = (((sheet.answer index).at room place).1, ((sheet.answer index).at room place).2) from rfl, at_two_rows mark signs value plain]
  rw [ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

theorem two_rows_apart {Mark : Type} [DecidableEq Mark] {sheet : Sheet Mark} (value : ∀ index : Nat, sheet.value index = { first := (-1, index), step := (-1, 0) })
    (plain : ∀ index, sheet.beside index = none) (room : Nat) (words : List (List Mark)) : sheet.Apart room words := by
  have along : ∀ index place : Nat, (sheet.value index).at room place = (-1 - (place : Int), (index : Int)) := fun index place => by
    rw [value]; simp only [Track.at, Place.site]; ext <;> simp; omega
  intro one other first second ⟨x, y⟩ _ _ less
  rw [Sheet.at_draw (along one) (plain _), Sheet.at_draw (along other) (plain _)]
  by_cases here : y = one
  · right; rw [ite_eq_right (by omega)]
  · left; rw [ite_eq_right (by omega)]

end Ink.Decimal
