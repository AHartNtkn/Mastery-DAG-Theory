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

/-! Writing numbers with ten marks for the digits. -/

section Numerals

variable {Mark : Type} (mark : Nat → Mark)

/-- The number has these many digits, with zeros in front if there are more than it needs. The squares are listed from the units on. After the last digit something
else stands there, usually nothing. -/
def inRow (along : Nat → Site) (places number : Nat) (stop : Option Mark := none) : Written Mark :=
  (List.range (places + 1)).map fun column => (along column, if column < places then some (mark (digitOf number column)) else stop)

variable {mark} {along : Nat → Site} {stop : Option Mark} {page : Page Mark}

theorem shows_row {places number : Nat} : page.Shows (inRow mark along places number stop) ↔
    ∀ column ≤ places, page.at (along column) = if column < places then some (mark (digitOf number column)) else stop := by
  simp only [Page.Shows, inRow, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun shows column few => shows _ ⟨column, few, rfl⟩, by rintro here _ ⟨column, few, rfl⟩; exact here column few⟩

/-- No page shows two numbers in the same row. -/
theorem row_once (apart : ∀ {one other}, mark one = mark other → one = other) (ends : ∀ digit, stop ≠ some (mark digit)) {one other places room : Nat}
    (fits : width one ≤ places) (fits' : width other ≤ room) (first : page.Shows (inRow mark along places one stop)) (second : page.Shows (inRow mark along room other stop)) :
    one = other ∧ places = room := by
  rw [shows_row] at first second
  have same : places = room := by
    rcases Nat.lt_trichotomy places room with less | same | more
    · have := (first places (Nat.le_refl _)).symm.trans (second places (Nat.le_of_lt less))
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left less] at this
      exact absurd this (ends _)
    · exact same
    · have := (second room (Nat.le_refl _)).symm.trans (first room (Nat.le_of_lt more))
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left more] at this
      exact absurd this (ends _)
  subst same
  refine ⟨?_, rfl⟩
  have all : (List.range places).map (digitOf one) = (List.range places).map (digitOf other) := List.map_congr_left fun column member => by
    have few := List.mem_range.mp member
    have := (first column (Nat.le_of_lt few)).symm.trans (second column (Nat.le_of_lt few))
    rw [ite_eq_left few, ite_eq_left few] at this
    exact apart (Option.some.inj this)
  have := congrArg value all
  rwa [value_range, value_range, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width one) (Nat.pow_le_pow_right (by decide) fits)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_width other) (Nat.pow_le_pow_right (by decide) fits'))] at this

/-- A number as a word, units first. -/
def number (mark : Nat → Mark) (value : Nat) : List Mark := (digits value).map mark

/-- Zeros can fill up the places in front. -/
theorem fill_zeros (least value : Nat) : fill (some (mark 0)) least (number mark value) = (List.range (max least (width value))).map fun column => mark (digitOf value column) := by
  refine List.ext_getElem? fun column => ?_
  simp only [fill, number, digits, List.getElem?_append, List.length_map, List.length_range, Option.map_some, Option.getD_some, List.getElem?_map, List.getElem?_replicate]
  by_cases short : column < width value
  · rw [ite_eq_left short, List.getElem?_range short, List.getElem?_range (by omega)]; rfl
  · rw [ite_eq_right short]
    by_cases inside : column < least
    · rw [ite_eq_left (by omega), List.getElem?_range (by omega)]; simp [beyond (Nat.le_of_not_lt short)]
    · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

theorem write_total (least value : Nat) : write along (fill (some (mark 0)) least (number mark value)) = inRow mark along (max least (width value)) value := by
  rw [fill_zeros, write, inRow, List.length_map, List.length_range]
  refine List.map_congr_left fun column _ => ?_
  by_cases few : column < max least (width value) <;> simp [few]

/-- No page shows two answers that are numbers in the same row, whatever zeros are in front. -/
theorem total_once (apart : ∀ {one other}, mark one = mark other → one = other) {one other least : Nat}
    (first : page.Shows (write along (fill (some (mark 0)) least (number mark one)))) (second : page.Shows (write along (fill (some (mark 0)) least (number mark other)))) : one = other := by
  rw [write_total] at first second
  exact (row_once (stop := none) apart (fun _ => nofun) (Nat.le_max_right _ _) (Nat.le_max_right _ _) first second).1

/-- It is enough to look at one more square than the answer can have digits. -/
theorem shows_total {least most value : Nat} (some_ : 0 < least) (fits : least ≤ most) (fits' : width value ≤ most)
    (here : ∀ column < most + 1, page.at (along column) = if column < least ∨ value / 10 ^ column ≠ 0 then some (mark (value / 10 ^ column % 10)) else none) :
    page.Shows (write along (fill (some (mark 0)) least (number mark value))) := by
  rw [write_total]
  refine shows_row.mpr fun column few => ?_
  have same : column < max least (width value) ↔ column < least ∨ value / 10 ^ column ≠ 0 := by
    rw [show column < max least (width value) ↔ column < least ∨ column < width value by omega, lt_width_iff]
    exact ⟨fun which => which.elim .inl fun which => which.elim (fun zero => .inl (zero ▸ some_)) .inr, fun which => which.imp id .inr⟩
  rw [here column (by have := Nat.max_le.mpr ⟨fits, fits'⟩; omega)]
  simp only [same, digitOf]

end Numerals

end Ink.Decimal
