import InkWorksheet

/-! Ordinary decimal numerals, for sheets that use any glyphs for the ten digits. -/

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

theorem value_digits (number : Nat) : value (digits number) = number := by
  have all : ∀ count, value ((List.range count).map (digitOf number)) = number % 10 ^ count := by
    intro count; induction count with
    | zero => simp [value, Nat.mod_one]
    | succ count ih =>
      rw [List.range_succ, List.map_append, value_append, ih, Nat.pow_succ, Nat.mod_mul]
      simp [value, digitOf]
  rw [digits, all, Nat.mod_eq_of_lt (lt_width number)]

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

variable {limits : Limits} (glyph : Nat → Glyph limits)

/-- The ten digits have different glyphs. -/
def Apart : Prop := ∀ {one other}, one < 10 → other < 10 → glyph one = glyph other → one = other

variable {glyph}

theorem map_apart (apart : Apart glyph) : ∀ {one other : List Nat}, (∀ digit ∈ one, digit < 10) → (∀ digit ∈ other, digit < 10) →
    one.map glyph = other.map glyph → one = other
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, same => by simp at same
  | _ :: _, [], _, _, same => by simp at same
  | first :: rest, second :: others, small, small', same => by
    simp only [List.map_cons, List.cons.injEq] at same
    rw [apart (small _ (by simp)) (small' _ (by simp)) same.1, map_apart apart (fun digit member => small digit (by simp [member]))
      (fun digit member => small' digit (by simp [member])) same.2]

/-- Numbers written as one word, units first and without extra zeros. -/
def numerals (apart : Apart glyph) : Notation limits Nat where
  writes number words := words = [(digits number).map glyph]
  writable _ := ⟨_, rfl⟩
  readable first second := by
    have := map_apart apart digits_lt digits_lt (List.cons.inj (first.symm.trans second)).1
    exact (value_digits _).symm.trans ((congrArg value this).trans (value_digits _))

theorem definite (apart : Apart glyph) {number : Nat} {first second : Words limits} (one : (numerals apart).writes number first)
    (other : (numerals apart).writes number second) : first = second := Eq.trans one (Eq.symm other)

theorem length_digits (number : Nat) : ((digits number).map glyph).length = width number := by simp [digits]

theorem get_digits {number place : Nat} (inside : place < width number) :
    ((digits number).map glyph)[place]? = some (glyph (digitOf number place)) := by simp [digits, inside]

/-- Digits along a track, the units first. After the last one there may be zeros. -/
def track (first second step : Site) : Track limits :=
  ⟨(.edge, .edge), first, second, step, none, false, none, some (glyph 0)⟩

/-- A row of digits is read as the number that it stands for, and as no other. -/
theorem shows_iff (apart : Apart glyph) {first second step : Site} {board : Board limits} {list : List Nat}
    (some_ : 0 < list.length) (small : ∀ digit ∈ list, digit < 10)
    (text : (track (glyph := glyph) first second step).Text board 0 (list.map glyph)) (number : Nat) :
    AnswerLayout.Shows (fun value => if value = 0 then some (track (glyph := glyph) first second step) else none)
      [[(digits number).map glyph]] board ↔ number = value list := by
  have zeros : ∀ count, List.replicate count (glyph 0) = (List.replicate count 0).map glyph := by simp
  constructor
  · intro shows
    obtain ⟨_, other, along, _, count, same⟩ := shows 0 (Nat.zero_le _)
    cases along.unique text
    have same : list.map glyph = (digits number ++ List.replicate count 0).map glyph := by
      simpa [track, padding] using same
    have := map_apart apart small (by
      intro digit member
      rcases List.mem_append.mp member with member | member
      · exact digits_lt digit member
      · rw [(List.mem_replicate.mp member).2]; decide) same
    rw [this, value_append, value_digits, value_zeros]; simp
  · rintro rfl which inside
    match which with
    | 0 =>
      refine ⟨Nat.le_refl _, _, text, 0, list.length - width (value list), ?_⟩
      have := congrArg (List.map glyph) (digits_padded some_ small)
      simpa [track, padding] using this
    | 1 => rfl
    | _ + 2 => exact absurd inside (by simp)

end Ink.Decimal
