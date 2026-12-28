import InkDisplayDigits
import InkWorksheet

/-! Ordinary decimal numerals as a notation for natural numbers. -/

set_option autoImplicit false

namespace Grade4.InkDecimalNotation

open Ink InkDecimal

theorem columns_length (a b : Nat) : ∀ i, i < (decimalColumns a b).length →
    (decimalColumns a b)[i]? = some (InkMultiply.digitAt a i, InkMultiply.digitAt b i) := by
  fun_induction decimalColumns a b with
  | case1 a b small =>
    intro i less
    obtain rfl : i = 0 := by simp at less; omega
    simp [InkMultiply.digitAt_zero]
  | case2 a b large ih =>
    intro i less
    cases i with
    | zero => simp [InkMultiply.digitAt_zero]
    | succ i =>
      simp only [List.length_cons] at less
      simp [ih i (by omega), InkMultiply.digitAt_succ]

theorem width_small {n : Nat} (small : n < 10) : InkMultiply.width n = 1 := by
  unfold InkMultiply.width
  rw [decimalColumns]
  simp [small]

theorem width_large {n : Nat} (large : ¬ n < 10) :
    InkMultiply.width n = InkMultiply.width (n / 10) + 1 := by
  unfold InkMultiply.width
  rw [decimalColumns.eq_def n 0]
  simp [large]

theorem length_max (a b : Nat) :
    (decimalColumns a b).length = max (InkMultiply.width a) (InkMultiply.width b) := by
  fun_induction decimalColumns a b with
  | case1 a b small => simp [width_small small.1, width_small small.2]
  | case2 a b large ih =>
    have pa := InkMultiply.width_pos (a / 10)
    have pb := InkMultiply.width_pos (b / 10)
    rw [List.length_cons, ih]
    by_cases sa : a < 10 <;> by_cases sb : b < 10
    · exact absurd ⟨sa, sb⟩ large
    · have := width_small (show a / 10 < 10 by omega)
      rw [width_small sa, width_large sb]; omega
    · have := width_small (show b / 10 < 10 by omega)
      rw [width_large sa, width_small sb]; omega
    · rw [width_large sa, width_large sb]; omega

theorem digitAt_add (digit : Nat) (small : digit < 10) (higher i : Nat) :
    InkMultiply.digitAt (digit + 10 * higher) (i + 1) = InkMultiply.digitAt higher i := by
  rw [InkMultiply.digitAt_succ]
  congr 1
  omega

/-- Ordinary decimal digits, units first. -/
def decimal (n : Nat) : List (Glyph InkDecimal.limits) :=
  (decimalColumns n 0).map (digitGlyph ∘ Prod.fst)

theorem decimal_length (n : Nat) : (decimal n).length = InkMultiply.width n := by
  simp [decimal, InkMultiply.width]

theorem decimal_get (n i : Nat) (less : i < InkMultiply.width n) :
    (decimal n)[i]? = some (digitGlyph (InkMultiply.digitAt n i)) := by
  simp [decimal, columns_length n 0 i less]

theorem beyond (n i : Nat) (past : InkMultiply.width n ≤ i) : InkMultiply.digitAt n i = 0 := by
  have bound := InkMultiply.width_bound n
  have power : 10 ^ InkMultiply.width n ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) past
  simp [InkMultiply.digitAt, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bound power), units]

theorem decimal_injective {a b : Nat} (same : decimal a = decimal b) : a = b := by
  have widths : InkMultiply.width a = InkMultiply.width b := by
    rw [← decimal_length, ← decimal_length, same]
  refine InkDisplayDigits.eq_of_digits (InkMultiply.width_bound a) (widths ▸ InkMultiply.width_bound b) ?_
  intro i less
  have cells := decimal_get a i less
  rw [same, decimal_get b i (widths ▸ less)] at cells
  exact Fin.ext (congrArg Fin.val (Option.some.inj cells)).symm

/-- Decimal numerals, units first and without extra zeros. -/
def numerals : Notation InkDecimal.limits Nat where
  writes n words := words = [decimal n]
  writable _ := ⟨_, rfl⟩
  readable first second := decimal_injective (List.cons.inj (first.symm.trans second)).1

theorem numerals_definite {n : Nat} {first second : Words InkDecimal.limits}
    (one : numerals.writes n first) (other : numerals.writes n second) : first = second :=
  Eq.trans one (Eq.symm other)

/-- Two numbers in, one number out, in the shape that several tasks share. -/
theorem spelled_pair {a b : Nat} {written : List (Words InkDecimal.limits)}
    (spelled : Spells (Value := fun _ : Unit => Nat) (fun _ => numerals) [⟨(), a⟩, ⟨(), b⟩] written) :
    written = [[decimal a], [decimal b]] := by
  match written, spelled with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

theorem spelled_single {n : Nat} {written : List (Words InkDecimal.limits)}
    (spelled : Spells (Value := fun _ : Unit => Nat) (fun _ => numerals) [⟨(), n⟩] written) :
    written = [[decimal n]] := by
  match written, spelled with
  | [_], ⟨first, _⟩ => rw [show _ = _ from first]

/-- One digit of a numeral, with a zero beyond its last digit. -/
def digitCell (value place : Nat) : Cell InkDecimal.limits :=
  .glyph value 0 place (some (digitGlyph 0))

theorem shown_digit (written : List (Words InkDecimal.limits)) (value n i : Nat)
    (spelled : written.getD value [] = [decimal n]) :
    (digitCell value i).shown written = some (digitGlyph (InkMultiply.digitAt n i)) := by
  simp only [digitCell, Cell.shown, glyphAt, spelled]
  by_cases small : i < InkMultiply.width n
  · change (decimal n)[i]?.or _ = _
    rw [decimal_get n i small]
    rfl
  · change (decimal n)[i]?.or _ = _
    rw [List.getElem?_eq_none (by rw [decimal_length]; omega), beyond n i (Nat.le_of_not_lt small)]
    rfl

/-- The only glyphs of a written pair of numbers are the digits of the two. -/
theorem pair_glyphs {a b value word place : Nat}
    (present : (glyphAt [[decimal a], [decimal b]] value word place).isSome) :
    word = 0 ∧ (value = 0 ∧ place < InkMultiply.width a ∨ value = 1 ∧ place < InkMultiply.width b) := by
  unfold glyphAt at present
  match value, word with
  | 0, 0 => exact ⟨rfl, .inl ⟨rfl, by simpa [decimal_length] using present⟩⟩
  | 1, 0 => exact ⟨rfl, .inr ⟨rfl, by simpa [decimal_length] using present⟩⟩
  | 0, _ + 1 => simp at present
  | 1, _ + 1 => simp at present
  | _ + 2, _ => simp at present

theorem width_le {n size : Nat} (positive : 0 < size) (small : n < 10 ^ size) :
    InkMultiply.width n ≤ size := by
  induction size generalizing n with
  | zero => omega
  | succ size ih =>
    by_cases tiny : n < 10
    · rw [width_small tiny]; omega
    · rw [width_large tiny]
      have positive : 0 < size := by
        rcases size with _ | size
        · simp at small; omega
        · omega
      have := ih (n := n / 10) positive (by rw [Nat.pow_succ] at small; omega)
      omega

/-- The track of a decimal number, highest digit nearest the start when it runs backward, with
zeros where the number does not fill it. -/
def digitTrack (origin : Origin × Origin) (first second step : Site) (backward : Bool) :
    Track InkDecimal.limits :=
  ⟨origin, first, second, step, none, backward, none, some (digitGlyph 0)⟩

/-- A text that spells the digits of a number, padded with zeros, reads as that number only. -/
private theorem padded_iff {origin first second step backward} {text : List (Glyph InkDecimal.limits)}
    {total : Nat} (positive : 0 < text.length) (bound : total < 10 ^ text.length)
    (digits : ∀ i < text.length, text[i]? = some (digitGlyph (InkMultiply.digitAt total i)))
    (n : Nat) : (digitTrack origin first second step backward).Padded text (decimal n) ↔ n = total := by
  have spelled (m count i : Nat) (inside : i < InkMultiply.width m + count) :
      (decimal m ++ List.replicate count (digitGlyph 0))[i]? =
        some (digitGlyph (InkMultiply.digitAt m i)) := by
    by_cases early : i < InkMultiply.width m
    · rw [List.getElem?_append_left (by rwa [decimal_length]), decimal_get m i early]
    · rw [List.getElem?_append_right (by rw [decimal_length]; omega), beyond m i (by omega),
        List.getElem?_replicate, decimal_length]
      exact ite_eq_left (by omega)
  constructor
  · rintro ⟨_, count, same⟩
    simp only [digitTrack, padding, List.nil_append] at same
    have length := congrArg List.length same
    simp only [List.length_append, decimal_length, List.length_replicate] at length
    refine InkDisplayDigits.eq_of_digits (length := text.length) (Nat.lt_of_lt_of_le
      (InkMultiply.width_bound n) (Nat.pow_le_pow_right (by decide) (by omega))) bound fun i less => ?_
    have agreed := digits i less
    rw [same, spelled n count i (by omega)] at agreed
    exact Fin.ext (congrArg Fin.val (Option.some.inj agreed) : _)
  · rintro rfl
    have fits := width_le positive bound
    refine ⟨0, text.length - InkMultiply.width n, ?_⟩
    simp only [digitTrack, padding, List.nil_append]
    refine List.ext_getElem? fun i => ?_
    by_cases inside : i < text.length
    · rw [digits i inside, spelled n _ i (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
        simp only [List.length_append, decimal_length, List.length_replicate]; omega)]

/-- The first `size` digits of a number, lowest first. -/
def digitsOf (total size : Nat) : List (Glyph InkDecimal.limits) :=
  (List.range size).map fun i => digitGlyph (InkMultiply.digitAt total i)

/-- A sheet whose only track spells the digits of a number shows that number and no other. -/
theorem shows_iff {origin first second step backward} {board : Board InkDecimal.limits}
    {total size : Nat} (positive : 0 < size) (bound : total < 10 ^ size)
    (spells : (digitTrack origin first second step backward).Text board 0
      (if backward then (digitsOf total size).reverse else digitsOf total size)) (n : Nat) :
    AnswerLayout.Shows (fun value => if value = 0 then some (digitTrack origin first second step backward)
      else none) [[decimal n]] board ↔ n = total := by
  have length : (digitsOf total size).length = size := by simp [digitsOf]
  have read := padded_iff (origin := origin) (first := first) (second := second) (step := step)
    (backward := backward) (text := digitsOf total size) (total := total)
    (by omega) (by rwa [length]) (fun i less => by
      rw [length] at less
      simp [digitsOf, less]) n
  constructor
  · intro shows
    obtain ⟨_, same, text, along, padded⟩ := shows 0 (Nat.zero_le _)
    cases (List.cons.inj same).1
    cases along.unique spells
    refine read.mp ?_
    cases backward <;> simpa [digitTrack] using padded
  · intro same value inside
    match value with
    | 0 =>
      refine ⟨decimal n, rfl, _, spells, ?_⟩
      cases backward <;> simpa [digitTrack] using read.mpr same
    | 1 => rfl
    | _ + 2 => exact absurd inside (by simp)

end Grade4.InkDecimalNotation
