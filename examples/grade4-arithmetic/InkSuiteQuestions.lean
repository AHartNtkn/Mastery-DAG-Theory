import InkSuiteContent
import InkAdditionWorksheet
import InkLcmWorksheet

/-! The question side of each Grade 4 worksheet, as a layout of written values. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal InkDecimalNotation

/-- A question sheet that prints exactly the board which the written procedure was proved on. -/
structure Asked (tag : Suite.Tag) where
  layout : QuestionLayout limits
  prints : ∀ input, layout.render ((ask tag input).map write) = Joint.display tag input
  displays : ∀ input, Displays
    (fun site cell => layout.cell (sizes ((ask tag input).map write)) site = cell) ((ask tag input).map write)

/-- The length of the only word of a value. -/
def size (measured : Sizes) (value : Nat) : Nat := (measured.getD value []).getD 0 0

/-- A digit of a value within a row of the given length, and a blank outside it. -/
def inRow (value length : Nat) (x : Int) : Cell limits :=
  if x < 0 then .mark none else if x.toNat < length then digitCell value x.toNat else .mark none

theorem shown_inRow {written : List (Words limits)} {value n : Nat} (length : Nat) (x : Int)
    (spelled : written.getD value [] = [decimal n]) :
    (inRow value length x).shown written = if x < 0 then none else
      if x.toNat < length then some (digitGlyph (InkMultiply.digitAt n x.toNat)) else none := by
  unfold inRow
  repeat' split
  all_goals first | rfl | exact shown_digit written value n _ spelled

theorem shown_mark (written : List (Words limits)) (content : Option (Glyph limits)) :
    (Cell.mark content).shown written = content := rfl

theorem inRow_natCast {value length place : Nat} (inside : place < length) :
    inRow value length (place : Int) = digitCell value place := by
  simp [inRow, inside, show ¬ (place : Int) < 0 by omega]

/-- Two numbers in rows, padded with zeros to a common length. -/
def pairRows (secondRow : Int) (extra : Nat) (fill : Nat → Site → Option (Glyph limits)) (start : Site) :
    QuestionLayout limits where
  cell measured site :=
    let length := max (size measured 0) (size measured 1)
    if site.2 = 0 then inRow 0 (length + extra) site.1 else
    if site.2 = secondRow then inRow 1 (length + extra) site.1 else .mark (fill length site)
  cursor _ := start

theorem pairRows_displays {secondRow : Int} {extra : Nat} {fill : Nat → Site → Option (Glyph limits)}
    {start : Site} (apart : secondRow ≠ 0) (a b : Nat) :
    Displays (fun site cell => (pairRows secondRow extra fill start).cell
      (sizes (([a, b].map number).map write)) site = cell) (([a, b].map number).map write) := by
  refine displays_numbers fun value n found place inside => ?_
  match value with
  | 0 =>
    cases found
    refine ⟨((place : Int), 0), some (digitGlyph 0), ?_⟩
    simp only [pairRows, size, sizes, write, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, decimal_length, ite_true]
    exact inRow_natCast (by omega)
  | 1 =>
    cases found
    refine ⟨((place : Int), secondRow), some (digitGlyph 0), ?_⟩
    simp only [pairRows, size, sizes, write, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, decimal_length, ite_true, apart, ite_false]
    exact inRow_natCast (by omega)
  | _ + 2 => simp at found

theorem pairRows_ink {secondRow : Int} {extra : Nat} {fill : Nat → Site → Option (Glyph limits)}
    {start : Site} (a b : Nat) (x y : Int) :
    ((pairRows secondRow extra fill start).render (([a, b].map number).map write)).ink (x, y) =
      let length := max (InkMultiply.width a) (InkMultiply.width b)
      if y = 0 then if x < 0 then none else
        if x.toNat < length + extra then some (digitGlyph (InkMultiply.digitAt a x.toNat)) else none else
      if y = secondRow then if x < 0 then none else
        if x.toNat < length + extra then some (digitGlyph (InkMultiply.digitAt b x.toNat)) else none else
      fill length (x, y) := by
  simp only [QuestionLayout.render, pairRows, size, sizes, write, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, decimal_length]
  repeat' split
  all_goals first
    | rfl
    | (rw [shown_inRow (n := a) _ _ rfl]; simp_all)
    | (rw [shown_inRow (n := b) _ _ rfl]; simp_all)

/-- An end mark in the first column past the numbers. -/
def endMark (length : Nat) (site : Site) : Option (Glyph limits) :=
  if 0 ≤ site.1 ∧ site.2 = 5 ∧ site.1.toNat = length then some 19 else none

/-- The spare high column holds a zero on both rows. -/
theorem spare_cell (select : Digit × Digit → Digit) (n : Nat) (columns : Columns) (length i : Nat)
    (count : columns.length = length) (past : ∀ i, length ≤ i → InkMultiply.digitAt n i = 0)
    (zero : select (0, 0) = 0)
    (cells : ∀ i, columns[i]?.map (digitGlyph ∘ select) =
      if i < length then some (digitGlyph (InkMultiply.digitAt n i)) else none) :
    (columns ++ [(0, 0)])[i]?.map (digitGlyph ∘ select) =
      if i < length + 1 then some (digitGlyph (InkMultiply.digitAt n i)) else none := by
  by_cases inside : i < length
  · rw [List.getElem?_append_left (by omega), cells i]
    simp [inside, Nat.lt_succ_of_lt inside]
  · rw [List.getElem?_append_right (by omega), count]
    by_cases last : i = length
    · subst last; simp [past _ (Nat.le_refl _), zero]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [show ¬ i < length + 1 by omega]

theorem spare_fst (a b i : Nat) : (decimalColumns a b ++ [(0, 0)])[i]?.map (digitGlyph ∘ Prod.fst) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) + 1 then
      some (digitGlyph (InkMultiply.digitAt a i)) else none :=
  spare_cell _ a _ _ i (length_max a b) (fun i past => beyond a i (by omega)) rfl (fst_cell a b)

theorem spare_snd (a b i : Nat) : (decimalColumns a b ++ [(0, 0)])[i]?.map (digitGlyph ∘ Prod.snd) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) + 1 then
      some (digitGlyph (InkMultiply.digitAt b i)) else none :=
  spare_cell _ b _ _ i (length_max a b) (fun i past => beyond b i (by omega)) rfl (snd_cell a b)

theorem spare_any (a b i : Nat) (mark : Glyph limits) :
    (decimalColumns a b ++ [(0, 0)])[i]?.map (fun _ => mark) =
      if i < max (InkMultiply.width a) (InkMultiply.width b) + 1 then some mark else none := by
  by_cases inside : i < max (InkMultiply.width a) (InkMultiply.width b) + 1
  · rw [List.getElem?_eq_getElem (by simp [length_max]; omega)]; simp [inside]
  · rw [List.getElem?_eq_none (by simp [length_max]; omega)]; simp [inside]

theorem board_eq {first second : Board limits} (ink : ∀ x y, first.ink (x, y) = second.ink (x, y))
    (pos : first.pos = second.pos) : first = second := by
  cases first; cases second
  exact (Board.mk.injEq ..).mpr ⟨funext fun ⟨x, y⟩ => ink x y, pos⟩

/- The same facts for displays that spell out the selection. -/
theorem fst_digit (a b i : Nat) : (decimalColumns a b)[i]?.map (fun d => digitGlyph d.1) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) then
      some (digitGlyph (InkMultiply.digitAt a i)) else none := fst_cell a b i

theorem snd_digit (a b i : Nat) : (decimalColumns a b)[i]?.map (fun d => digitGlyph d.2) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) then
      some (digitGlyph (InkMultiply.digitAt b i)) else none := snd_cell a b i

def subtractRows : QuestionLayout limits := pairRows (-2) 0 endMark (0, 0)

theorem subtractRows_prints (a b : Nat) :
    subtractRows.render (([a, b].map number).map write) = InkSubtract.displayOperands (a, b) := by
  refine board_eq (fun x y => ?_) rfl
  rw [subtractRows, pairRows_ink]
  simp only [InkSubtract.displayOperands, InkSubtract.displayRows, InkDecimal.read, InkDecimal.displayRows,
    fst_digit, snd_digit, length_max, endMark, Nat.add_zero]
  repeat' split
  all_goals first | rfl | omega | (simp_all; done) | (exfalso; simp_all; omega)

def Questions.subtract : Asked .subtract where
  layout := subtractRows
  prints input := subtractRows_prints _ _
  displays _ := pairRows_displays (by decide) _ _

def Questions.compare : Asked .compare where
  layout := subtractRows
  prints input := subtractRows_prints _ _
  displays _ := pairRows_displays (by decide) _ _

/-- The two rows of the place sheets, whose lower corner holds a first carry that nobody uses. -/
def placeRows : QuestionLayout limits :=
  pairRows 1 0 (fun length site => if site = (0, 2) then some (carryGlyph 0) else endMark length site) (0, 4)

theorem placeRows_prints (a b : Nat) : placeRows.render (([a, b].map number).map write) =
    InkPlaces.displayColumns (decimalColumns a b) := by
  refine board_eq (fun x y => ?_) rfl
  rw [placeRows, pairRows_ink]
  simp only [InkPlaces.displayColumns, InkDecimal.displayRows, fst_digit, snd_digit, length_max,
    endMark, Nat.add_zero, Prod.mk.injEq]
  repeat' split
  all_goals first | rfl | omega | (simp_all; done) | (exfalso; simp_all; omega)

def Questions.placeValue : Asked .placeValue where
  layout := placeRows
  prints input := placeRows_prints _ _
  displays _ := pairRows_displays (by decide) _ _

def Questions.fractionToDecimal : Asked .fractionToDecimal where
  layout := placeRows
  prints input := placeRows_prints _ _
  displays _ := pairRows_displays (by decide) _ _

def Questions.roundToPlace : Asked .roundToPlace where
  layout := pairRows (-2) 0 (fun length site =>
    if site.2 = 1 ∧ 0 ≤ site.1 ∧ site.1.toNat < length then some (digitGlyph 0) else endMark length site) (0, 0)
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    rw [show (ask .roundToPlace input).map write = ([input.1, input.2.value].map number).map write from rfl,
      pairRows_ink]
    simp only [Joint.display, InkRound.displayRound, InkRound.roundColumns, fst_cell, snd_cell, any_cell,
      length_max, endMark, Nat.add_zero]
    repeat' split
    all_goals first | rfl | omega | (simp_all; done) | (exfalso; simp_all; omega)
  displays _ := pairRows_displays (by decide) _ _

/-- Shared preparation for sheets that build their own cells: the lengths and digits of listed numbers. -/
theorem size_numbers (numbers : List Nat) (value : Nat) :
    size (sizes ((numbers.map number).map write)) value = (numbers[value]?.map InkMultiply.width).getD 0 := by
  cases found : numbers[value]? with
  | none => simp [size, sizes, found]
  | some n => simp [size, sizes, found, write, decimal_length]

def Questions.reduceFraction : Asked .reduceFraction where
  layout := {
    cell := fun measured site =>
      let length := max (size measured 0) (size measured 1) + 1
      if site.1 < 0 then .mark none else
      if site.2 = -2 then inRow 0 length site.1 else
      if site.2 = 0 then inRow 1 length site.1 else .mark none
    cursor := fun _ => (0, 0) }
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    simp only [QuestionLayout.render, ask, fractionParts, size, sizes, write, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, decimal_length, Joint.display, InkReduction.fractionDisplay,
      spare_fst, spare_snd]
    repeat' split
    all_goals first
      | rfl
      | omega
      | (rw [shown_inRow (n := input.num) _ _ rfl]; simp_all; done)
      | (rw [shown_inRow (n := input.den) _ _ rfl]; simp_all; done)
  displays input := by
    refine displays_numbers (numbers := [input.num, input.den]) fun value n found place inside => ?_
    match value with
    | 0 =>
      cases found
      refine ⟨((place : Int), -2), some (digitGlyph 0), ?_⟩
      simp only [ask, fractionParts, size, sizes, write, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, decimal_length, ite_true, show ¬ (place : Int) < 0 by omega, ite_false]
      exact inRow_natCast (by omega)
    | 1 =>
      cases found
      refine ⟨((place : Int), 0), some (digitGlyph 0), ?_⟩
      simp only [ask, fractionParts, size, sizes, write, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, decimal_length, ite_true, show ¬ (place : Int) < 0 by omega, ite_false]
      exact inRow_natCast (by omega)
    | _ + 2 => simp at found

/-- A row whose highest digit comes first as the eye moves away from the margin. -/
theorem reversed_cell {Item : Type} (digits : List Item) (show' : Item → Glyph limits) (i : Nat) :
    digits.reverse[i]?.map show' = if i < digits.length then digits[digits.length - 1 - i]?.map show' else none := by
  by_cases inside : i < digits.length
  · rw [List.getElem?_reverse inside, ite_eq_left inside]
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right inside]; rfl

/-- The division sheets of the greatest common divisor and of the factor searches. The first number
runs leftward with a spare zero in front. The second stands below, under a row of zeros. -/
def divisionCell (length : Nat) (second : Int → Cell limits) (site : Site) : Cell limits :=
  if site.1 ≤ -2 ∧ site.2 = 0 then
    if (-site.1 - 2).toNat < length then digitCell 0 (length - 1 - (-site.1 - 2).toNat) else .mark none
  else if 0 ≤ site.1 then
    if site.2 = 0 then .mark (if site.1.toNat < length then some (digitGlyph 0) else none)
    else if site.2 = -2 then second site.1 else .mark none
  else .mark none

theorem divisionCell_shown {written : List (Words limits)} {a b : Nat} {second : Int → Cell limits}
    (first : written.getD 0 [] = [decimal a])
    (lower : ∀ x : Int, 0 ≤ x → (second x).shown written =
      if x.toNat < max (InkMultiply.width a) (InkMultiply.width b) + 1 then
        some (digitGlyph (InkMultiply.digitAt b x.toNat)) else none) (x y : Int) :
    (divisionCell (max (InkMultiply.width a) (InkMultiply.width b) + 1) second (x, y)).shown written =
      (InkGcd.displayOperands a b).ink (x, y) := by
  simp only [divisionCell, InkGcd.displayOperands, reversed_cell, List.length_map, List.length_append,
    List.length_singleton, length_max, List.getElem?_map, Option.map_map, spare_fst, spare_snd, spare_any]
  repeat' split
  all_goals first
    | rfl
    | omega
    | exact shown_digit written 0 a _ first
    | (rw [lower _ (by assumption)]; simp_all; done)
    | (simp_all; done)

theorem divisionCell_first {length place : Nat} {second : Int → Cell limits} (inside : place < length) :
    divisionCell length second (-((length - 1 - place : Nat) : Int) - 2, 0) = digitCell 0 place := by
  simp only [divisionCell]
  rw [ite_eq_left ⟨by omega, trivial⟩, ite_eq_left (by omega)]
  congr 1
  omega

theorem divisionCell_second {length place : Nat} {second : Int → Cell limits} :
    divisionCell length second ((place : Int), -2) = second place := by
  simp [divisionCell]

def divisionPair (extra : Nat → Nat → Nat) : QuestionLayout limits where
  cell measured := divisionCell (extra (size measured 0) (size measured 1))
    (inRow 1 (extra (size measured 0) (size measured 1)))
  cursor _ := (0, 0)

def spareLength (a b : Nat) : Nat := max a b + 1

theorem size_pair (a b : Nat) : size (sizes (([a, b].map number).map write)) 0 = InkMultiply.width a ∧
    size (sizes (([a, b].map number).map write)) 1 = InkMultiply.width b :=
  ⟨size_numbers [a, b] 0, size_numbers [a, b] 1⟩

theorem divisionPair_displays (a b : Nat) : Displays
    (fun site cell => (divisionPair spareLength).cell (sizes (([a, b].map number).map write)) site = cell)
    (([a, b].map number).map write) := by
  refine displays_numbers fun value n found place inside => ?_
  match value with
  | 0 =>
    cases found
    refine ⟨(-((max (InkMultiply.width a) (InkMultiply.width b) + 1 - 1 - place : Nat) : Int) - 2, 0),
      some (digitGlyph 0), ?_⟩
    simp only [divisionPair, (size_pair _ _).1, (size_pair _ _).2, spareLength]
    exact divisionCell_first (by omega)
  | 1 =>
    cases found
    refine ⟨((place : Int), -2), some (digitGlyph 0), ?_⟩
    simp only [divisionPair, (size_pair _ _).1, (size_pair _ _).2, spareLength]
    exact divisionCell_second.trans (inRow_natCast (by omega))
  | _ + 2 => simp at found

def Questions.gcd : Asked .gcd where
  layout := divisionPair spareLength
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    simp only [QuestionLayout.render, divisionPair, ask, spareLength]
    rw [show ([number input.1.val, number input.2.val]).map write =
      (([input.1.val, input.2.val].map number).map write) from rfl, (size_pair _ _).1, (size_pair _ _).2]
    refine divisionCell_shown rfl (fun x positive => ?_) x y
    rw [shown_inRow (n := input.2.val) _ _ rfl, ite_eq_right (by omega)]
  displays _ := divisionPair_displays _ _

/-- The factor sheets print one number and start the search at a fixed trial divisor. -/
def trialLayout (start : Nat) : QuestionLayout limits where
  cell measured := divisionCell (size measured 0 + 1)
    (fun x => .mark (if x.toNat < size measured 0 + 1 then some (digitGlyph (InkMultiply.digitAt start x.toNat)) else none))
  cursor _ := (0, 0)

theorem size_one (n : Nat) : size (sizes (([n].map number).map write)) 0 = InkMultiply.width n :=
  size_numbers [n] 0

theorem trialLayout_prints (start n : Nat) (small : start < 10) :
    (trialLayout start).render (([n].map number).map write) = InkGcd.displayOperands n start := by
  refine board_eq (fun x y => ?_) rfl
  have one := width_small small
  have positive := InkMultiply.width_pos n
  have length : max (InkMultiply.width n) (InkMultiply.width start) = InkMultiply.width n := by omega
  simp only [QuestionLayout.render, trialLayout, size_one]
  rw [← length]
  exact divisionCell_shown rfl (fun _ _ => rfl) x y

theorem trialLayout_displays (start n : Nat) : Displays
    (fun site cell => (trialLayout start).cell (sizes (([n].map number).map write)) site = cell)
    (([n].map number).map write) := by
  refine displays_numbers fun value m found place inside => ?_
  match value with
  | 0 =>
    cases found
    refine ⟨(-((InkMultiply.width n + 1 - 1 - place : Nat) : Int) - 2, 0), some (digitGlyph 0), ?_⟩
    simp only [trialLayout, size_one]
    exact divisionCell_first (by omega)
  | _ + 1 => simp at found

def Questions.factors : Asked .factors where
  layout := trialLayout 1
  prints input := trialLayout_prints 1 _ (by decide)
  displays _ := trialLayout_displays 1 _

def Questions.isPrime : Asked .isPrime where
  layout := trialLayout 2
  prints input := trialLayout_prints 2 _ (by decide)
  displays _ := trialLayout_displays 2 _

/-- The long division sheet. The dividend runs leftward without a spare zero. -/
def longDivisionLayout : QuestionLayout limits where
  cell measured site :=
    let length := max (size measured 0) (size measured 1) + 1
    if site.1 ≤ -2 ∧ site.2 = 0 then
      if (-site.1 - 2).toNat < size measured 0 then digitCell 0 (size measured 0 - 1 - (-site.1 - 2).toNat)
      else .mark none
    else if 0 ≤ site.1 then
      if site.2 = 0 then .mark (if site.1.toNat < length then some (digitGlyph 0) else none)
      else if site.2 = -2 then inRow 1 length site.1 else .mark none
    else .mark none
  cursor _ := (0, 0)

theorem divisor_cell (input : DivmodInput) (i : Nat) :
    (InkDivide.initialColumns input)[i]?.map (digitGlyph ∘ Prod.snd) =
      if i < max (InkMultiply.width input.1) (InkMultiply.width input.2.val) + 1 then
        some (digitGlyph (InkMultiply.digitAt input.2.val i)) else none := by
  have dividend : (InkDivide.dividendDigits input).length = InkMultiply.width input.1 := by
    simp [InkDivide.dividendDigits, InkMultiply.width]
  have zero : InkMultiply.width 0 = 1 := width_small (by decide)
  have positive := InkMultiply.width_pos input.2.val
  have count : (decimalColumns 0 input.2.val).length = InkMultiply.width input.2.val := by
    rw [length_max]; omega
  simp only [InkDivide.initialColumns, dividend, List.length_map, count, List.getElem?_map, Option.map_map]
  by_cases digit : i < InkMultiply.width input.2.val
  · rw [List.getElem?_append_left (by simpa [count] using digit), List.getElem?_map,
      columns_length _ _ i (by omega)]
    rw [ite_eq_left (by omega)]; rfl
  · rw [List.getElem?_append_right (by simpa [count] using Nat.le_of_not_lt digit), beyond _ i (by omega),
      List.getElem?_replicate]
    simp only [List.length_map, count]
    by_cases inside : i < max (InkMultiply.width input.1) (InkMultiply.width input.2.val) + 1
    · rw [ite_eq_left (by omega), ite_eq_left inside]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right inside]; rfl

theorem zero_cell (input : DivmodInput) (i : Nat) :
    (InkDivide.initialColumns input)[i]?.map (digitGlyph ∘ Prod.fst) =
      if i < max (InkMultiply.width input.1) (InkMultiply.width input.2.val) + 1 then
        some (digitGlyph 0) else none := by
  have same := divisor_cell input i
  have first : ∀ pair ∈ InkDivide.initialColumns input, pair.1 = 0 := by
    intro pair member
    simp only [InkDivide.initialColumns, List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    rfl
  cases found : (InkDivide.initialColumns input)[i]? with
  | none =>
    rw [found] at same
    split at same
    · cases same
    · next outside => rw [ite_eq_right outside]; rfl
  | some pair =>
    rw [found] at same
    split at same
    · next inside =>
      rw [ite_eq_left inside]
      simp [first pair (List.mem_of_getElem? found)]
    · cases same

theorem dividend_cell (input : DivmodInput) (i : Nat) :
    (InkDivide.dividendDigits input)[i]?.map digitGlyph =
      if i < InkMultiply.width input.1 then
        some (digitGlyph (InkMultiply.digitAt input.1 (InkMultiply.width input.1 - 1 - i))) else none := by
  unfold InkDivide.dividendDigits
  rw [reversed_cell, List.length_map, show (decimalColumns input.1 0).length = InkMultiply.width input.1 from rfl]
  by_cases inside : i < InkMultiply.width input.1
  · rw [ite_eq_left inside, ite_eq_left inside, List.getElem?_map,
      columns_length _ _ _ (show _ < InkMultiply.width input.1 by omega)]
    rfl
  · rw [ite_eq_right inside, ite_eq_right inside]

theorem longDivision_prints (input : DivmodInput) :
    longDivisionLayout.render (([input.1, input.2.val].map number).map write) = InkDivide.display input := by
  refine board_eq (fun x y => ?_) rfl
  simp only [QuestionLayout.render, longDivisionLayout, (size_pair _ _).1, (size_pair _ _).2,
    InkDivide.display, dividend_cell, divisor_cell, zero_cell]
  repeat' split
  all_goals first
    | rfl
    | omega
    | exact shown_digit _ 0 input.1 _ rfl
    | (rw [shown_inRow (n := input.2.val) _ _ rfl]; simp_all; done)
    | (rw [shown_inRow (n := input.2.val) _ _ rfl, ite_eq_right (by omega), ite_eq_left (by omega)]; done)
    | (rw [shown_inRow (n := input.2.val) _ _ rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; done)

theorem longDivision_displays (a b : Nat) : Displays
    (fun site cell => longDivisionLayout.cell (sizes (([a, b].map number).map write)) site = cell)
    (([a, b].map number).map write) := by
  refine displays_numbers fun value n found place inside => ?_
  match value with
  | 0 =>
    cases found
    refine ⟨(-((InkMultiply.width a - 1 - place : Nat) : Int) - 2, 0), some (digitGlyph 0), ?_⟩
    simp only [longDivisionLayout, (size_pair _ _).1]
    rw [ite_eq_left ⟨by omega, trivial⟩, ite_eq_left (by omega)]
    refine congrArg (digitCell 0) ?_
    omega
  | 1 =>
    cases found
    refine ⟨((place : Int), -2), some (digitGlyph 0), ?_⟩
    simp only [longDivisionLayout, (size_pair _ _).1, (size_pair _ _).2]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left trivial]
    exact inRow_natCast (by omega)
  | _ + 2 => simp at found

def Questions.divmod : Asked .divmod where
  layout := longDivisionLayout
  prints input := longDivision_prints input
  displays _ := longDivision_displays _ _

def Questions.improperToMixed : Asked .improperToMixed where
  layout := longDivisionLayout
  prints input := longDivision_prints (InkDivide.asDivisionInput input)
  displays _ := longDivision_displays _ _

/-- The long multiplication sheet. The first number lies along the bottom row, the second runs up the
margin, and a running total starts above the first. -/
def multiplicationCell (width bands : Nat) (along total up : Nat → Cell limits) (site : Site) : Cell limits :=
  if site.2 = -4 ∧ 0 ≤ site.1 ∧ site.1 % 2 = 0 ∧ site.1 < 2 * (width : Int) then along (site.1/2).toNat
  else if site.2 = -3 ∧ 0 ≤ site.1 ∧ site.1 % 2 = 0 ∧ site.1 < 2 * (width : Int) then total (site.1/2).toNat
  else if site.1 = 0 ∧ 0 ≤ site.2+4 ∧ site.2+4 ≤ InkMultiply.height bands ∧ (site.2+4)%7 = 0 then
    .mark (some (digitGlyph 0))
  else if site.1 = 0 ∧ 0 ≤ site.2+2 ∧ site.2+2 < InkMultiply.height bands ∧ (site.2+2)%7 = 0 then
    .mark (some (digitGlyph 0))
  else if site.1 = 0 ∧ 0 ≤ site.2 ∧ site.2 < InkMultiply.height bands ∧ site.2%7 = 0 then up (site.2/7).toNat
  else .mark none

theorem multiplicationCell_shown {written : List (Words limits)} {width bands a b initial : Nat}
    {along total up : Nat → Cell limits}
    (first : ∀ i, (along i).shown written = some (digitGlyph (InkMultiply.digitAt a i)))
    (middle : ∀ i, (total i).shown written = some (digitGlyph (InkMultiply.digitAt initial i)))
    (last : ∀ i, (up i).shown written = some (digitGlyph (InkMultiply.digitAt b i))) (x y : Int) :
    (multiplicationCell width bands along total up (x, y)).shown written =
      (InkMultiply.displayOperands a b initial width bands).ink (x, y) := by
  simp only [multiplicationCell, InkMultiply.displayOperands]
  repeat' split
  all_goals first | exact first _ | exact middle _ | exact last _ | rfl

theorem multiplicationCell_along {width bands place : Nat} {along total up : Nat → Cell limits}
    (inside : place < width) :
    multiplicationCell width bands along total up (2 * (place : Int), -4) = along place := by
  simp only [multiplicationCell]
  rw [ite_eq_left ⟨trivial, by omega, by omega, by omega⟩, show (2 * (place : Int) / 2).toNat = place by omega]

theorem multiplicationCell_total {width bands place : Nat} {along total up : Nat → Cell limits}
    (inside : place < width) :
    multiplicationCell width bands along total up (2 * (place : Int), -3) = total place := by
  simp only [multiplicationCell]
  rw [ite_eq_right (by omega), ite_eq_left ⟨trivial, by omega, by omega, by omega⟩,
    show (2 * (place : Int) / 2).toNat = place by omega]

theorem multiplicationCell_up {width bands place : Nat} {along total up : Nat → Cell limits}
    (inside : place < bands) :
    multiplicationCell width bands along total up (0, 7 * (place : Int)) = up place := by
  simp only [multiplicationCell, InkMultiply.height]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨trivial, by omega, by omega, by omega⟩, show (7 * (place : Int) / 7).toNat = place by omega]

theorem digit_shown {written : List (Words limits)} {value n : Nat} (spelled : written.getD value [] = [decimal n])
    (i : Nat) : (digitCell value i).shown written = some (digitGlyph (InkMultiply.digitAt n i)) :=
  shown_digit written value n i spelled

theorem zero_digit (i : Nat) : InkMultiply.digitAt 0 i = 0 := by
  simp [InkMultiply.digitAt, units]

def Questions.multiply : Asked .multiply where
  layout := {
    cell := fun measured => multiplicationCell (size measured 0 + size measured 1) (size measured 1)
      (digitCell 0) (fun _ => .mark (some (digitGlyph 0))) (digitCell 1)
    cursor := fun _ => (0, 0) }
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    have sized := size_pair input.1 input.2
    simp only [List.map_cons, List.map_nil] at sized
    simp only [QuestionLayout.render, ask, List.map_cons, List.map_nil, sized.1, sized.2]
    exact multiplicationCell_shown (digit_shown rfl) (fun i => by rw [zero_digit]; rfl) (digit_shown rfl) x y
  displays input := by
    refine displays_numbers (numbers := [input.1, input.2]) fun value n found place inside => ?_
    have sized := size_pair input.1 input.2
    simp only [List.map_cons, List.map_nil] at sized
    match value with
    | 0 =>
      cases found
      refine ⟨(2 * (place : Int), -4), some (digitGlyph 0), ?_⟩
      simp only [ask, List.map_cons, List.map_nil, sized.1, sized.2]
      exact multiplicationCell_along (by omega)
    | 1 =>
      cases found
      refine ⟨(0, 7 * (place : Int)), some (digitGlyph 0), ?_⟩
      simp only [ask, List.map_cons, List.map_nil, sized.1, sized.2]
      exact multiplicationCell_up (by omega)
    | _ + 2 => simp at found

theorem width_mono {a b : Nat} (less : a ≤ b) : InkMultiply.width a ≤ InkMultiply.width b :=
  width_le (InkMultiply.width_pos b) (Nat.lt_of_le_of_lt less (InkMultiply.width_bound b))

theorem size_three (a b c : Nat) : size (sizes (([a, b, c].map number).map write)) 0 = InkMultiply.width a ∧
    size (sizes (([a, b, c].map number).map write)) 1 = InkMultiply.width b ∧
    size (sizes (([a, b, c].map number).map write)) 2 = InkMultiply.width c :=
  ⟨size_numbers [a, b, c] 0, size_numbers [a, b, c] 1, size_numbers [a, b, c] 2⟩

def Questions.mixedToImproper : Asked .mixedToImproper where
  layout := {
    cell := fun measured => multiplicationCell (size measured 0 + size measured 2) (size measured 2)
      (digitCell 0) (digitCell 1) (digitCell 2)
    cursor := fun _ => (0, 0) }
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    have sized := size_three input.whole input.rem input.den
    simp only [List.map_cons, List.map_nil] at sized
    simp only [QuestionLayout.render, ask, List.map_cons, List.map_nil, sized.1, sized.2.2]
    exact multiplicationCell_shown (digit_shown rfl) (digit_shown rfl) (digit_shown rfl) x y
  displays input := by
    refine displays_numbers (numbers := [input.whole, input.rem, input.den]) fun value n found place inside => ?_
    have sized := size_three input.whole input.rem input.den
    simp only [List.map_cons, List.map_nil] at sized
    have smaller := width_mono (Nat.le_of_lt input.rem_lt)
    match value with
    | 0 =>
      cases found
      refine ⟨(2 * (place : Int), -4), some (digitGlyph 0), ?_⟩
      simp only [ask, List.map_cons, List.map_nil, sized.1, sized.2.2]
      exact multiplicationCell_along (by omega)
    | 1 =>
      cases found
      refine ⟨(2 * (place : Int), -3), some (digitGlyph 0), ?_⟩
      simp only [ask, List.map_cons, List.map_nil, sized.1, sized.2.2]
      exact multiplicationCell_total (by omega)
    | 2 =>
      cases found
      refine ⟨(0, 7 * (place : Int)), some (digitGlyph 0), ?_⟩
      simp only [ask, List.map_cons, List.map_nil, sized.1, sized.2.2]
      exact multiplicationCell_up (by omega)
    | _ + 3 => simp at found

theorem size_four (a b c d : Nat) :
    size (sizes (([a, b, c, d].map number).map write)) 0 = InkMultiply.width a ∧
    size (sizes (([a, b, c, d].map number).map write)) 1 = InkMultiply.width b ∧
    size (sizes (([a, b, c, d].map number).map write)) 2 = InkMultiply.width c ∧
    size (sizes (([a, b, c, d].map number).map write)) 3 = InkMultiply.width d :=
  ⟨size_numbers [a, b, c, d] 0, size_numbers [a, b, c, d] 1, size_numbers [a, b, c, d] 2,
    size_numbers [a, b, c, d] 3⟩

/-- The sheet that compares two fractions. Each has its own track of columns, with the numerator along
the bottom and the denominator up the margin. -/
def fractionCell (columns bands : Nat) (site : Site) : Cell limits :=
  let top := 7 * (bands : Int)
  let right := site.1%4 = 2
  let margin := site.1 = 0 ∨ site.1 = 2
  let digitColumn := 0 ≤ site.1 ∧ site.1 < 4*(columns : Int) ∧ (site.1%4 = 0 ∨ right)
  if site.2 = -4 ∧ digitColumn then digitCell (if right then 2 else 0) (site.1/4).toNat
  else if site.2 = -3 ∧ digitColumn then .mark (some (digitGlyph 0))
  else if margin ∧ 0 ≤ site.2+4 ∧ site.2+4 ≤ top ∧ (site.2+4)%7 = 0 then .mark (some (digitGlyph 0))
  else if margin ∧ 0 ≤ site.2+2 ∧ site.2+2 < top ∧ (site.2+2)%7 = 0 then .mark (some (digitGlyph 0))
  else if margin ∧ 0 ≤ site.2 ∧ site.2 < top ∧ site.2%7 = 0 then
    digitCell (if right then 3 else 1) (site.2/7).toNat
  else if site.1 = 0 ∧ site.2 = top - 2 then .mark (some (glyph (by decide) (1 : InkFractionOrder.OrderMark)))
  else .mark none

theorem fractionCell_shown {written : List (Words limits)} (input : FractionForm × FractionForm)
    (spelled : ∀ value n, [input.1.num, input.1.den, input.2.num, input.2.den][value]? = some n →
      written.getD value [] = [decimal n]) (x y : Int) :
    (fractionCell (InkFractionCompare.columns input) (InkFractionCompare.bands input) (x, y)).shown written =
      InkFractionCompare.displayCell input x y := by
  have first := digit_shown (spelled 0 _ rfl)
  have second := digit_shown (spelled 1 _ rfl)
  have third := digit_shown (spelled 2 _ rfl)
  have fourth := digit_shown (spelled 3 _ rfl)
  simp only [fractionCell, InkFractionCompare.displayCell]
  by_cases right : x%4 = 2 <;> simp only [right, ite_true, ite_false]
  all_goals repeat' split
  all_goals first | exact first _ | exact second _ | exact third _ | exact fourth _ | rfl

theorem fractionCell_num {columns bands place : Nat} (inside : place < columns) :
    fractionCell columns bands (4 * (place : Int), -4) = digitCell 0 place ∧
    fractionCell columns bands (4 * (place : Int) + 2, -4) = digitCell 2 place := by
  simp only [fractionCell]
  constructor
  · rw [ite_eq_left ⟨trivial, by omega, by omega, by omega⟩, ite_eq_right (by omega),
      show (4 * (place : Int) / 4).toNat = place by omega]
  · rw [ite_eq_left ⟨trivial, by omega, by omega, by omega⟩, ite_eq_left (by omega),
      show ((4 * (place : Int) + 2) / 4).toNat = place by omega]

theorem fractionCell_den {columns bands place : Nat} (inside : place < bands) :
    fractionCell columns bands (0, 7 * (place : Int)) = digitCell 1 place ∧
    fractionCell columns bands (2, 7 * (place : Int)) = digitCell 3 place := by
  simp only [fractionCell]
  constructor <;>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨by decide, by omega, by omega, by omega⟩, show (7 * (place : Int) / 7).toNat = place by omega]
  · rfl
  · rfl

def columnsOf (measured : Sizes) : Nat :=
  max (size measured 0) (size measured 2) + max (size measured 1) (size measured 3)
def bandsOf (measured : Sizes) : Nat := max (size measured 1) (size measured 3)

theorem fraction_sizes (input : FractionForm × FractionForm) :
    columnsOf (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) = InkFractionCompare.columns input ∧
    bandsOf (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) = InkFractionCompare.bands input := by
  have sized := size_four input.1.num input.1.den input.2.num input.2.den
  change size (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) 0 = _ ∧
    size (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) 1 = _ ∧
    size (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) 2 = _ ∧
    size (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) 3 = _ at sized
  simp only [columnsOf, bandsOf, sized.1, sized.2.1, sized.2.2.1, sized.2.2.2]
  exact ⟨rfl, rfl⟩

theorem fraction_spelled (input : FractionForm × FractionForm) (value n : Nat)
    (found : [input.1.num, input.1.den, input.2.num, input.2.den][value]? = some n) :
    ((fractionParts input.1 ++ fractionParts input.2).map write).getD value [] = [decimal n] := by
  match value with
  | 0 | 1 | 2 | 3 => cases found; rfl
  | _ + 4 => simp at found

/-- The digits of both fractions have cells in any sheet that contains the two tracks. -/
theorem fraction_displays {holds : Site → Cell limits → Prop} (input : FractionForm × FractionForm) (rise : Int)
    (contains : ∀ x y, x ≤ 4 * (InkFractionCompare.columns input : Int) → ∀ value place,
      fractionCell (InkFractionCompare.columns input) (InkFractionCompare.bands input) (x, y) = digitCell value place →
        holds (x, y + rise) (digitCell value place)) :
    Displays holds ((fractionParts input.1 ++ fractionParts input.2).map write) := by
  refine displays_numbers (numbers := [input.1.num, input.1.den, input.2.num, input.2.den])
    fun value n found place inside => ?_
  have some_columns := InkMultiply.width_pos input.1.den
  match value with
  | 0 =>
    cases found
    have less : place < InkFractionCompare.columns input := by unfold InkFractionCompare.columns; omega
    exact ⟨_, _, contains _ _ (by omega) _ _ (fractionCell_num less).1⟩
  | 1 =>
    cases found
    have less : place < InkFractionCompare.bands input := by unfold InkFractionCompare.bands; omega
    exact ⟨_, _, contains _ _ (by omega) _ _ (fractionCell_den less).1⟩
  | 2 =>
    cases found
    have less : place < InkFractionCompare.columns input := by unfold InkFractionCompare.columns; omega
    exact ⟨_, _, contains _ _ (by omega) _ _ (fractionCell_num less).2⟩
  | 3 =>
    cases found
    have less : place < InkFractionCompare.bands input := by unfold InkFractionCompare.bands; omega
    exact ⟨_, _, contains _ _ (by unfold InkFractionCompare.columns; omega) _ _ (fractionCell_den less).2⟩
  | _ + 4 => simp at found

def Questions.compareFraction : Asked .compareFraction where
  layout := ⟨fun measured => fractionCell (columnsOf measured) (bandsOf measured), fun _ => (0, 0)⟩
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    simp only [QuestionLayout.render, ask, (fraction_sizes input).1, (fraction_sizes input).2]
    exact fractionCell_shown input (fraction_spelled input) x y
  displays input := by
    refine fraction_displays input 0 fun x y _ value place same => ?_
    simp only [ask, (fraction_sizes input).1, (fraction_sizes input).2, Int.add_zero]
    exact same

/-- Add guides to a sheet wherever it would otherwise be blank. -/
def guided (guide : Option (Glyph limits)) : Cell limits → Cell limits
  | .mark content => .mark (content.or guide)
  | cell => cell

theorem guided_shown {written : List (Words limits)} (guide : Option (Glyph limits)) (cell : Cell limits)
    (filled : ∀ value word place filler, cell = .glyph value word place filler → filler ≠ none) :
    (guided guide cell).shown written = (cell.shown written).or guide := by
  cases cell with
  | mark => rfl
  | glyph value word place filler =>
    cases filler with
    | none => exact absurd rfl (filled _ _ _ _ rfl)
    | some filler =>
      simp only [guided, Cell.shown]
      cases glyphAt written value word place <;> rfl

theorem fractionCell_filled (columns bands : Nat) (site : Site) (value word place : Nat)
    (filler : Option (Glyph limits)) (same : fractionCell columns bands site = .glyph value word place filler) :
    filler ≠ none := by
  simp only [fractionCell, digitCell] at same
  repeat' split at same
  all_goals first | (cases same; done) | (cases same; simp)

/-- The sheet for adding and subtracting fractions: the two tracks, guide rails, and a second panel
that starts out empty apart from zeros. -/
def panelLayout : QuestionLayout limits where
  cell measured site :=
    let columns := columnsOf measured
    let bands := bandsOf measured
    let width := max (columns + 1) (2 * bands)
    let panel := 4 * (width : Int) + 10
    let origin := InkFractionArithmetic.origin
    let top := origin + InkMultiply.height bands
    let rails := InkFractionArithmetic.worksheetRails top panel site.1 site.2
    if site.1 ≥ panel then
      if (site.1 = panel ∧ origin ≤ site.2 ∧ site.2 < top ∧ (site.2-origin)%7 = 0) ∨
          (site.2 = origin-4 ∧ site.1-panel < 2*(bands : Int)) then .mark none
      else .mark (((InkTranslate.translate panel origin (InkMultiply.displayOperands 0 0 0 width bands)).ink site).or rails)
    else guided rails (fractionCell columns bands (site.1, site.2 - origin))
  cursor _ := (0, InkFractionArithmetic.origin)

theorem panelLayout_prints (input : FractionForm × FractionForm) :
    panelLayout.render ((fractionParts input.1 ++ fractionParts input.2).map write) =
      InkFractionArithmetic.display input := by
  refine board_eq (fun x y => ?_) rfl
  simp only [QuestionLayout.render, panelLayout, (fraction_sizes input).1, (fraction_sizes input).2,
    InkFractionArithmetic.display, InkFractionArithmetic.panelX, InkFractionArithmetic.panelWidth]
  split
  · next east =>
    refine Eq.trans ?_ (ite_eq_left east).symm
    split
    · next empty => exact (ite_eq_left empty).symm
    · next used => exact (ite_eq_right used).symm
  · next west =>
    refine Eq.trans ?_ (ite_eq_right west).symm
    rw [guided_shown _ _ (fractionCell_filled _ _ _), fractionCell_shown input (fraction_spelled input)]
    simp only [InkTranslate.translate, InkFractionCompare.display, Int.sub_zero]

theorem panelLayout_displays (input : FractionForm × FractionForm) : Displays
    (fun site cell => panelLayout.cell (sizes ((fractionParts input.1 ++ fractionParts input.2).map write)) site = cell)
    ((fractionParts input.1 ++ fractionParts input.2).map write) := by
  refine fraction_displays input InkFractionArithmetic.origin fun x y west value place same => ?_
  simp only [panelLayout, (fraction_sizes input).1, (fraction_sizes input).2]
  rw [ite_eq_right (by omega), Int.add_sub_cancel, same]
  rfl

def Questions.addFraction : Asked .addFraction where
  layout := panelLayout
  prints input := panelLayout_prints input
  displays input := panelLayout_displays input

def Questions.subtractFraction : Asked .subtractFraction where
  layout := panelLayout
  prints input := panelLayout_prints input.val
  displays input := panelLayout_displays input.val

theorem multiplicationCell_filled (width bands : Nat) (site : Site) (value word place : Nat)
    (filler : Option (Glyph limits))
    (same : multiplicationCell width bands (digitCell 0) (fun _ => .mark (some (digitGlyph 0))) (digitCell 2) site =
      .glyph value word place filler) : filler ≠ none := by
  simp only [multiplicationCell, digitCell] at same
  repeat' split at same
  all_goals first | (cases same; done) | (cases same; simp)

/-- The sheet for a fraction times a whole number. The denominator waits above the multiplication. -/
def Questions.multiplyFractionWhole : Asked .multiplyFractionWhole where
  layout := {
    cell := fun measured site =>
      let width := size measured 0 + size measured 2 + size measured 1
      let bands := size measured 2
      let top := InkFractionArithmetic.origin + InkMultiply.height bands
      if site.2 = top + 3 ∧ 0 ≤ site.1 ∧ site.1 < 4*(width : Int) ∧ site.1%4 = 0 then
        digitCell 1 (site.1/4).toNat
      else guided (InkFractionArithmetic.worksheetRails top 0 site.1 site.2)
        (multiplicationCell width bands (digitCell 0) (fun _ => .mark (some (digitGlyph 0))) (digitCell 2)
          (site.1, site.2 - InkFractionArithmetic.origin))
    cursor := fun _ => (0, InkFractionArithmetic.origin) }
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    have sized := size_three input.1.num input.1.den input.2
    simp only [List.map_cons, List.map_nil] at sized
    simp only [QuestionLayout.render, ask, fractionParts, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, sized.1, sized.2.1, sized.2.2, Joint.display, InkFractionArithmetic.wholeDisplay]
    split
    · exact digit_shown rfl _
    · rw [guided_shown _ _ (multiplicationCell_filled _ _ _),
        multiplicationCell_shown (a := input.1.num) (b := input.2) (initial := 0) (digit_shown rfl)
          (fun i => by rw [zero_digit]; rfl) (digit_shown rfl)]
      simp only [InkTranslate.translate, Int.sub_zero]
  displays input := by
    refine displays_numbers (numbers := [input.1.num, input.1.den, input.2]) fun value n found place inside => ?_
    have sized := size_three input.1.num input.1.den input.2
    simp only [List.map_cons, List.map_nil] at sized
    simp only [ask, fractionParts, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      sized.1, sized.2.1, sized.2.2, InkMultiply.height]
    match value with
    | 0 =>
      cases found
      refine ⟨(2 * (place : Int), -4 + InkFractionArithmetic.origin), some (digitGlyph 0), ?_⟩
      rw [ite_eq_right (by omega), Int.add_sub_cancel, multiplicationCell_along (by omega)]
      rfl
    | 1 =>
      cases found
      refine ⟨(4 * (place : Int), InkFractionArithmetic.origin + 7 * (InkMultiply.width input.2 : Int) + 3),
        some (digitGlyph 0), ?_⟩
      rw [ite_eq_left ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
        show (4 * (place : Int) / 4).toNat = place by omega]
      rfl
    | 2 =>
      cases found
      refine ⟨(0, 7 * (place : Int) + InkFractionArithmetic.origin), some (digitGlyph 0), ?_⟩
      rw [ite_eq_right (by omega), Int.add_sub_cancel, multiplicationCell_up (by omega)]
      rfl
    | _ + 3 => simp at found

/-- The digits of any listed values have cells once each value's words have them. -/
theorem displays_each {holds : Site → Cell limits → Prop} {values : List (Sigma Value)}
    (each : ∀ index value, values[index]? = some value → ∀ word place,
      (((write value).getD word [])[place]?).isSome → ∃ site filler, holds site (.glyph index word place filler)) :
    Displays holds (values.map write) := by
  intro index word place present
  cases found : values[index]? with
  | none => simp [glyphAt, found] at present
  | some value => exact each index value found word place (by simpa [glyphAt, found] using present)

theorem number_place {n word place : Nat} (present : (((write (number n)).getD word [])[place]?).isSome) :
    word = 0 ∧ place < InkMultiply.width n := by
  match word with
  | 0 => exact ⟨rfl, by simpa [write, decimal_length] using present⟩
  | _ + 1 => simp [write] at present

theorem places_place {value : Value .places} {word place : Nat}
    (present : (((write ⟨.places, value⟩).getD word [])[place]?).isSome) :
    word = 0 ∧ place < InkReduction.fractionalWidth value.1 := by
  match word with
  | 0 => exact ⟨rfl, by simpa [write, placeDigits] using present⟩
  | _ + 1 => simp [write] at present

theorem shown_place {written : List (Words limits)} {index place : Nat} {value : Value .places}
    (spelled : written.getD index [] = [placeDigits value]) (inside : place < InkReduction.fractionalWidth value.1) :
    (Cell.glyph index 0 place none : Cell limits).shown written =
      some (digitGlyph (InkMultiply.digitAt value.2.val place)) := by
  simp only [Cell.shown, glyphAt, spelled]
  simp [placeDigits, inside]

/-- The sheet that turns a decimal into a fraction. The digits after the point come first, and a row of
zeros elsewhere counts them. -/
def Questions.decimalToFraction : Asked .decimalToFraction where
  layout := {
    cell := fun measured site =>
      let places := size measured 1
      if site.2 = -2 ∧ 0 ≤ site.1 then
        if site.1.toNat < places then .glyph 1 0 site.1.toNat none
        else if site.1.toNat < places + size measured 0 + 1 then digitCell 0 (site.1.toNat - places)
        else .mark none
      else if site.2 = 6 ∧ -4 ≤ site.1 ∧ (site.1+4).toNat < places then .mark (some (digitGlyph 0))
      else .mark none
    cursor := fun _ => (0, 0) }
  prints input := by
    have first : size (sizes ((decimalParts input).map write)) 0 = InkMultiply.width input.whole := by
      simp [size, sizes, write, decimal_length]
    have second : size (sizes ((decimalParts input).map write)) 1 = InkReduction.fractionalWidth input.scale := by
      simp [size, sizes, write, placeDigits]
    refine board_eq (fun x y => ?_) rfl
    simp only [QuestionLayout.render, ask, first, second, Joint.display, InkReduction.decimalDisplay]
    split
    · unfold InkReduction.coefficientDigits
      simp only [List.append_assoc]
      by_cases after : x.toNat < InkReduction.fractionalWidth input.scale
      · rw [ite_eq_left after, List.getElem?_append_left (by simpa using after)]
        refine (shown_place (value := ⟨input.scale, input.fractional⟩) rfl after).trans ?_
        simp [after, InkMultiply.digitAt]
      · rw [ite_eq_right after, List.getElem?_append_right (by simpa using Nat.le_of_not_lt after)]
        simp only [List.length_map, List.length_range]
        have cells := spare_fst input.whole 0 (x.toNat - InkReduction.fractionalWidth input.scale)
        rw [← Option.map_map, ← List.getElem?_map, List.map_append, width_small (n := 0) (by decide)] at cells
        have positive := InkMultiply.width_pos input.whole
        rw [show ([(0, 0)] : Columns).map Prod.fst = [0] from rfl] at cells
        rw [cells]
        by_cases inside : x.toNat < InkReduction.fractionalWidth input.scale + InkMultiply.width input.whole + 1
        · rw [ite_eq_left inside, ite_eq_left (by omega)]
          exact shown_digit _ 0 input.whole _ rfl
        · rw [ite_eq_right inside, ite_eq_right (by omega)]; rfl
    · split <;> rfl
  displays input := by
    have first : size (sizes ((decimalParts input).map write)) 0 = InkMultiply.width input.whole := by
      simp [size, sizes, write, decimal_length]
    have second : size (sizes ((decimalParts input).map write)) 1 = InkReduction.fractionalWidth input.scale := by
      simp [size, sizes, write, placeDigits]
    refine displays_each fun index value found word place present => ?_
    simp only [ask, first, second]
    match index with
    | 0 =>
      cases found
      obtain ⟨rfl, inside⟩ := number_place present
      refine ⟨(((InkReduction.fractionalWidth input.scale + place : Nat) : Int), -2), some (digitGlyph 0), ?_⟩
      rw [ite_eq_left ⟨rfl, by dsimp only; omega⟩, ite_eq_right (by omega), ite_eq_left (by omega)]
      refine congrArg (digitCell 0) ?_
      omega
    | 1 =>
      cases found
      obtain ⟨rfl, inside⟩ := places_place present
      refine ⟨((place : Int), -2), none, ?_⟩
      rw [ite_eq_left ⟨rfl, by dsimp only; omega⟩, ite_eq_left (by simpa using inside)]
      rfl
    | _ + 2 => simp [decimalParts, ask] at found

theorem places_size (written : List (Words limits)) (index : Nat) (value : Value .places)
    (spelled : written.getD index [] = [placeDigits value]) :
    size (sizes written) index = InkReduction.fractionalWidth value.1 := by
  have : (sizes written).getD index [] = (written.getD index []).map List.length := by
    simp only [sizes, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases written[index]? <;> rfl
  rw [size, this, spelled]
  simp [placeDigits]

/-- One row of the decimal comparison. A sign stands in the hundredths column of a decimal that has
only tenths. -/
def decimalRow (whole places scale length i : Nat) : Cell limits :=
  match i with
  | 0 => if scale = 2 then .glyph places 0 0 none else .mark (some 10)
  | 1 => .glyph places 0 (scale - 1) none
  | i + 2 => if i < length then digitCell whole i else .mark none

theorem decimalRow_shown {written : List (Words limits)} (value : DecimalForm) (whole places length i : Nat)
    (first : written.getD whole [] = [decimal value.whole])
    (second : written.getD places [] = [placeDigits ⟨value.scale, value.fractional⟩])
    (digits : List Digit)
    (cells : ∀ i, digits[i]?.map digitGlyph =
      if i < length then some (digitGlyph (InkMultiply.digitAt value.whole i)) else none) :
    (decimalRow whole places (InkReduction.fractionalWidth value.scale) length i).shown written =
      (InkCompareDecimal.hundredths value :: InkCompareDecimal.tenths value ::
        digits.map InkCompareDecimal.printDigit)[i]?.map InkCompareDecimal.inkDigit := by
  match i with
  | 0 =>
    obtain ⟨number, scale, fractional⟩ := value
    cases scale with
    | tenths => rfl
    | hundredths => exact (shown_place second (by decide : 0 < 2)).trans (by simp [InkMultiply.digitAt]; rfl)
  | 1 =>
    obtain ⟨number, scale, fractional⟩ := value
    cases scale with
    | tenths => exact (shown_place second (by decide : 0 < 1)).trans (by simp [InkMultiply.digitAt]; rfl)
    | hundredths => exact (shown_place second (by decide : 1 < 2)).trans (by simp [InkMultiply.digitAt]; rfl)
  | i + 2 =>
    have cell := cells i
    simp only [decimalRow, List.getElem?_cons_succ, List.getElem?_map, Option.map_map]
    refine Eq.trans ?_ cell.symm
    split
    · exact digit_shown first i
    · rfl

/-- The sheet that compares two decimals. Whole parts line up, and so do tenths and hundredths. -/
def Questions.compareDecimal : Asked .compareDecimal where
  layout := {
    cell := fun measured site =>
      let length := max (size measured 0) (size measured 2)
      if site.1 < 0 then .mark none else
      if site.2 = -5 then decimalRow 0 1 (size measured 1) length site.1.toNat else
      if site.2 = -6 then decimalRow 2 3 (size measured 3) length site.1.toNat else
      if site.2 = -7 ∧ site.1 = 2 then .mark (some 19) else
      if site.2 = -8 ∧ site.1 = 2 then .mark (some 19) else
      if site.2 = 5 ∧ site.1.toNat = length + 2 then .mark (some 19) else .mark none
    cursor := fun _ => (0, -2) }
  prints input := by
    have one : size (sizes ((decimalParts input.1 ++ decimalParts input.2).map write)) 0 =
        InkMultiply.width input.1.whole := by simp [decimalParts, size, sizes, write, decimal_length]
    have two := places_size ((decimalParts input.1 ++ decimalParts input.2).map write) 1 _ rfl
    have three : size (sizes ((decimalParts input.1 ++ decimalParts input.2).map write)) 2 =
        InkMultiply.width input.2.whole := by simp [decimalParts, size, sizes, write, decimal_length]
    have four := places_size ((decimalParts input.1 ++ decimalParts input.2).map write) 3 _ rfl
    refine board_eq (fun x y => ?_) rfl
    simp only [QuestionLayout.render, ask, one, two, three, four, Joint.display, InkCompareDecimal.display,
      InkCompareDecimal.canvas, InkCompareDecimal.printed, List.length_cons, List.length_map, length_max]
    split
    · rfl
    split
    · refine (decimalRow_shown input.1 0 1 _ _ rfl rfl ((decimalColumns input.1.whole input.2.whole).map Prod.fst)
        (fun i => by rw [List.getElem?_map, Option.map_map]; exact fst_cell _ _ i)).trans ?_
      match x.toNat with
      | 0 | 1 => rfl
      | i + 2 => simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_map]; rfl
    split
    · refine (decimalRow_shown input.2 2 3 _ _ rfl rfl ((decimalColumns input.1.whole input.2.whole).map Prod.snd)
        (fun i => by rw [List.getElem?_map, Option.map_map]; exact snd_cell _ _ i)).trans ?_
      match x.toNat with
      | 0 | 1 => rfl
      | i + 2 => simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_map]; rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · simp [Cell.shown]
  displays input := by
    have one : size (sizes ((decimalParts input.1 ++ decimalParts input.2).map write)) 0 =
        InkMultiply.width input.1.whole := by simp [decimalParts, size, sizes, write, decimal_length]
    have two := places_size ((decimalParts input.1 ++ decimalParts input.2).map write) 1 _ rfl
    have three : size (sizes ((decimalParts input.1 ++ decimalParts input.2).map write)) 2 =
        InkMultiply.width input.2.whole := by simp [decimalParts, size, sizes, write, decimal_length]
    have four := places_size ((decimalParts input.1 ++ decimalParts input.2).map write) 3 _ rfl
    have digits (scale : DecimalScale) (whole places length place : Nat)
        (inside : place < InkReduction.fractionalWidth scale) :
        ∃ i, decimalRow whole places (InkReduction.fractionalWidth scale) length i = .glyph places 0 place none := by
      cases scale with
      | tenths => obtain rfl : place = 0 := by simp only [InkReduction.fractionalWidth] at inside; omega
                  exact ⟨1, rfl⟩
      | hundredths =>
        match place with
        | 0 => exact ⟨0, rfl⟩
        | 1 => exact ⟨1, rfl⟩
        | _ + 2 => simp only [InkReduction.fractionalWidth] at inside; omega
    refine displays_each fun index value found word place present => ?_
    simp only [ask, one, two, three, four]
    match index with
    | 0 =>
      cases found
      obtain ⟨rfl, inside⟩ := number_place present
      refine ⟨(((place + 2 : Nat) : Int), -5), some (digitGlyph 0), ?_⟩
      rw [ite_eq_right (by dsimp only; omega), ite_eq_left rfl, Int.toNat_natCast, decimalRow, ite_eq_left (by omega)]
      rfl
    | 1 =>
      cases found
      obtain ⟨rfl, inside⟩ := places_place present
      obtain ⟨i, same⟩ := digits input.1.scale 0 1
        (max (InkMultiply.width input.1.whole) (InkMultiply.width input.2.whole)) place inside
      refine ⟨((i : Int), -5), none, ?_⟩
      rw [ite_eq_right (by dsimp only; omega), ite_eq_left rfl, Int.toNat_natCast]
      exact same
    | 2 =>
      cases found
      obtain ⟨rfl, inside⟩ := number_place present
      refine ⟨(((place + 2 : Nat) : Int), -6), some (digitGlyph 0), ?_⟩
      rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by simp), ite_eq_left rfl, Int.toNat_natCast,
        decimalRow, ite_eq_left (by omega)]
      rfl
    | 3 =>
      cases found
      obtain ⟨rfl, inside⟩ := places_place present
      obtain ⟨i, same⟩ := digits input.2.scale 2 3
        (max (InkMultiply.width input.1.whole) (InkMultiply.width input.2.whole)) place inside
      refine ⟨((i : Int), -6), none, ?_⟩
      rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by simp), ite_eq_left rfl, Int.toNat_natCast]
      exact same
    | _ + 4 => simp [decimalParts, ask] at found

/-- The printed length of one token: its sign, and the digits of a literal. -/
theorem token_word (token : InkExpr.Token) :
    (tokenWord token)[0]? = some (InkExpr.tokenGlyph token) ∧
    (tokenWord token).length - 1 = (match token with
      | .literal n => InkMultiply.width n
      | .operator _ => 0) := by
  cases token with
  | literal n => exact ⟨rfl, by simp [tokenWord, decimal_length]⟩
  | operator kind => exact ⟨rfl, rfl⟩

theorem token_widths (tokens : List InkExpr.Token) :
    1 + (((tokens.map tokenWord).map List.length).map (· - 1)).sum = 1 + InkExpr.literalWidths tokens := by
  rw [InkExpr.literalWidths, List.map_map, List.map_map]
  exact congrArg (1 + List.sum ·) (List.map_congr_left fun token _ => (token_word token).2)

/-- One written expression: signs along a line, with the digits of each literal above its sign. -/
def expressionCell (lengths : List Nat) (site : Site) : Cell limits :=
  let width := 1 + (lengths.map (· - 1)).sum
  let k := (site.1 / InkExpr.pitch width).toNat
  let i := site.1 % InkExpr.pitch width
  if site.1 < 0 then .mark none else
  if site.2 = 0 then
    if i = 0 then
      if k = lengths.length then .mark (some 15) else
        if k < lengths.length then .glyph 0 k 0 none else .mark none
    else if k < lengths.length then .mark (some 16) else .mark none
  else if site.2 = 1 then
    if i = 0 ∧ k < lengths.length then .mark (some 17) else .mark none
  else if site.2 = 2 ∧ i < (width : Int) then
    if 1 < lengths.getD k 0 then .glyph 0 k (i.toNat + 1) (some (digitGlyph 0)) else .mark none
  else .mark none

theorem expression_glyph (tokens : List InkExpr.Token) (k place : Nat) :
    glyphAt [tokens.map tokenWord] 0 k place = tokens[k]?.bind fun token => (tokenWord token)[place]? := by
  simp only [glyphAt, List.getD_cons_zero]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tokens[k]? <;> rfl

theorem expressionCell_shown (tokens : List InkExpr.Token) (x y : Int) :
    (expressionCell ((tokens.map tokenWord).map List.length) (x, y)).shown [tokens.map tokenWord] =
      (InkExpr.displayTokens (1 + InkExpr.literalWidths tokens) tokens).ink (x, y) := by
  simp only [expressionCell, token_widths, InkExpr.displayTokens, List.length_map]
  split
  · rfl
  split
  · split
    · split
      · rfl
      · split
        · next inside =>
          simp only [Cell.shown, expression_glyph, List.getElem?_eq_getElem inside, Option.bind_some,
            (token_word _).1, Option.map_some]
          rfl
        · next past => rw [List.getElem?_eq_none (by omega)]; rfl
    · split <;> rfl
  split
  · split <;> rfl
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases found : tokens[(x / InkExpr.pitch (1 + InkExpr.literalWidths tokens)).toNat]? with
    | none => rfl
    | some token =>
      cases token with
      | operator kind => rfl
      | literal n =>
        have positive := InkMultiply.width_pos n
        simp only [Option.map_some, Option.getD_some, tokenWord, List.length_cons, decimal_length]
        rw [ite_eq_left (by omega)]
        simp only [Cell.shown, expression_glyph, found, Option.bind_some, tokenWord, List.getElem?_cons_succ]
        by_cases inside : (x % InkExpr.pitch (1 + InkExpr.literalWidths tokens)).toNat < InkMultiply.width n
        · rw [decimal_get n _ inside]; rfl
        · rw [beyond _ _ (by omega), List.getElem?_eq_none (by rw [decimal_length]; omega)]; rfl
  · rfl

theorem expression_sizes (tree : Expr) :
    (sizes [write ⟨.expression, tree⟩]).getD 0 [] = ((InkExpr.postorder tree).map tokenWord).map List.length := rfl

def Questions.evalExpr : Asked .evalExpr where
  layout := ⟨fun measured => expressionCell (measured.getD 0 []), fun _ => (0, 0)⟩
  prints input := by
    refine board_eq (fun x y => ?_) rfl
    exact expressionCell_shown (InkExpr.postorder input.val) x y
  displays input := by
    refine displays_each fun index value found word place present => ?_
    match index with
    | _ + 1 => simp [ask] at found
    | 0 =>
      cases found
      let tokens := InkExpr.postorder input.val
      change ((tokens.map tokenWord).getD word [])[place]?.isSome at present
      change ∃ site filler, expressionCell ((tokens.map tokenWord).map List.length) site = .glyph 0 word place filler
      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at present
      cases token : tokens[word]? with
      | none => simp [token] at present
      | some printed =>
        simp only [token, Option.map_some, Option.getD_some] at present
        have inside : word < tokens.length := (List.getElem?_eq_some_iff.mp token).1
        have coordinate (offset : Int) := InkExpr.anchor_coordinate (1 + InkExpr.literalWidths tokens) word offset
        have wide : (0 : Int) < InkExpr.pitch (1 + InkExpr.literalWidths tokens) := by unfold InkExpr.pitch; omega
        match place with
        | 0 =>
          obtain ⟨positive, column, start⟩ := coordinate 0 (by omega) wide
          refine ⟨(InkExpr.anchor (1 + InkExpr.literalWidths tokens) word + 0, 0), none, ?_⟩
          simp only [expressionCell, token_widths, List.length_map, column, start]
          rw [ite_eq_right (by omega), ite_eq_left trivial, ite_eq_left trivial, ite_eq_right (by omega),
            ite_eq_left inside]
        | place + 1 =>
          cases printed with
          | operator kind => simp [tokenWord] at present
          | literal n =>
            have short : place < InkMultiply.width n := by
              simpa [tokenWord, decimal_length] using present
            have bounded : InkMultiply.width n ≤ InkExpr.literalWidths tokens :=
              InkExpr.literal_width_le (List.mem_of_getElem? token)
            obtain ⟨positive, column, start⟩ := coordinate place (by omega) (by unfold InkExpr.pitch; omega)
            refine ⟨(InkExpr.anchor (1 + InkExpr.literalWidths tokens) word + place, 2), some (digitGlyph 0), ?_⟩
            simp only [expressionCell, token_widths, List.length_map, column, start]
            rw [ite_eq_right (by omega), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_left ⟨trivial, by omega⟩]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, token, Option.map_some, Option.getD_some,
              tokenWord, List.length_cons, decimal_length, Int.toNat_natCast]
            rw [ite_eq_left (by omega)]

def Questions.add : Asked .add where
  layout := InkAdditionWorksheet.question
  prints input := InkAdditionWorksheet.render_eq input
  displays input := (InkAdditionWorksheet.worksheet ()).displays (input := input) ⟨rfl, rfl, trivial⟩

def Questions.lcm : Asked .lcm where
  layout := InkLcmWorksheet.question
  prints input := InkLcmWorksheet.render_eq input
  displays input := InkLcmWorksheet.worksheet.displays (input := input) ⟨rfl, rfl, trivial⟩

def asked : (tag : Suite.Tag) → Asked tag
  | .add => Questions.add
  | .subtract => Questions.subtract
  | .multiply => Questions.multiply
  | .divmod => Questions.divmod
  | .compare => Questions.compare
  | .roundToPlace => Questions.roundToPlace
  | .evalExpr => Questions.evalExpr
  | .isPrime => Questions.isPrime
  | .gcd => Questions.gcd
  | .lcm => Questions.lcm
  | .reduceFraction => Questions.reduceFraction
  | .compareFraction => Questions.compareFraction
  | .addFraction => Questions.addFraction
  | .subtractFraction => Questions.subtractFraction
  | .multiplyFractionWhole => Questions.multiplyFractionWhole
  | .improperToMixed => Questions.improperToMixed
  | .mixedToImproper => Questions.mixedToImproper
  | .fractionToDecimal => Questions.fractionToDecimal
  | .decimalToFraction => Questions.decimalToFraction
  | .compareDecimal => Questions.compareDecimal
  | .factors => Questions.factors
  | .placeValue => Questions.placeValue

end Grade4.InkSuite
