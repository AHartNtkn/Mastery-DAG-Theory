import InkAdditionRepresentation
import InkDecimalNotation

/-! The canonical addition worksheet as a layout of decimal numerals. -/

set_option autoImplicit false

namespace Grade4.InkAdditionWorksheet

open Ink Contracts InkDecimal InkDecimalNotation InkAdditionRepresentation

/-- Addition gives two numbers and asks for one. -/
def content : Content (fun _ : Unit => Nat × Nat) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ input := [⟨(), input.1⟩, ⟨(), input.2⟩]
  answer _ total := [⟨(), total⟩]

/-- Aligned rows, zeros that pad the shorter number, a first carry of zero and an end mark. -/
def question : QuestionLayout InkDecimal.limits where
  cell sizes site :=
    let first := (sizes.getD 0 []).getD 0 0
    let second := (sizes.getD 1 []).getD 0 0
    if site.1 < 0 then .mark none else
    if site.2 = 0 then if site.1.toNat < max first second then digitCell first 0 site.1.toNat else .mark none else
    if site.2 = 1 then if site.1.toNat < max first second then digitCell second 1 site.1.toNat else .mark none else
    if site.2 = 2 ∧ site.1 = 0 then .mark (some (carryGlyph 0)) else
    if site.2 = 5 ∧ site.1.toNat = max first second then .mark (some 19) else .mark none
  cursor _ := (0,0)

/-- The sum stands in the row below the operands, one digit for each column passed. The carry
left at the final cursor is its highest digit. Places the sum does not need hold zeros. -/
def answer : AnswerLayout InkDecimal.limits := fun sizes cursor site =>
  let width := (sizes.getD 0 []).getD 0 0
  if cursor.2 = 0 ∧ 0 < cursor.1 ∧ width ≤ cursor.1.toNat + 1 then
    if site.2 = -1 ∧ 0 ≤ site.1 ∧ site.1 < cursor.1 then some (digitCell width 0 site.1.toNat) else
    if site.2 = 2 ∧ site.1 = cursor.1 then some (digitCell width 0 site.1.toNat) else none
  else none

theorem shows_digit (written : List (Words InkDecimal.limits)) (value n i : Nat)
    (spelled : written.getD value [] = [decimal n]) :
    (digitCell (InkMultiply.width n) value i).shown written =
      some (digitGlyph (InkMultiply.digitAt n i)) := by
  unfold digitCell
  split
  · next small => simp only [Cell.shown, glyphAt, spelled]; exact decimal_get n i small
  · next large => rw [beyond n i (Nat.le_of_not_lt large)]; rfl

theorem render_eq (input : Nat × Nat) :
    question.render [[decimal input.1], [decimal input.2]] = display input := by
  unfold QuestionLayout.render display displayRows
  refine congrArg (fun ink => (⟨ink, (0,0)⟩ : Board InkDecimal.limits)) ?_
  funext ⟨x, y⟩
  change (question.cell _ (x, y)).shown _ = _
  have first := shows_digit [[decimal input.1], [decimal input.2]] 0 input.1 x.toNat rfl
  have second := shows_digit [[decimal input.1], [decimal input.2]] 1 input.2 x.toNat rfl
  simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
    List.getD_cons_succ, length_max]
  have get := columns_length input.1 input.2 x.toNat
  rw [length_max] at get
  by_cases inside : x.toNat < max (InkMultiply.width input.1) (InkMultiply.width input.2)
  · simp only [get inside, inside, Option.map_some, ite_true]
    repeat' split
    all_goals first | rfl | exact first | exact second
  · have out : (decimalColumns input.1 input.2)[x.toNat]? = none :=
      List.getElem?_eq_none (by rw [length_max]; omega)
    simp only [out, inside, Option.map_none, ite_false]
    repeat' split
    all_goals rfl

private theorem spelled_pair {input : Nat × Nat} {written : List (Words InkDecimal.limits)}
    (spelled : Spells (fun _ => numerals) (content.question () input) written) :
    written = [[decimal input.1], [decimal input.2]] := by
  match written, spelled with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

private theorem spelled_sum {total : Nat} {written : List (Words InkDecimal.limits)}
    (spelled : Spells (fun _ => numerals) (content.answer () total) written) :
    written = [[decimal total]] := by
  match written, spelled with
  | [_], ⟨first, _⟩ => rw [show _ = _ from first]

private theorem units_add (digit : Nat) (small : digit < 10) (higher i : Nat) :
    InkMultiply.digitAt (digit + 10 * higher) (i + 1) = InkMultiply.digitAt higher i := by
  rw [InkMultiply.digitAt_succ]
  congr 1
  omega

/-- The digits that the reader adds up are the digits of the number it returns. -/
private theorem outputValue_digits (board : Board InkDecimal.limits) (width : Nat) :
    ∀ (x : Int) (total : Nat), outputValue board x width = some total →
      total < 10 ^ (width + 1) ∧
      (∀ i < width, read board (x + (i : Int)) (-1) = some (digitGlyph (InkMultiply.digitAt total i))) ∧
      read board (x + (width : Int)) 2 = some (digitGlyph (InkMultiply.digitAt total width)) := by
  induction width with
  | zero =>
    intro x total found
    unfold outputValue outputValueWith at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, _, _, found⟩ := found
    cases carried : read board x 2 with
    | none => rw [carried] at found; cases found
    | some carry =>
      rw [carried] at found
      unfold decodeAdditionCarry at found
      split at found
      · cases found
      · next same =>
        cases same
        split at found
        · next small =>
          cases found
          refine ⟨by omega, fun _ less => absurd less (Nat.not_lt_zero _), ?_⟩
          rw [Int.natCast_zero, Int.add_zero, carried]
          refine congrArg some (Fin.ext ?_)
          simp [InkMultiply.digitAt, units, glyph]
          omega
        · cases found
  | succ width ih =>
    intro x total found
    unfold outputValue outputValueWith at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, _, _, _, _, digit, digitRead, _, valid, higher, rest, same⟩ := found
    obtain ⟨bound, digits, top⟩ := ih (x + 1) higher rest
    have small : digit.val < 10 := by
      simp only [guard] at valid
      split at valid
      · next holds => simp at holds; omega
      · cases valid
    obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
    refine ⟨by rw [Nat.pow_succ]; omega, ?_, ?_⟩
    · intro i less
      cases i with
      | zero =>
        rw [Int.natCast_zero, Int.add_zero, digitRead]
        refine congrArg some (Fin.ext ?_)
        simp [InkMultiply.digitAt, units, glyph]
        omega
      | succ i =>
        rw [units_add _ small, ← digits i (by omega)]
        congr 1
        omega
    · rw [units_add _ small, ← top]
      congr 1
      omega

private theorem sum_layout (total : Nat) (cursor : Site) (site : Site) :
    answer (sizes [[decimal total]]) cursor site =
      if cursor.2 = 0 ∧ 0 < cursor.1 ∧ InkMultiply.width total ≤ cursor.1.toNat + 1 then
        if site.2 = -1 ∧ 0 ≤ site.1 ∧ site.1 < cursor.1 then
          some (digitCell (InkMultiply.width total) 0 site.1.toNat) else
        if site.2 = 2 ∧ site.1 = cursor.1 then
          some (digitCell (InkMultiply.width total) 0 site.1.toNat) else none
      else none := by
  simp [answer, sizes, decimal_length]

private theorem width_le {total bound : Nat} (small : total < 10 ^ (bound + 1)) :
    InkMultiply.width total ≤ bound + 1 := by
  induction bound generalizing total with
  | zero => rw [width_small (by simpa using small)]; omega
  | succ bound ih =>
    by_cases tiny : total < 10
    · rw [width_small tiny]; omega
    · rw [width_large tiny]
      have := ih (total := total / 10) (by rw [Nat.pow_succ] at small; omega)
      omega

/-- The canonical worksheet writes its operands and its sum in decimal numerals. -/
def worksheet (tag : Unit) : Worksheet (task tag) (content.question tag) (content.answer tag)
    (fun _ => numerals) (fun _ => numerals) where
  question := question
  answer := answer
  legible first second same := by
    cases spelled_pair first
    cases spelled_pair second
    exact display_injective ((render_eq _).symm.trans (same.trans (render_eq _)))

/-- The sheets are exactly the canonical ones. -/
theorem sets_iff (tag : Unit) (input : Nat × Nat) (board : Board InkDecimal.limits) :
    (worksheet tag).Sets input board ↔ display input = board := by
  constructor
  · rintro ⟨written, spelled, rfl⟩
    cases spelled_pair spelled
    exact (render_eq input).symm
  · rintro rfl
    exact ⟨[[decimal input.1], [decimal input.2]], ⟨rfl, rfl, trivial⟩, render_eq input⟩

/-- Whatever the checked reader of the canonical worksheet returns is written on the board. -/
theorem gives_of_readout (tag : Unit) {board : Board InkDecimal.limits} {total : Nat}
    (found : readout board = some total) : (worksheet tag).Gives board total := by
  unfold readout at found
  by_cases exited : board.pos.2 = 0 ∧ 0 < board.pos.1
  case neg => rw [ite_eq_right exited] at found; cases found
  rw [ite_eq_left exited] at found
  obtain ⟨bound, digits, top⟩ := outputValue_digits board _ 0 total found
  have reached : ((board.pos.1.toNat : Nat) : Int) = board.pos.1 := by omega
  have cells (n : Nat) (site : Site) (cell : Cell InkDecimal.limits)
      (chosen : answer (sizes [[decimal n]]) board.pos site = some cell) :
      ∃ i ≤ board.pos.1.toNat, cell = digitCell (InkMultiply.width n) 0 i ∧
        board.ink site = some (digitGlyph (InkMultiply.digitAt total i)) := by
    rw [sum_layout] at chosen
    split at chosen
    · split at chosen
      · next inRow =>
        cases chosen
        have cell := digits site.1.toNat (by omega)
        refine ⟨site.1.toNat, by omega, rfl, ?_⟩
        rw [← cell]
        exact congrArg board.ink (Prod.ext (by simp; omega) inRow.1)
      · split at chosen
        · next last =>
          cases chosen
          refine ⟨site.1.toNat, by omega, rfl, ?_⟩
          rw [show site.1.toNat = board.pos.1.toNat by omega, ← top]
          exact congrArg board.ink (Prod.ext (by simp; omega) last.1)
        · cases chosen
    · cases chosen
  have fits := width_le bound
  refine ⟨⟨[[decimal total]], ⟨rfl, trivial⟩, ?_, ?_⟩, ?_⟩
  · intro site cell chosen
    obtain ⟨i, _, rfl, ink⟩ := cells total site cell chosen
    exact ink.trans (shows_digit _ 0 total i rfl).symm
  · intro value word place present
    have placed : value = 0 ∧ word = 0 ∧ place < InkMultiply.width total := by
      unfold glyphAt at present
      match value, word with
      | 0, 0 =>
        refine ⟨rfl, rfl, ?_⟩
        simpa [decimal_length] using present
      | 0, _ + 1 => simp at present
      | _ + 1, _ => simp at present
    obtain ⟨rfl, rfl, small⟩ := placed
    have opened : board.pos.2 = 0 ∧ 0 < board.pos.1 ∧ InkMultiply.width total ≤ board.pos.1.toNat + 1 :=
      ⟨exited.1, exited.2, fits⟩
    by_cases inRow : place < board.pos.1.toNat
    · refine ⟨((place : Int), -1), ?_⟩
      change answer _ _ _ = _
      rw [sum_layout, ite_eq_left opened, ite_eq_left ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩]
      simp [digitCell, small]
    · refine ⟨((place : Int), 2), ?_⟩
      change answer _ _ _ = _
      rw [sum_layout, ite_eq_left opened, ite_eq_right (by simp), ite_eq_left ⟨rfl, by dsimp only; omega⟩]
      simp [digitCell, small]
  · rintro other written spelled ⟨agrees, appears⟩
    cases spelled_sum spelled
    have opened : board.pos.2 = 0 ∧ 0 < board.pos.1 ∧ InkMultiply.width other ≤ board.pos.1.toNat + 1 := by
      obtain ⟨site, chosen⟩ := appears 0 0 0 (by
        simpa [glyphAt, decimal_length] using InkMultiply.width_pos other)
      change answer _ _ _ = _ at chosen
      rw [sum_layout] at chosen
      split at chosen
      · assumption
      · cases chosen
    have small : other < 10 ^ (board.pos.1.toNat + 1) :=
      Nat.lt_of_lt_of_le (InkMultiply.width_bound other) (Nat.pow_le_pow_right (by decide) opened.2.2)
    refine InkDisplayDigits.eq_of_digits small bound fun i less => ?_
    have pinned : ∃ site, answer (sizes [[decimal other]]) board.pos site =
        some (digitCell (InkMultiply.width other) 0 i) ∧
        board.ink site = some (digitGlyph (InkMultiply.digitAt total i)) := by
      by_cases inRow : i < board.pos.1.toNat
      · refine ⟨((i : Int), -1), ?_, ?_⟩
        · rw [sum_layout, ite_eq_left opened, ite_eq_left ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩]
          rfl
        · have cell := digits i inRow
          rw [Int.zero_add] at cell
          exact cell
      · obtain rfl : i = board.pos.1.toNat := by omega
        refine ⟨((board.pos.1.toNat : Int), 2), ?_, ?_⟩
        · rw [sum_layout, ite_eq_left opened, ite_eq_right (by simp), ite_eq_left ⟨rfl, by dsimp only; omega⟩]
          rfl
        · rw [Int.zero_add] at top
          exact top
    obtain ⟨site, chosen, ink⟩ := pinned
    have same := (agrees site _ chosen).symm.trans ink
    rw [shows_digit _ 0 other i rfl] at same
    exact Fin.ext (congrArg Fin.val (Option.some.inj same) : _)

/-- In decimal numerals no layout lets a learner add by doing nothing. A sheet knows only that
1 + 1, 1 + 2 and 2 + 1 have one-digit operands, so any one cell shows the same mark on all three,
or a digit that two of them share. -/
theorem idle_cannot_add {tag : Unit}
    (sheet : Worksheet (task tag) (content.question tag) (content.answer tag)
      (fun _ => numerals) (fun _ => numerals))
    (idle : ∀ input board, sheet.Sets input board → sheet.Gives board (input.1 + input.2)) : False := by
  have small (n : Nat) (less : n < 10) : decimal n = [digitGlyph (units n)] := by
    unfold decimal
    rw [decimalColumns]
    simp [less]
  let page (a b : Nat) := sheet.question.render [[decimal a], [decimal b]]
  have shown (a b : Nat) : sheet.answer.Shows [[decimal (a + b)]] (page a b) := by
    obtain ⟨⟨written, spelled, shows⟩, _⟩ :=
      idle (a, b) (page a b) ⟨[[decimal a], [decimal b]], ⟨rfl, rfl, trivial⟩, rfl⟩
    cases spelled_sum spelled
    exact shows
  obtain ⟨site, chosen⟩ := (shown 1 1).2 0 0 0 (by simp [glyphAt, small])
  have cell (a b : Nat) (la : a < 10) (lb : b < 10) (lc : a + b < 10) :
      (sheet.question.cell [[1], [1]] site).shown [[decimal a], [decimal b]] =
        some (digitGlyph (units (a + b))) := by
    have here := (shown a b).1 site (.glyph 0 0 0) (by
      simpa [page, QuestionLayout.render, sizes, small _ la, small _ lb, small _ lc,
        small 1 (by decide), small 2 (by decide)] using chosen)
    simpa [page, QuestionLayout.render, sizes, small _ la, small _ lb, small _ lc,
      Cell.shown, glyphAt] using here
  have first := cell 1 1 (by decide) (by decide) (by decide)
  have second := cell 1 2 (by decide) (by decide) (by decide)
  have third := cell 2 1 (by decide) (by decide) (by decide)
  cases found : sheet.question.cell [[1], [1]] site with
  | mark content =>
    rw [found] at first second
    exact absurd (first.symm.trans second) (by decide)
  | glyph value word place =>
    rw [found] at first second third
    match value with
    | 0 => exact absurd (first.symm.trans second) (by decide)
    | 1 => exact absurd (first.symm.trans third) (by decide)
    | _ + 2 => simp [Cell.shown, glyphAt] at first

/-- The presentation used by every addition plan: one notation, one layout. -/
def presentation : Presentation InkDecimal.limits task content :=
  .single (fun _ => numerals) worksheet

end Grade4.InkAdditionWorksheet
