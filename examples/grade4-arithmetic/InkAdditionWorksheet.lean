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
    if site.2 = 0 then if site.1.toNat < max first second then digitCell 0 site.1.toNat else .mark none else
    if site.2 = 1 then if site.1.toNat < max first second then digitCell 1 site.1.toNat else .mark none else
    if site.2 = 2 ∧ site.1 = 0 then .mark (some (carryGlyph 0)) else
    if site.2 = 5 ∧ site.1.toNat = max first second then .mark (some 19) else .mark none
  cursor _ := (0,0)

/-- The sum stands in the row below the operands, one digit for each column passed. The carry
in the cursor's column is its highest digit. Places the sum does not need hold zeros. -/
def answer : AnswerLayout InkDecimal.limits
  | (.edge, .edge), site, (across, _) =>
    if 0 ≤ site.1 ∧ (site.2 = -1 ∧ across = .lt ∨ site.2 = 2 ∧ across = .eq) then
      some (digitCell 0 site.1.toNat) else none
  | _, _, _ => none

theorem answer_places (cursor site : Site) (cell : Cell InkDecimal.limits) :
    answer.Places cursor site cell ↔
      (0 ≤ site.1 ∧ (site.2 = -1 ∧ site.1 < cursor.1 ∨ site.2 = 2 ∧ site.1 = cursor.1)) ∧
        cell = digitCell 0 site.1.toNat := by
  have before : side cursor.1 site.1 = .lt ↔ site.1 < cursor.1 := by
    unfold side; repeat' split
    all_goals simp <;> omega
  have here : side cursor.1 site.1 = .eq ↔ site.1 = cursor.1 := by
    unfold side; repeat' split
    all_goals simp <;> omega
  constructor
  · rintro ⟨⟨_ | _, _ | _⟩, placed⟩ <;> simp only [answer, Origin.measure, before, here] at placed
    · split at placed
      · next inside => exact ⟨inside, (Option.some.inj placed).symm⟩
      · cases placed
    all_goals cases placed
  · rintro ⟨inside, rfl⟩
    refine ⟨(.edge, .edge), ?_⟩
    simp only [answer, Origin.measure, before, here]
    exact ite_eq_left inside

theorem render_eq (input : Nat × Nat) :
    question.render [[decimal input.1], [decimal input.2]] = display input := by
  unfold QuestionLayout.render display displayRows
  refine congrArg (fun ink => (⟨ink, (0,0)⟩ : Board InkDecimal.limits)) ?_
  funext ⟨x, y⟩
  change (question.cell _ (x, y)).shown _ = _
  have first := shown_digit [[decimal input.1], [decimal input.2]] 0 input.1 x.toNat rfl
  have second := shown_digit [[decimal input.1], [decimal input.2]] 1 input.2 x.toNat rfl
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
        rw [digitAt_add _ small, ← digits i (by omega)]
        congr 1
        omega
    · rw [digitAt_add _ small, ← top]
      congr 1
      omega

/-- The canonical worksheet writes its operands and its sum in decimal numerals. -/
def worksheet (tag : Unit) : Worksheet (task tag) (content.question tag) (content.answer tag)
    (fun _ => numerals) (fun _ => numerals) where
  question := question
  answer := answer
  displays {input _} spelled := by
    cases spelled_pair spelled
    intro value word place present
    obtain ⟨rfl, which⟩ := pair_glyphs present
    rcases which with ⟨rfl, small⟩ | ⟨rfl, small⟩
    · refine ⟨((place : Int), 0), some (digitGlyph 0), ?_⟩
      have inside : place < max (InkMultiply.width input.1) (InkMultiply.width input.2) := by omega
      have right : ¬ (place : Int) < 0 := by omega
      simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
        List.getD_cons_succ, Int.toNat_natCast, right, inside, ite_true, ite_false]
      rfl
    · refine ⟨((place : Int), 1), some (digitGlyph 0), ?_⟩
      have inside : place < max (InkMultiply.width input.1) (InkMultiply.width input.2) := by omega
      have right : ¬ (place : Int) < 0 := by omega
      simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
        List.getD_cons_succ, Int.toNat_natCast, right, inside, ite_true, ite_false]
      rfl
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
  have exact := shows_iff answer board total (board.pos.1.toNat + 1) (Nat.succ_pos _) bound
    (by
      intro site cell chosen
      obtain ⟨⟨positive, inside⟩, rfl⟩ := (answer_places _ _ _).mp chosen
      refine ⟨site.1.toNat, by omega, rfl, ?_⟩
      rcases inside with inRow | onTop
      · rw [← digits site.1.toNat (by omega)]
        exact congrArg board.ink (Prod.ext (by simp; omega) inRow.1)
      · rw [show site.1.toNat = board.pos.1.toNat by omega, ← top]
        exact congrArg board.ink (Prod.ext (by simp; omega) onTop.1))
    (by
      intro i less
      by_cases inRow : i < board.pos.1.toNat
      · exact ⟨((i : Int), -1), (answer_places _ _ _).mpr
          ⟨⟨by dsimp only; omega, .inl ⟨rfl, by dsimp only; omega⟩⟩, rfl⟩⟩
      · obtain rfl : i = board.pos.1.toNat := by omega
        exact ⟨(board.pos.1, 2), (answer_places _ _ _).mpr ⟨⟨by dsimp only; omega, .inr ⟨rfl, rfl⟩⟩, rfl⟩⟩)
  refine ⟨⟨[[decimal total]], ⟨rfl, trivial⟩, (exact total).mpr rfl⟩, ?_⟩
  intro other written spelled shows
  cases spelled_single spelled
  exact (exact other).mp shows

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
    cases spelled_single spelled
    exact shows
  obtain ⟨site, filler, chosen⟩ := (shown 1 1).2 0 0 0 (by simp [glyphAt, small])
  have cell (a b : Nat) (la : a < 10) (lb : b < 10) (lc : a + b < 10) :
      (sheet.question.cell [[1], [1]] site).shown [[decimal a], [decimal b]] =
        some (digitGlyph (units (a + b))) := by
    have here := (shown a b).1 site (.glyph 0 0 0 filler) (by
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
  | glyph value word place filler =>
    rw [found] at first second third
    match value with
    | 0 => exact absurd (first.symm.trans second) (by decide)
    | 1 => exact absurd (first.symm.trans third) (by decide)
    | _ + 2 =>
      simp only [Cell.shown, glyphAt] at first second
      exact absurd (first.symm.trans second) (by decide)

/-- The presentation used by every addition plan: one notation, one layout. -/
def presentation : Presentation InkDecimal.limits task content :=
  .single (fun _ => numerals) (fun _ => numerals_definite) worksheet

end Grade4.InkAdditionWorksheet
