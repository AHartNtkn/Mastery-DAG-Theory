import InkDecimalNotation

/-! Addition set and answered in decimal numerals. -/

set_option autoImplicit false

namespace Grade4.InkAdditionWorksheet

open Ink Contracts InkDecimal InkDecimalNotation

/-- Addition of natural numbers. -/
def task (_ : Unit) : Task (Nat × Nat) Nat := Suite.tasks .add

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

/-- The sum is read back from the cursor, highest digit first. That digit stands two rows above the
cursor. The others stand in the row below the cursor, back to the margin. Places that the sum does
not need may hold zeros. -/
def answer : AnswerLayout InkDecimal.limits := fun value =>
  if value = 0 then some (digitTrack (.cursor, .cursor) (0, 2) (-1, -1) (-1, 0) true) else none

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

private theorem padding_get (filler : Option (Glyph InkDecimal.limits)) (count i : Nat) (mark : Glyph InkDecimal.limits)
    (here : (padding filler count)[i]? = some mark) : filler = some mark := by
  cases filler with
  | none => simp [padding] at here
  | some other =>
    simp only [padding, List.getElem?_replicate] at here
    split at here
    · exact here
    · cases here

/-- In decimal numerals no layout lets a learner add by doing nothing. A sheet knows only that
1 + 1 and 1 + 2 have one-digit operands, so a cell that shows an answer is the same on both. The
sheet would show 2 and 3 side by side each time, and nothing says which one is meant. -/
theorem idle_cannot_add {tag : Unit}
    (sheet : Worksheet (task tag) (content.question tag) (content.answer tag)
      (fun _ => numerals) (fun _ => numerals))
    (idle : ∀ input board, sheet.Sets input board → sheet.Gives board (input.1 + input.2)) : False := by
  have small (n : Nat) (less : n < 10) : decimal n = [digitGlyph (units n)] := by
    unfold decimal
    rw [decimalColumns]
    simp [less]
  let page (a b : Nat) := sheet.question.render [[decimal a], [decimal b]]
  have gives (a b : Nat) : sheet.Gives (page a b) (a + b) :=
    idle (a, b) (page a b) ⟨[[decimal a], [decimal b]], ⟨rfl, rfl, trivial⟩, rfl⟩
  have shown (a b : Nat) : sheet.answer.Shows [[decimal (a + b)]] (page a b) := by
    obtain ⟨written, spelled, shows⟩ := (gives a b).1
    cases spelled_single spelled
    exact shows
  have one := small 1 (by decide)
  have two := small 2 (by decide)
  have three := small 3 (by decide)
  have cursor : (page 1 1).pos = (page 1 2).pos := by
    simp [page, QuestionLayout.render, sizes, one, two]
  have cells (site : Site) : (page 1 1).ink site = (page 1 2).ink site ∨
      (page 1 1).ink site = some (digitGlyph 1) ∧ (page 1 2).ink site = some (digitGlyph 2) := by
    simp only [page, QuestionLayout.render, sizes, one, two, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil]
    cases sheet.question.cell [[0 + 1], [0 + 1]] site with
    | mark => exact .inl rfl
    | glyph value word place filler =>
      match value, word, place with
      | 0, _, _ => exact .inl rfl
      | 1, 0, 0 => exact .inr ⟨rfl, rfl⟩
      | 1, 0, _ + 1 => exact .inl rfl
      | 1, _ + 1, _ => exact .inl rfl
      | _ + 2, _, _ => exact .inl rfl
  have first := shown 1 1 0 (Nat.zero_le _)
  have second := shown 1 2 0 (Nat.zero_le _)
  have confused : sheet.answer.Shows [[decimal 3]] (page 1 1) := by
    intro value inside
    match value with
    | 1 => exact shown 1 1 1 (Nat.le_refl _)
    | _ + 2 => exact absurd inside (by simp)
    | 0 =>
    revert first second
    cases sheet.answer 0 with
    | none => exact fun impossible => absurd impossible (by simp)
    | some track =>
    intro first second
    replace first := Track.shows_single.mp first
    refine Track.shows_single.mpr ⟨?_, first.2⟩
    obtain ⟨text, along, i, j, spelled⟩ := first.1
    obtain ⟨other, alongOther, k, l, spelledOther⟩ := (Track.shows_single.mp second).1
    have related (place : Nat) (a : place ≤ text.length) (b : place ≤ other.length) :
        text[place]? = other[place]? ∨
          text[place]? = some (digitGlyph 1) ∧ other[place]? = some (digitGlyph 2) := by
      rw [← along place a, ← alongOther place b, ← cursor]
      exact cells _
    have length : text.length = other.length := by
      refine Nat.le_antisymm (Nat.le_of_not_lt fun less => ?_) (Nat.le_of_not_lt fun less => ?_)
      · have := related _ (Nat.le_of_lt less) (Nat.le_refl _)
        rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem less] at this
        simp at this
      · have := related _ (Nat.le_refl _) (Nat.le_of_lt less)
        rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem less] at this
        simp at this
    refine ⟨text, along, ?_⟩
    generalize turned : (if track.backward then text.reverse else text) = line at spelled ⊢
    generalize turnedOther : (if track.backward then other.reverse else other) = lineOther at spelledOther
    have same (place : Nat) : line[place]? = lineOther[place]? ∨
        line[place]? = some (digitGlyph 1) ∧ lineOther[place]? = some (digitGlyph 2) := by
      have straight (place : Nat) : text[place]? = other[place]? ∨
          text[place]? = some (digitGlyph 1) ∧ other[place]? = some (digitGlyph 2) := by
        by_cases within : place ≤ text.length
        · exact related place within (length ▸ within)
        · exact .inl (by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
      subst turned turnedOther
      cases track.backward with
      | false => exact straight place
      | true =>
        by_cases within : place < text.length
        · simp only [ite_true]
          rw [List.getElem?_reverse within, List.getElem?_reverse (length ▸ within), ← length]
          exact straight _
        · exact .inl (by
            simp only [ite_true]
            rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)])
    have decimalTwo : decimal (1 + 1) = [digitGlyph 2] := two
    have decimalThree : decimal (1 + 2) = [digitGlyph 3] := three
    rw [decimalTwo] at spelled
    rw [decimalThree] at spelledOther
    show track.Padded line (decimal 3)
    rw [three]
    have at_two : line[(padding track.before i).length]? = some (digitGlyph 2) := by
      rw [spelled]; simp
    have at_three : lineOther[(padding track.before k).length]? = some (digitGlyph 3) := by
      rw [spelledOther]; simp
    have two_other : lineOther[(padding track.before i).length]? = some (digitGlyph 2) := by
      rcases same _ with equal | ⟨left, _⟩
      · exact equal.symm.trans at_two
      · exact absurd (left.symm.trans at_two) (by decide)
    have three_here : line[(padding track.before k).length]? = some (digitGlyph 3) := by
      rcases same _ with equal | ⟨_, right⟩
      · exact equal.trans at_three
      · exact absurd (right.symm.trans at_three) (by decide)
    rcases Nat.lt_trichotomy (padding track.before i).length (padding track.before k).length with less | equal | less
    · have before : track.before = some (digitGlyph 2) := by
        refine padding_get _ k (padding track.before i).length _ ?_
        rw [← two_other, spelledOther, List.append_assoc, List.getElem?_append_left less]
      have after : track.after = some (digitGlyph 3) := by
        refine padding_get _ j ((padding track.before k).length - (padding track.before i).length - 1) _ ?_
        rw [← three_here, spelled, List.append_assoc, List.getElem?_append_right (Nat.le_of_lt less),
          List.getElem?_append_right (by simp; omega)]
        rfl
      cases j with
      | zero =>
        rw [spelled] at three_here
        simp only [before, after, padding, List.length_replicate, List.replicate_zero,
          List.append_nil] at three_here less
        rw [List.getElem?_eq_none (by simp; omega)] at three_here
        cases three_here
      | succ j =>
        refine ⟨i + 1, j, ?_⟩
        rw [spelled]
        simp only [before, after, padding, List.replicate_succ', List.append_assoc]
        rw [← List.replicate_succ', List.replicate_succ]
        rfl
    · rw [equal] at at_two
      exact absurd (at_two.symm.trans three_here) (by decide)
    · have before : track.before = some (digitGlyph 3) := by
        refine padding_get _ i (padding track.before k).length _ ?_
        rw [← three_here, spelled, List.append_assoc, List.getElem?_append_left less]
      have after : track.after = some (digitGlyph 2) := by
        refine padding_get _ l ((padding track.before i).length - (padding track.before k).length - 1) _ ?_
        rw [← two_other, spelledOther, List.append_assoc, List.getElem?_append_right (Nat.le_of_lt less),
          List.getElem?_append_right (by simp; omega)]
        rfl
      cases i with
      | zero => simp [before, padding] at less
      | succ i =>
        refine ⟨i, j + 1, ?_⟩
        rw [spelled]
        simp only [before, after, padding, List.replicate_succ', List.append_assoc]
        rw [← List.replicate_succ', List.replicate_succ]
        rfl
  exact absurd ((gives 1 1).2 3 [[decimal 3]] ⟨rfl, trivial⟩ confused) (by decide)

/-- The presentation used by every addition plan: one notation, one layout. -/
def presentation : Presentation InkDecimal.limits task content :=
  .single (fun _ => numerals) (fun _ => numerals_definite) worksheet

end Grade4.InkAdditionWorksheet
