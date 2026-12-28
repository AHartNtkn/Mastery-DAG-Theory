import InkAdditionWorksheet

/-! Addition set and answered in tally marks. -/

set_option autoImplicit false

namespace Grade4.InkTallyAddition

open Ink Contracts
open Grade4.InkDecimal (limits)
open Grade4.InkAdditionWorksheet (content task)

private abbrev one : Glyph limits := 1
private abbrev plus : Glyph limits := 0

def tally (n : Nat) : List (Glyph limits) := List.replicate n one

/-- One mark for each unit. -/
def marks : Notation limits Nat where
  writes n words := words = [tally n]
  writable _ := ⟨_, rfl⟩
  readable {first second _} left right := by
    have same := congrArg (fun words => (words.getD 0 []).length) (left.symm.trans right)
    simpa [tally] using same

/-- The marks of both numbers in one row with a plus sign between them, and a cursor on the first mark. -/
def question : QuestionLayout limits where
  cell sizes site :=
    let first := (sizes.getD 0 []).getD 0 0
    if site.2 ≠ 0 ∨ site.1 < 0 then .mark none else
    if site.1.toNat < first then .glyph 0 0 site.1.toNat none else
    if site.1.toNat = first then .mark (some plus) else .glyph 1 0 (site.1.toNat - first - 1) none
  cursor _ := (0, 0)

/-- The row below the question holds the marks of the sum. -/
private def row : Track limits := ⟨(.edge, .edge), (0, 1), (1, 1), (1, 0), none, false, none, none⟩

def answer : AnswerLayout limits := fun value => if value = 0 then some row else none

/-- The marks of both numbers with the plus sign between them. -/
private def sheet (a b : Nat) : Board limits where
  ink site :=
    if site.1 < 0 then none else
    if site.2 = 0 then
      if site.1.toNat = a then some plus else if site.1.toNat < a + 1 + b then some one else none
    else none
  pos := (0, 0)

private theorem render_eq (a b : Nat) : question.render [[tally a], [tally b]] = sheet a b := by
  unfold QuestionLayout.render sheet
  refine congrArg (fun ink => (⟨ink, (0, 0)⟩ : Board limits)) ?_
  funext ⟨x, y⟩
  simp only [question, sizes, tally, List.map_cons, List.map_nil, List.length_replicate, List.getD_cons_zero,
    ne_eq]
  by_cases left : x < 0
  · simp [left, Cell.shown]
  by_cases level : y = 0
  · by_cases early : x.toNat < a
    · simp [left, level, early, Cell.shown, glyphAt]
      grind
    · by_cases middle : x.toNat = a
      · simp [left, level, middle, Cell.shown]
      · simp [left, level, early, middle, Cell.shown, glyphAt, List.getElem?_replicate]
        grind
  · simp [left, level, Cell.shown]

private theorem spelled_pair {a b : Nat} {written : List (Words limits)}
    (spelled : Spells (Value := fun _ : Unit => Nat) (fun _ => marks) [⟨(), a⟩, ⟨(), b⟩] written) :
    written = [[tally a], [tally b]] := by
  match written, spelled with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

private theorem sheet_injective {a b c d : Nat} (same : sheet a b = sheet c d) :
    a = c ∧ b = d := by
  have cell (x : Nat) := congrArg (fun board => board.ink ((x : Int), 0)) same
  simp only [sheet, Int.toNat_natCast, ite_true] at cell
  have right (x : Nat) : ¬ (x : Int) < 0 := by omega
  simp only [right, ite_false] at cell
  obtain rfl : a = c := by
    have first := cell a
    simp only [ite_true] at first
    by_cases equal : a = c
    · exact equal
    · simp only [equal, ite_false] at first
      split at first <;> simp at first
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy b d with less | equal | less
  · have beyond := cell (a + 1 + b)
    simp [show ¬ a + 1 + b = a by omega, less] at beyond
  · exact equal
  · have beyond := cell (a + 1 + d)
    simp [show ¬ a + 1 + d = a by omega, less] at beyond

/-- Addition set and answered in tally marks. -/
def worksheet (tag : Unit) : Worksheet (task tag) (content.question tag) (content.answer tag)
    (fun _ => marks) (fun _ => marks) where
  question := question
  answer := answer
  displays {input _} spelled := by
    cases spelled_pair spelled
    intro value word place present
    match value, word with
    | 0, 0 =>
      have inside : place < input.1 := by simpa [glyphAt, tally] using present
      exact ⟨((place : Int), 0), none, by simp [question, sizes, tally, inside]⟩
    | 1, 0 =>
      refine ⟨((input.1 + 1 + place : Nat), 0), none, ?_⟩
      have right : ¬ ((input.1 + 1 + place : Nat) : Int) < 0 := by omega
      simp only [question, sizes, tally, List.map_cons, List.map_nil, List.length_replicate,
        List.getD_cons_zero, Int.toNat_natCast, right, ne_eq, not_true_eq_false, or_self, ite_false,
        show ¬ input.1 + 1 + place < input.1 by omega, show ¬ input.1 + 1 + place = input.1 by omega]
      congr 1
      omega
    | 0, _ + 1 => simp [glyphAt] at present
    | 1, _ + 1 => simp [glyphAt] at present
    | _ + 2, _ => simp [glyphAt] at present
  legible {first second _ _} left right same := by
    cases spelled_pair left
    cases spelled_pair right
    rw [render_eq, render_eq] at same
    exact Prod.ext (sheet_injective same).1 (sheet_injective same).2

/-- Tally marks throughout. -/
def presentation : Presentation limits task content :=
  .single (fun _ => marks) (fun _ {_ _ _} one other => Eq.trans one (Eq.symm other)) worksheet

end Grade4.InkTallyAddition
