import InkDecimalNotation

/-! The least common multiple, set and answered in decimal numerals. -/

set_option autoImplicit false

namespace Grade4.InkLcmWorksheet

open Ink Contracts InkDecimal InkDecimalNotation

def task : Task GcdLcmInput Nat := Suite.tasks .lcm

/-- The question gives two numbers and the answer is one. -/
def ask (input : GcdLcmInput) : List (Sigma fun _ : Unit => Nat) := [⟨(), input.1.val⟩, ⟨(), input.2.val⟩]
def reply (multiple : Nat) : List (Sigma fun _ : Unit => Nat) := [⟨(), multiple⟩]

def question : QuestionLayout InkDecimal.limits where
  cell sizes site :=
    let width := (sizes.getD 0 []).getD 0 0 + (sizes.getD 1 []).getD 0 0
    if (site.2 = -4 ∨ site.2 = -3) ∧ 0 ≤ site.1 ∧ site.1 < 4*(width : Int) ∧
        (site.1%4 = 0 ∨ site.1%4 = 2) then
      if site.1%4 = 0 then digitCell 0 (site.1/4).toNat else digitCell 1 (site.1/4).toNat
    else .mark none
  cursor _ := (0,0)

/-- Every fourth cell of the row three below the cursor, from the left edge to the first blank. -/
def answerTrack : Track InkDecimal.limits := digitTrack (.edge, .cursor) (0, -3) (4, -3) (4, 0) false

def answer : AnswerLayout InkDecimal.limits := fun value => if value = 0 then some answerTrack else none

theorem render_eq (input : GcdLcmInput) :
    question.render [[decimal input.1.val], [decimal input.2.val]] = InkLcm.display input := by
  unfold QuestionLayout.render InkLcm.display InkLcm.worksheetWidth
  refine congrArg (fun ink => (⟨ink, (0,0)⟩ : Board InkDecimal.limits)) ?_
  funext ⟨x, y⟩
  change (question.cell _ (x, y)).shown _ = _
  have first := shown_digit [[decimal input.1.val], [decimal input.2.val]] 0 input.1.val (x/4).toNat rfl
  have second := shown_digit [[decimal input.1.val], [decimal input.2.val]] 1 input.2.val (x/4).toNat rfl
  simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
    List.getD_cons_succ]
  split
  · split
    · exact first
    · exact second
  · rfl

def worksheet : Worksheet task ask reply (fun _ => numerals) (fun _ => numerals) where
  question := question
  answer := answer
  displays {input _} spelled := by
    cases spelled_pair spelled
    intro value word place present
    have positive := InkMultiply.width_pos input.1.val
    have otherPositive := InkMultiply.width_pos input.2.val
    obtain ⟨rfl, which⟩ := pair_glyphs present
    rcases which with ⟨rfl, small⟩ | ⟨rfl, small⟩
    · refine ⟨(4*(place : Int), -4), some (digitGlyph 0), ?_⟩
      simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [ite_eq_left ⟨.inl trivial, by omega, by omega, by omega⟩,
        ite_eq_left (by omega), show (4*(place : Int)/4).toNat = place by omega]
      rfl
    · refine ⟨(4*(place : Int) + 2, -4), some (digitGlyph 0), ?_⟩
      simp only [question, sizes, List.map_cons, List.map_nil, decimal_length, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [ite_eq_left ⟨.inl trivial, by omega, by omega, by omega⟩,
        ite_eq_right (by omega), show ((4*(place : Int) + 2)/4).toNat = place by omega]
      rfl
  legible first second same := by
    cases spelled_pair first
    cases spelled_pair second
    exact InkSuiteDisplay.lcm ((render_eq _).symm.trans (same.trans (render_eq _)))

end Grade4.InkLcmWorksheet
