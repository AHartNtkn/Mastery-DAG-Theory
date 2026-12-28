import InkLcm
import InkSuiteWideDisplay
import Suite
import InkDecimalNotation

/-! The least common multiple worksheet as a layout of decimal numerals. It interleaves its two
numbers in columns four cells apart, and the learner's last row says where the answer is. -/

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

/-- Every fourth cell of the row three below the cursor, back to the left edge. -/
def answer : AnswerLayout InkDecimal.limits
  | (.edge, .cursor), site, (across, _) =>
    if site.2 = -3 ∧ 0 ≤ site.1 ∧ across = .lt ∧ site.1%4 = 0
    then some (digitCell 0 (site.1/4).toNat) else none
  | _, _, _ => none

theorem answer_places (cursor site : Site) (cell : Cell InkDecimal.limits) :
    answer.Places cursor site cell ↔
      (site.2 - cursor.2 = -3 ∧ 0 ≤ site.1 ∧ site.1 < cursor.1 ∧ site.1%4 = 0) ∧
        cell = digitCell 0 (site.1/4).toNat := by
  have before : side cursor.1 site.1 = .lt ↔ site.1 < cursor.1 := by
    unfold side; repeat' split
    all_goals simp <;> omega
  constructor
  · rintro ⟨⟨_ | _, _ | _⟩, placed⟩ <;> simp only [answer, Origin.measure, before] at placed
    case edge.cursor =>
      split at placed
      · next inside => exact ⟨inside, (Option.some.inj placed).symm⟩
      · cases placed
    all_goals cases placed
  · rintro ⟨inside, rfl⟩
    refine ⟨(.edge, .cursor), ?_⟩
    simp only [answer, Origin.measure, before]
    exact ite_eq_left inside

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

private theorem readDigits_digits (board : Board InkDecimal.limits) (y : Int) (width : Nat) :
    ∀ (x : Int) (total : Nat), InkLcm.readDigits board x y width = some total →
      total < 10 ^ width ∧
      ∀ i < width, read board (x + 4*(i : Int)) y = some (digitGlyph (InkMultiply.digitAt total i)) := by
  induction width with
  | zero =>
    intro x total found
    cases found
    exact ⟨by simp, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ width ih =>
    intro x total found
    unfold InkLcm.readDigits at found
    simp only [bind, Option.bind_eq_some_iff] at found
    obtain ⟨digit, digitRead, _, valid, higher, rest, same⟩ := found
    obtain ⟨bound, digits⟩ := ih (x + 4) higher rest
    have small : digit.val < 10 := by
      simp only [guard] at valid
      split at valid
      · assumption
      · cases valid
    obtain rfl : digit.val + 10 * higher = total := Option.some.inj same
    refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
    intro i less
    cases i with
    | zero =>
      rw [Int.natCast_zero, Int.mul_zero, Int.add_zero, digitRead]
      refine congrArg some (Fin.ext ?_)
      simp [InkMultiply.digitAt, units, glyph]
      omega
    | succ i =>
      rw [digitAt_add _ small, ← digits i (by omega)]
      congr 1
      omega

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

/-- The sheets are exactly the existing ones. -/
theorem sets_iff (input : GcdLcmInput) (board : Board InkDecimal.limits) :
    worksheet.Sets input board ↔ InkLcm.display input = board := by
  constructor
  · rintro ⟨written, spelled, rfl⟩
    cases spelled_pair spelled
    exact (render_eq input).symm
  · rintro rfl
    exact ⟨[[decimal input.1.val], [decimal input.2.val]], ⟨rfl, rfl, trivial⟩, render_eq input⟩

/-- Whatever the checked reader of the existing worksheet returns is written on the board. -/
theorem gives_of_readout {board : Board InkDecimal.limits} {total : Nat}
    (found : InkLcm.readout board = some total) : worksheet.Gives board total := by
  unfold InkLcm.readout at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, placed, _, _, _, _, found⟩ := found
  have grid : 0 < board.pos.1 ∧ board.pos.1%4 = 0 := by
    simp only [guard] at placed
    split at placed
    · next holds => exact ⟨holds.1, holds.2.1⟩
    · cases placed
  obtain ⟨bound, digits⟩ := readDigits_digits board _ _ 0 total found
  change total < 10 ^ (board.pos.1/4).toNat at bound
  change ∀ i < (board.pos.1/4).toNat, read board (0 + 4*(i : Int)) (board.pos.2 - 3) = _ at digits
  have exact := shows_iff answer board total (board.pos.1/4).toNat (by omega) bound
    (by
      intro site cell chosen
      obtain ⟨inside, rfl⟩ := (answer_places _ _ _).mp chosen
      refine ⟨(site.1/4).toNat, by omega, rfl, ?_⟩
      rw [← digits (site.1/4).toNat (by omega)]
      exact congrArg board.ink (Prod.ext (by simp; omega) (by simp; omega)))
    (by
      intro i less
      refine ⟨(4*(i : Int), board.pos.2 - 3), (answer_places _ _ _).mpr
        ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
      rw [show (4*(i : Int)/4).toNat = i by omega])
  refine ⟨⟨[[decimal total]], ⟨rfl, trivial⟩, (exact total).mpr rfl⟩, ?_⟩
  intro other written spelled shows
  cases spelled_single spelled
  exact (exact other).mp shows

end Grade4.InkLcmWorksheet
