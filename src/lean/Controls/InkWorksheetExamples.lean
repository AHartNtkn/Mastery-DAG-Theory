import InkWorksheet

/-! Tally marks, as a second notation. What they make easy is a point in their favour. What a
sheet adds on its own account is not, and the last example shows where that has to be judged. -/

set_option autoImplicit false

namespace Ink.WorksheetExamples

open Contracts

variable {limits : Limits} (mark : Glyph limits)

/-- A number is written as that many marks. -/
def tallies : Notation limits Nat where
  writes n words := words = [List.replicate n mark]
  writable _ := ⟨_, rfl⟩
  readable first second := by
    simpa using congrArg List.length (List.cons.inj (first.symm.trans second)).1

def content : Content (fun _ : Unit => Nat × Nat) (fun _ => Nat) where
  Kind := Unit
  Value _ := Nat
  question _ input := [⟨(), input.1⟩, ⟨(), input.2⟩]
  answer _ total := [⟨(), total⟩]

/-- Work out some number from two others. -/
def compute (solution : Nat → Nat → Nat) (_ : Unit) : Task (Nat × Nat) Nat :=
  ⟨⟨(0, 0)⟩, fun input output => output = solution input.1 input.2, fun _ => ⟨_, rfl⟩⟩

def firstSize (measured : Sizes) : Nat := (measured.getD 0 []).getD 0 0
def secondSize (measured : Sizes) : Nat := (measured.getD 1 []).getD 0 0

/-- The answer is the run of marks that starts at the left edge of the given row. -/
def alongRow (row : Int) : AnswerLayout limits
  | (.edge, .edge), site, _ =>
    if site.2 = row ∧ 0 ≤ site.1 then some (.glyph 0 0 site.1.toNat none) else none
  | _, _, _ => none

theorem alongRow_places (row : Int) (cursor site : Site) (cell : Cell limits) :
    (alongRow row).Places cursor site cell ↔
      (site.2 = row ∧ 0 ≤ site.1) ∧ cell = .glyph 0 0 site.1.toNat none := by
  constructor
  · rintro ⟨⟨_ | _, _ | _⟩, placed⟩ <;> simp only [alongRow, Origin.measure] at placed
    · by_cases inside : site.2 = row ∧ 0 ≤ site.1
      · exact ⟨inside, (Option.some.inj ((ite_eq_left inside).symm.trans placed)).symm⟩
      · cases (ite_eq_right inside).symm.trans placed
    all_goals cases placed
  · rintro ⟨inside, rfl⟩
    exact ⟨(.edge, .edge), ite_eq_left inside⟩

theorem spelled_pair {input : Nat × Nat} {written : List (Words limits)}
    (spelled : Spells (fun _ => tallies mark) (content.question () input) written) :
    written = [[List.replicate input.1 mark], [List.replicate input.2 mark]] := by
  match written, spelled with
  | [_, _], ⟨first, second, _⟩ => rw [show _ = _ from first, show _ = _ from second]

theorem spelled_one {output : Nat} {written : List (Words limits)}
    (spelled : Spells (fun _ => tallies mark) (content.answer () output) written) :
    written = [[List.replicate output mark]] := by
  match written, spelled with
  | [_], ⟨first, _⟩ => rw [show _ = _ from first]

/-- A row with exactly `n` marks from the left edge gives the answer `n`. -/
theorem alongRow_shows (row : Int) (board : Board limits) (n m : Nat)
    (holds : ∀ x : Nat, board.ink ((x : Int), row) = if x < n then some mark else none) :
    (alongRow row).Shows [[List.replicate m mark]] board ↔ m = n := by
  have row_cell (x : Nat) : board.ink ((x : Int), row) =
      (Cell.glyph 0 0 x none : Cell limits).shown [[List.replicate m mark]] ↔ (x < n ↔ x < m) := by
    rw [holds]
    by_cases first : x < n <;> by_cases second : x < m <;>
      simp [Cell.shown, glyphAt, first, second]
  constructor
  · rintro ⟨agrees, _⟩
    have same (x : Nat) := (row_cell x).mp (agrees ((x : Int), row) _ ((alongRow_places _ _ _ _).mpr ⟨⟨rfl, Int.natCast_nonneg x⟩, rfl⟩))
    have := same n
    have := same m
    omega
  · rintro rfl
    constructor
    · rintro ⟨x, y⟩ cell chosen
      obtain ⟨⟨rfl, positive⟩, rfl⟩ := (alongRow_places _ _ _ _).mp chosen
      have place : ((x, y) : Site) = ((x.toNat : Int), y) := by simp; omega
      exact (congrArg board.ink place).trans ((row_cell x.toNat).mpr Iff.rfl)
    · intro value word place present
      match value, word with
      | 0, 0 => exact ⟨((place : Int), row), none, (alongRow_places _ _ _ _).mpr ⟨⟨rfl, Int.natCast_nonneg place⟩, rfl⟩⟩
      | 0, _ + 1 => simp [glyphAt] at present
      | _ + 1, _ => simp [glyphAt] at present

/-- What a sheet gives when its answer runs along such a row. -/
theorem gives_row {solution : Nat → Nat → Nat} {row : Int} {board : Board limits} {n : Nat}
    {question : QuestionLayout limits} {displays legible}
    (holds : ∀ x : Nat, board.ink ((x : Int), row) = if x < n then some mark else none) :
    (⟨question, alongRow row, displays, legible⟩ : Worksheet (compute solution ()) (content.question ())
      (content.answer ()) (fun _ => tallies mark) (fun _ => tallies mark)).Gives board n := by
  refine ⟨⟨[[List.replicate n mark]], ⟨rfl, trivial⟩, (alongRow_shows mark row board n n holds).mpr rfl⟩, ?_⟩
  intro other written spelled shows
  cases spelled_one mark spelled
  exact (alongRow_shows mark row board n other holds).mp shows

theorem row_determines {row : Int} {board : Board limits} {n m : Nat}
    (first : ∀ x : Nat, board.ink ((x : Int), row) = if x < n then some mark else none)
    (second : ∀ x : Nat, board.ink ((x : Int), row) = if x < m then some mark else none) : n = m :=
  (alongRow_shows mark row board m n second).mp ((alongRow_shows mark row board n n first).mpr rfl)

private theorem end_to_end_row (a b x : Nat) (place : x < a ∨ ¬ x < a) :
    (if x < a then some mark else if x - a < b then some mark else none) =
      if x < a + b then some mark else none := by
  rcases place with less | notLess
  · simp [less, show x < a + b by omega]
  · by_cases inside : x < a + b
    · simp [notLess, inside, show x - a < b by omega]
    · simp [notLess, inside, show ¬ x - a < b by omega]

/-- The two numbers laid end to end, with the learner's hand where they meet. -/
def endToEndLayout : QuestionLayout limits :=
  ⟨fun measured site => if site.2 = 0 ∧ 0 ≤ site.1 then
      if site.1.toNat < firstSize measured then .glyph 0 0 site.1.toNat none
      else .glyph 1 0 (site.1.toNat - firstSize measured) none else .mark none,
    fun measured => ((firstSize measured : Int), 0)⟩

private theorem end_to_end_ink (input : Nat × Nat) (x : Nat) :
    (endToEndLayout.render [[List.replicate input.1 mark], [List.replicate input.2 mark]]).ink ((x : Int), 0) =
      if x < input.1 + input.2 then some mark else none := by
  rw [← end_to_end_row mark _ _ _ (Decidable.em _)]
  by_cases less : x < input.1 <;>
    simp [QuestionLayout.render, endToEndLayout, firstSize, sizes, Cell.shown, glyphAt, less, List.getElem?_replicate]

/-- Addition on that sheet, which adds no mark of its own. -/
def endToEnd : Worksheet (compute (· + ·) ()) (content.question ()) (content.answer ())
    (fun _ => tallies mark) (fun _ => tallies mark) where
  question := endToEndLayout
  answer := alongRow 0
  displays {input _} spelled := by
    cases spelled_pair mark spelled
    intro value word place present
    match value, word with
    | 0, 0 =>
      have less : place < input.1 := by simpa [glyphAt] using present
      exact ⟨((place : Int), 0), none, by simp [endToEndLayout, firstSize, sizes, less]⟩
    | 1, 0 =>
      have past : ¬ input.1 + place < input.1 := by omega
      have back : input.1 + place - input.1 = place := by omega
      refine ⟨(((input.1 + place : Nat) : Int), 0), none, ?_⟩
      simp only [endToEndLayout, firstSize, sizes, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.length_replicate, Int.toNat_natCast, past, back, Int.natCast_nonneg, and_self,
        ite_true, ite_false]
    | 0, _ + 1 => simp [glyphAt] at present
    | 1, _ + 1 => simp [glyphAt] at present
    | _ + 2, _ => simp [glyphAt] at present
  legible {first second _ _} firstSpelled secondSpelled same := by
    cases spelled_pair mark firstSpelled
    cases spelled_pair mark secondSpelled
    have left : first.1 = second.1 := by
      have cursors := congrArg (fun board : Board limits => board.pos.1) same
      exact Int.ofNat.inj (by simpa [QuestionLayout.render, endToEndLayout, firstSize, sizes] using cursors)
    have total : first.1 + first.2 = second.1 + second.2 :=
      row_determines mark (row := 0) (board := QuestionLayout.render _ _)
        (end_to_end_ink mark first) (same ▸ end_to_end_ink mark second)
    exact Prod.ext left (by omega)

/-- In tallies, two numbers side by side are already their sum, so addition takes no work. -/
theorem tallies_add_themselves (input : Nat × Nat) (board : Board limits)
    (sets : (endToEnd mark).Sets input board) : (endToEnd mark).Gives board (input.1 + input.2) := by
  obtain ⟨_, spelled, rfl⟩ := sets
  cases spelled_pair mark spelled
  exact gives_row mark (end_to_end_ink mark input)

/-- The two numbers in separate rows, and a third row that the sheet fills in by itself. -/
def filledInLayout (solution : Nat → Nat → Nat) : QuestionLayout limits :=
  ⟨fun measured site => if 0 ≤ site.1 then
      if site.2 = 0 then .glyph 0 0 site.1.toNat none else
      if site.2 = 1 then .glyph 1 0 site.1.toNat none else
      if site.2 = 2 ∧ site.1.toNat < solution (firstSize measured) (secondSize measured)
        then .mark (some mark) else .mark none else .mark none,
    fun _ => (0, 0)⟩

private theorem filled_in_ink (solution : Nat → Nat → Nat) (input : Nat × Nat) (x : Nat) :
    let board := (filledInLayout mark solution).render [[List.replicate input.1 mark], [List.replicate input.2 mark]]
    board.ink ((x : Int), 0) = (if x < input.1 then some mark else none) ∧
    board.ink ((x : Int), 1) = (if x < input.2 then some mark else none) ∧
    board.ink ((x : Int), 2) = (if x < solution input.1 input.2 then some mark else none) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [QuestionLayout.render, filledInLayout, Cell.shown, glyphAt, List.getElem?_replicate]
  · simp [QuestionLayout.render, filledInLayout, Cell.shown, glyphAt, List.getElem?_replicate]
  · by_cases less : x < solution input.1 input.2 <;>
      simp [QuestionLayout.render, filledInLayout, firstSize, secondSize, sizes, Cell.shown, less]

/-- A task set on that sheet, with the answer looked for in the third row. -/
def filledIn (solution : Nat → Nat → Nat) :
    Worksheet (compute solution ()) (content.question ()) (content.answer ())
      (fun _ => tallies mark) (fun _ => tallies mark) where
  question := filledInLayout mark solution
  answer := alongRow 2
  displays spelled := by
    cases spelled_pair mark spelled
    intro value word place present
    match value, word with
    | 0, 0 => exact ⟨((place : Int), 0), none, by simp [filledInLayout]⟩
    | 1, 0 => exact ⟨((place : Int), 1), none, by simp [filledInLayout]⟩
    | 0, _ + 1 => simp [glyphAt] at present
    | 1, _ + 1 => simp [glyphAt] at present
    | _ + 2, _ => simp [glyphAt] at present
  legible {first second _ _} firstSpelled secondSpelled same := by
    cases spelled_pair mark firstSpelled
    cases spelled_pair mark secondSpelled
    exact Prod.ext
      (row_determines mark (fun x => (filled_in_ink mark solution first x).1)
        (same ▸ fun x => (filled_in_ink mark solution second x).1))
      (row_determines mark (fun x => (filled_in_ink mark solution first x).2.1)
        (same ▸ fun x => (filled_in_ink mark solution second x).2.1))

/-- The length of a tally is the number, so a layout that uses lengths can draw any answer. The
definitions do not rule this out. The marks are not part of the notation. They are something
that whoever prints the sheet has to work out, and the question layout shows it openly. -/
theorem sheet_can_do_the_work (solution : Nat → Nat → Nat) (input : Nat × Nat) (board : Board limits)
    (sets : (filledIn mark solution).Sets input board) :
    (filledIn mark solution).Gives board (solution input.1 input.2) := by
  obtain ⟨_, spelled, rfl⟩ := sets
  cases spelled_pair mark spelled
  exact gives_row mark fun x => (filled_in_ink mark solution input x).2.2

/-- What is left when the learner has walked along one tally and then along another at right
angles to it, and written nothing. The rows below are ruled with marks, as on every such sheet. -/
def walked (a b : Nat) : Board limits where
  ink site :=
    if site.2 < 0 ∨ site.1 = -1 ∧ site.2 < b ∨ 0 ≤ site.1 ∧ site.1 < a then some mark else none
  pos := (a, b)

/-- The final cursor now holds both numbers. A layout that could compute with its position would
answer any question about them. One that measures from it cannot pick out even the single case
where both numbers are two. -/
theorem layout_cannot_compute (answer : AnswerLayout limits) :
    ¬ ∀ a b n : Nat, answer.Shows [[List.replicate n mark]] (walked mark a b) ↔
      n = if a = 2 ∧ b = 2 then 1 else 0 := by
  intro picks
  have shown := (picks 2 2 1).mpr rfl
  have differs : ∃ site cell, answer.Places (2, 2) site cell ∧
      cell.shown [[List.replicate 1 mark]] = some mark ∧ cell.shown [[List.replicate 0 mark]] ≠ some mark := by
    refine Classical.byContradiction fun none => ?_
    have same : ∀ site cell, answer.Places (2, 2) site cell →
        cell.shown [[List.replicate 1 mark]] = cell.shown [[List.replicate 0 mark]] := by
      intro site cell placed
      match cell with
      | .mark _ => rfl
      | .glyph 0 0 0 filler =>
        exact (Classical.byContradiction fun other => none ⟨site, _, placed, rfl, fun same => other same.symm⟩)
      | .glyph 0 0 (_ + 1) _ => simp [Cell.shown, glyphAt]
      | .glyph 0 (_ + 1) _ _ => simp [Cell.shown, glyphAt]
      | .glyph (_ + 1) _ _ _ => simp [Cell.shown, glyphAt]
    have zero := (picks 2 2 0).mp ⟨fun site cell placed => (shown.1 site cell placed).trans (same site cell placed), by
      intro value word place present
      match value, word with
      | 0, 0 => simp [glyphAt] at present
      | 0, _ + 1 => simp [glyphAt] at present
      | _ + 1, _ => simp [glyphAt] at present⟩
    simp at zero
  obtain ⟨⟨x, y⟩, cell, placed, one, zero⟩ := differs
  have inked := (shown.1 _ _ placed).trans one
  obtain ⟨⟨across, up⟩, entry⟩ := placed
  /- The same entry of the layout meets a mark for some other pair of numbers. -/
  have elsewhere : ∃ (a b : Nat) (x' y' : Int), ¬ (a = 2 ∧ b = 2) ∧
      across.measure a x' = across.measure 2 x ∧ up.measure b y' = up.measure 2 y ∧
      side a x' = side 2 x ∧ side b y' = side 2 y ∧ (walked mark a b).ink (x', y') = some mark := by
    have place : y < 0 ∨ x = -1 ∧ y < 2 ∨ 0 ≤ x ∧ x < 2 := by
      refine Classical.byContradiction fun outside => ?_
      cases (ite_eq_right outside).symm.trans inked
    by_cases ruled : y < 0
    · refine ⟨2, 1, x, match up with | .edge => y | .cursor => y - 1, by omega, rfl, ?_, rfl, ?_, ?_⟩ <;>
        cases up <;> simp only [Origin.measure, side, walked]
      all_goals repeat' split
      all_goals first | rfl | omega
    · rcases place with below | ⟨rfl, less⟩ | inRow
      · exact absurd below ruled
      · refine ⟨2, 3, -1, match up with | .edge => y | .cursor => y + 1, by omega, rfl, ?_, rfl, ?_, ?_⟩ <;>
          cases up <;> simp only [Origin.measure, side, walked]
        all_goals repeat' split
        all_goals first | rfl | omega | (simp only [true_and] at *; omega)
      · refine ⟨3, 2, match across with | .edge => x | .cursor => x + 1, y, by omega, ?_, rfl, ?_, rfl, ?_⟩ <;>
          cases across <;> simp only [Origin.measure, side, walked]
        all_goals repeat' split
        all_goals first | rfl | omega
  obtain ⟨a, b, x', y', other, mx, my, sx, sy, marked⟩ := elsewhere
  have there := ((picks a b 0).mpr (ite_eq_right other).symm).1 (x', y') cell
    ⟨(across, up), by simpa only [walked, mx, my, sx, sy] using entry⟩
  exact zero (there.symm.trans marked)

end Ink.WorksheetExamples
