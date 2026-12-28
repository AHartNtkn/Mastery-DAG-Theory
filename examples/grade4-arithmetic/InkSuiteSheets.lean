import InkSuiteQuestions
import InkSuiteAnswers

/-! The Grade 4 tasks on worksheets that anyone can read. A sheet says what is printed and where the
answer goes. It says nothing about how the work is done.

Finding all factors of a number is left out. Its written procedure marks the factors where it meets
them among the trial divisions, in rows that are not evenly spaced, and never lists them. A sheet
would need a last step that writes the list. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal

/-- Every task except listing all factors. -/
abbrev Tag := {tag : Suite.Tag // tag ≠ .factors}

abbrev Input (tag : Tag) := Suite.Input tag.val
abbrev Answer (tag : Tag) := Suite.Answer tag.val
def tasks (tag : Tag) : Task (Input tag) (Answer tag) := Suite.tasks tag.val

def answers : Tag → AnswerLayout limits
  | ⟨.add, _⟩ => Answers.add.layout
  | ⟨.subtract, _⟩ => Answers.subtract.layout
  | ⟨.multiply, _⟩ => Answers.multiply.layout
  | ⟨.divmod, _⟩ => Answers.divmod.layout
  | ⟨.compare, _⟩ => Answers.compare.layout
  | ⟨.roundToPlace, _⟩ => Answers.roundToPlace.layout
  | ⟨.evalExpr, _⟩ => Answers.evalExpr.layout
  | ⟨.isPrime, _⟩ => primeTracks
  | ⟨.gcd, _⟩ => Answers.gcd.layout
  | ⟨.lcm, _⟩ => Answers.lcm.layout
  | ⟨.reduceFraction, _⟩ => Answers.reduceFraction.layout
  | ⟨.compareFraction, _⟩ => Answers.compareFraction.layout
  | ⟨.addFraction, _⟩ => Answers.addFraction.layout
  | ⟨.subtractFraction, _⟩ => Answers.subtractFraction.layout
  | ⟨.multiplyFractionWhole, _⟩ => Answers.multiplyFractionWhole.layout
  | ⟨.improperToMixed, _⟩ => Answers.improperToMixed.layout
  | ⟨.mixedToImproper, _⟩ => Answers.mixedToImproper.layout
  | ⟨.fractionToDecimal, _⟩ => decimalTracks
  | ⟨.decimalToFraction, _⟩ => Answers.decimalToFraction.layout
  | ⟨.compareDecimal, _⟩ => Answers.compareDecimal.layout
  | ⟨.placeValue, _⟩ => Answers.placeValue.layout
  | ⟨.factors, absent⟩ => absurd rfl absent

/-- What the questions and answers are about. -/
def content : Content Input Answer where
  Kind := Kind
  Value := Value
  question tag := ask tag.val
  answer tag := reply tag.val

theorem spells_athome {values : List (Sigma Value)} {written : List (Words limits)} :
    Spells (fun kind => style kind (homeStyle kind)) values written ↔ written = values.map write := by
  rw [show (fun kind => style kind (homeStyle kind)) = home from funext style_home]
  exact spells_home

/-- The sheet of a task: its question in home notations, and its answer along straight tracks. -/
def sheet (tag : Tag) : Worksheet (tasks tag) (content.question tag) (content.answer tag)
    (fun kind => style kind (homeStyle kind)) (fun kind => style kind (answered tag.val kind)) where
  question := (asked tag.val).layout
  answer := answers tag
  displays {input written} spelled := by
    cases spells_athome.mp spelled
    exact (asked tag.val).displays input
  legible {first second one other} spelledFirst spelledSecond same := by
    cases spells_athome.mp spelledFirst
    cases spells_athome.mp spelledSecond
    exact Joint.display_injective tag.val
      (((asked tag.val).prints first).symm.trans (same.trans ((asked tag.val).prints second)))

/-- The boards of a sheet are exactly the printed worksheets of the suite. -/
theorem sets_iff (tag : Tag) (input : Input tag) (board : Board limits) :
    (sheet tag).Sets input board ↔ Joint.display tag.val input = board := by
  constructor
  · rintro ⟨written, spelled, rfl⟩
    cases spells_athome.mp spelled
    exact ((asked tag.val).prints input).symm
  · rintro rfl
    exact ⟨_, spells_athome.mpr rfl, (asked tag.val).prints input⟩

/-- A mark from the trial search, to be written again as the one usual mark for yes or no. -/
def truthSheet : RewritingSheet (Value := Bool) ⟨true⟩ workedTruth (home .truth) where
  question := ⟨fun _ site => if site = (0, 0) then .glyph 0 0 0 none else .mark none, fun _ => (0, 0)⟩
  answer := tracks [wordTrack (.edge, .edge) (1, 0) (2, 0) (1, 0)]
  displays {value written} spelled := by
    match written, spelled with
    | [words], ⟨writes, _⟩ =>
      intro index word place present
      refine ⟨(0, 0), none, ?_⟩
      have single : ∃ mark, words = [[mark]] := by
        cases value with
        | true => exact ⟨_, writes⟩
        | false => rcases writes with same | same <;> exact ⟨_, same⟩
      obtain ⟨mark, rfl⟩ := single
      match index, word, place with
      | 0, 0, 0 => rfl
      | 0, 0, _ + 1 => simp [glyphAt] at present
      | 0, _ + 1, _ => simp [glyphAt] at present
      | _ + 1, _, _ => simp [glyphAt] at present
  legible {first second one other} spelledFirst spelledSecond same := by
    match one, other, spelledFirst, spelledSecond with
    | [_], [_], ⟨writes, _⟩, ⟨writesOther, _⟩ =>
      have single (value : Bool) {words : Words limits} (writes : workedTruth.writes value words) :
          ∃ mark, words = [[mark]] := by
        cases value with
        | true => exact ⟨_, writes⟩
        | false => rcases writes with same | same <;> exact ⟨_, same⟩
      obtain ⟨mark, rfl⟩ := single _ writes
      obtain ⟨markOther, rfl⟩ := single _ writesOther
      have cell := congrArg (fun board : Board limits => board.ink (0, 0)) same
      have marks : some mark = some markOther := cell
      cases marks
      exact workedTruth.readable writes writesOther

theorem home_definite (kind : Kind) {value : Value kind} {first second : Words limits}
    (one : (style kind (homeStyle kind)).writes value first)
    (other : (style kind (homeStyle kind)).writes value second) : first = second := by
  rw [style_home] at one other
  exact Eq.trans one (Eq.symm other)

/-- Every worksheet of the suite. Primality is the one task answered in marks that are not the usual
ones, so rewriting those is something to teach. -/
def presentation : Presentation limits tasks content where
  Style := Style
  style := style
  home := homeStyle
  definite kind {value first second} one other := by
    exact home_definite kind one other
  asked _ := homeStyle
  answered tag := answered tag.val
  sheet := sheet
  inhabited kind _ _ := match kind with
    | .number => ⟨(0 : Nat)⟩
    | .places => ⟨⟨.tenths, ⟨0, by decide⟩⟩⟩
    | .order => ⟨Ordering.eq⟩
    | .truth => ⟨true⟩
    | .expression => ⟨Expr.literal 0⟩
  fromHome _ _ different used := absurd used.choose_spec.symm different
  toHome kind other different _ := match kind, other with
    | .truth, true => truthSheet
    | .truth, false => absurd rfl different
    | .number, () | .places, () | .order, () | .expression, () => absurd rfl different

end Grade4.InkSuite
