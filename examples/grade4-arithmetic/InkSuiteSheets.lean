import InkSuiteQuestions
import InkSuiteAnswers

/-! The Grade 4 tasks, except listing all factors, on worksheets that anyone can read.

An answer has to be written out in one place, and the factors worksheet only marks each factor where
it turns up among the trial divisions.

No sheet prints a computed answer, but each sets its question out for a particular way of working,
and that is help. A decimal to be written as a fraction comes without its point, its digits already
in one row. A mixed number comes as a multiplication with the remainder carried in, and an improper
fraction as a division. Decimals to be compared are lined up. The first trial divisor of a primality
test is printed. An expression comes in postfix, with its order of operations settled. A sheet
that compares fractions has an equals sign printed where the verdicts start, so a learner who knows
that they are equal need only point to it. Anyone who compares organizations on these sheets has to
argue that a learner would really have this help. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal

/-- Every task except listing all factors. -/
abbrev Tag := {tag : Suite.Tag // tag ≠ .factors}

abbrev Input (tag : Tag) := Suite.Input tag.val
abbrev Answer (tag : Tag) := Suite.Answer tag.val
def tasks (tag : Tag) : Task (Input tag) (Answer tag) := Suite.tasks tag.val

/-- The layouts that agree with a checked reader of home notations. -/
def readings : (tag : Suite.Tag) → tag ≠ .factors → tag ≠ .isPrime → tag ≠ .fractionToDecimal → Answered tag
  | .add, _, _, _ => Answers.add
  | .subtract, _, _, _ => Answers.subtract
  | .multiply, _, _, _ => Answers.multiply
  | .divmod, _, _, _ => Answers.divmod
  | .compare, _, _, _ => Answers.compare
  | .roundToPlace, _, _, _ => Answers.roundToPlace
  | .evalExpr, _, _, _ => Answers.evalExpr
  | .gcd, _, _, _ => Answers.gcd
  | .lcm, _, _, _ => Answers.lcm
  | .reduceFraction, _, _, _ => Answers.reduceFraction
  | .compareFraction, _, _, _ => Answers.compareFraction
  | .addFraction, _, _, _ => Answers.addFraction
  | .subtractFraction, _, _, _ => Answers.subtractFraction
  | .multiplyFractionWhole, _, _, _ => Answers.multiplyFractionWhole
  | .improperToMixed, _, _, _ => Answers.improperToMixed
  | .mixedToImproper, _, _, _ => Answers.mixedToImproper
  | .decimalToFraction, _, _, _ => Answers.decimalToFraction
  | .compareDecimal, _, _, _ => Answers.compareDecimal
  | .placeValue, _, _, _ => Answers.placeValue
  | .factors, absent, _, _ => absurd rfl absent
  | .isPrime, _, absent, _ => absurd rfl absent
  | .fractionToDecimal, _, _, absent => absurd rfl absent

def answers : Tag → AnswerLayout limits
  | ⟨.add, _⟩ => Answers.add.layout
  | ⟨.subtract, _⟩ => Answers.subtract.layout
  | ⟨.multiply, _⟩ => Answers.multiply.layout
  | ⟨.divmod, _⟩ => Answers.divmod.layout
  | ⟨.compare, _⟩ => Answers.compare.layout
  | ⟨.roundToPlace, _⟩ => Answers.roundToPlace.layout
  | ⟨.evalExpr, _⟩ => Answers.evalExpr.layout
  | ⟨.gcd, _⟩ => Answers.gcd.layout
  | ⟨.lcm, _⟩ => Answers.lcm.layout
  | ⟨.reduceFraction, _⟩ => Answers.reduceFraction.layout
  | ⟨.compareFraction, _⟩ => Answers.compareFraction.layout
  | ⟨.addFraction, _⟩ => Answers.addFraction.layout
  | ⟨.subtractFraction, _⟩ => Answers.subtractFraction.layout
  | ⟨.multiplyFractionWhole, _⟩ => Answers.multiplyFractionWhole.layout
  | ⟨.improperToMixed, _⟩ => Answers.improperToMixed.layout
  | ⟨.mixedToImproper, _⟩ => Answers.mixedToImproper.layout
  | ⟨.decimalToFraction, _⟩ => Answers.decimalToFraction.layout
  | ⟨.compareDecimal, _⟩ => Answers.compareDecimal.layout
  | ⟨.placeValue, _⟩ => Answers.placeValue.layout
  | ⟨.isPrime, _⟩ => primeTracks
  | ⟨.fractionToDecimal, _⟩ => decimalTracks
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

/-- What the checked reader finds on a finished board is the answer that the sheet gives. -/
theorem gives_of_readout {tag : Suite.Tag} (listed : tag ≠ .factors) (home : tag ≠ .isPrime)
    (apart : tag ≠ .fractionToDecimal) {board : Board limits} {answer : Suite.Answer tag}
    (found : Joint.readout tag board = some answer) (ends : (readings tag listed home apart).ends board) :
    (sheet ⟨tag, listed⟩).Gives board answer := by
  have shown : Shown tag (answers ⟨tag, listed⟩) board answer := by
    have shown := (readings tag listed home apart).shows found ends
    cases tag <;> first | exact shown | contradiction
  have styles : answered tag = homeStyle := by
    funext kind
    cases tag <;> first | contradiction | (cases kind <;> rfl)
  have spells (other : Suite.Answer tag) (written : List (Words limits)) :
      Spells (fun kind => style kind (answered tag kind)) (reply tag other) written ↔
        written = (reply tag other).map write := by rw [styles]; exact spells_athome
  refine ⟨⟨_, (spells answer _).mpr rfl, (shown answer).mpr rfl⟩, fun other written spelled shows => ?_⟩
  cases (spells other written).mp spelled
  exact (shown other).mp shows

theorem prime_gives {board : Board limits} {answer : Bool} (found : InkFactors.readPrime board = some answer)
    (blank : InkDecimal.read board (-2) (board.pos.2 + 3) = none) :
    (sheet ⟨.isPrime, by decide⟩).Gives board answer := by
  obtain ⟨⟨words, writes, shows⟩, only⟩ := prime_shown found blank
  refine ⟨⟨[words], ⟨writes, trivial⟩, shows⟩, fun other written spelled given => ?_⟩
  match written, spelled with
  | [words], ⟨writes, _⟩ => exact only other words writes given

/-- The marks for yes and no are single marks. -/
theorem workedTruth_mark {value : Bool} {words : Words limits} (writes : workedTruth.writes value words) :
    ∃ mark, words = [[mark]] := by
  cases value with
  | true => exact ⟨_, writes⟩
  | false => rcases writes with same | same <;> exact ⟨_, same⟩

/-- A mark from the trial search, to be written again as the one usual mark for yes or no. -/
def truthSheet : RewritingSheet (Value := Bool) ⟨true⟩ workedTruth (home .truth) where
  question := ⟨fun _ site => if site = (0, 0) then .glyph 0 0 0 none else .mark none, fun _ => (0, 0)⟩
  answer := tracks [wordTrack (.edge, .edge) (1, 0) (2, 0) (1, 0)]
  displays {value written} spelled := by
    match written, spelled with
    | [words], ⟨writes, _⟩ =>
      intro index word place present
      refine ⟨(0, 0), none, ?_⟩
      obtain ⟨mark, rfl⟩ := workedTruth_mark writes
      match index, word, place with
      | 0, 0, 0 => rfl
      | 0, 0, _ + 1 => simp [glyphAt] at present
      | 0, _ + 1, _ => simp [glyphAt] at present
      | _ + 1, _, _ => simp [glyphAt] at present
  legible {first second one other} spelledFirst spelledSecond same := by
    match one, other, spelledFirst, spelledSecond with
    | [_], [_], ⟨writes, _⟩, ⟨writesOther, _⟩ =>
      obtain ⟨mark, rfl⟩ := workedTruth_mark writes
      obtain ⟨markOther, rfl⟩ := workedTruth_mark writesOther
      have cell := congrArg (fun board : Board limits => board.ink (0, 0)) same
      have marks : some mark = some markOther := cell
      cases marks
      exact workedTruth.readable writes writesOther

theorem home_definite (kind : Kind) {value : Value kind} {first second : Words limits}
    (one : (style kind (homeStyle kind)).writes value first)
    (other : (style kind (homeStyle kind)).writes value second) : first = second := by
  rw [style_home] at one other
  exact Eq.trans one (Eq.symm other)

/-- The worksheets of every task except listing all factors. Primality is the one task answered in marks that are not the usual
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
