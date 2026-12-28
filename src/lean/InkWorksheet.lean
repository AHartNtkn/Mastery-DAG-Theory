import InkMachine
import TaskContract

/-! How a mastery DAG writes the questions and answers of a task.

A task says which values a question gives and which values an answer gives. Each DAG chooses
how to write them and where on the board they go. An answer is read as written text: evenly spaced
glyphs that start at the edge of the sheet or at the learner's cursor and end at the first blank.
What a question layout adds to the written values, and what a notation puts into a writing, are
left for the DAG's author to justify. -/

set_option autoImplicit false

namespace Ink

open Contracts

variable {limits : Limits}

/-- A written value is a list of words, each a list of glyphs. -/
abbrev Words (limits : Limits) := List (List (Glyph limits))

/-- A way of writing values. A value may have several writings, such as a sum left unevaluated,
but no writing stands for two values. -/
structure Notation (limits : Limits) (Value : Type) where
  writes : Value → Words limits → Prop
  writable : ∀ value, ∃ words, writes value words
  readable : ∀ {first second words}, writes first words → writes second words → first = second

/-- One cell of a question layout: a mark that belongs to the sheet, or a glyph of a written value, with
what the cell holds when the word is too short to reach it. -/
inductive Cell (limits : Limits) where
  | mark (content : Option (Glyph limits))
  | glyph (value word place : Nat) (filler : Option (Glyph limits))

def glyphAt (written : List (Words limits)) (value word place : Nat) : Option (Glyph limits) :=
  ((written.getD value []).getD word [])[place]?

/-- What a cell holds once the values are written in. -/
def Cell.shown (written : List (Words limits)) : Cell limits → Option (Glyph limits)
  | .mark content => content
  | .glyph value word place filler => (glyphAt written value word place).or filler

/-- Every glyph of the written values has a cell. -/
def Displays (holds : Site → Cell limits → Prop) (written : List (Words limits)) : Prop :=
  ∀ value word place, (glyphAt written value word place).isSome →
    ∃ site filler, holds site (.glyph value word place filler)

/-- The length of every word of every written value. -/
abbrev Sizes := List (List Nat)

def sizes (written : List (Words limits)) : Sizes := written.map (List.map List.length)

/-- A question layout knows the lengths of the words it has to place, and nothing else about
them. Marks, repeated glyphs, and any use made of the lengths are the sheet's own contribution. No
condition here limits what they can give away. The author of the DAG has to show that they are help a learner
would really be given. -/
structure QuestionLayout (limits : Limits) where
  cell : Sizes → Site → Cell limits
  cursor : Sizes → Site

def QuestionLayout.render (layout : QuestionLayout limits) (written : List (Words limits)) :
    Board limits where
  ink := fun site => (layout.cell (sizes written) site).shown written
  pos := layout.cursor (sizes written)

/-- Where a coordinate is measured from: the fixed edge of the sheet, or the learner's final
cursor. -/
inductive Origin where
  | edge
  | cursor

def Origin.start (origin : Origin) (cursor : Int) : Int :=
  match origin with
  | .edge => 0
  | .cursor => cursor

/-- How the words of one value are read off a sheet. The cells of a word are evenly spaced after
the first one, which may stand apart, as a final carry does. Further words, if the track has room
for them, are evenly spaced too. A word can be read from either end, and either end may be padded
with a fixed glyph. Nobody tells the reader how many words there are, how long a word is, how much
padding it has, or where the cursor stands. -/
structure Track (limits : Limits) where
  origin : Origin × Origin
  first : Site
  second : Site
  step : Site
  word : Option Site
  backward : Bool
  before : Option (Glyph limits)
  after : Option (Glyph limits)

/-- The cell at the given place of the given word. -/
def Track.site (track : Track limits) (cursor : Site) (word place : Nat) : Site :=
  let along : Site := match place with
    | 0 => track.first
    | place + 1 => (track.second.1 + place * track.step.1, track.second.2 + place * track.step.2)
  let apart := track.word.getD (0, 0)
  (track.origin.1.start cursor.1 + (word * apart.1 + along.1),
    track.origin.2.start cursor.2 + (word * apart.2 + along.2))

/-- The text along a word's cells, up to the first blank. -/
def Track.Text (track : Track limits) (board : Board limits) (word : Nat) (text : List (Glyph limits)) : Prop :=
  ∀ place, place ≤ text.length → board.ink (track.site board.pos word place) = text[place]?

def padding : Option (Glyph limits) → Nat → List (Glyph limits)
  | none, _ => []
  | some filler, count => List.replicate count filler

def Track.Padded (track : Track limits) (text glyphs : List (Glyph limits)) : Prop :=
  ∃ before after, text = padding track.before before ++ glyphs ++ padding track.after after

/-- The board shows these glyphs as the given word. -/
def Track.Reads (track : Track limits) (board : Board limits) (word : Nat)
    (glyphs : List (Glyph limits)) : Prop :=
  ∃ text, track.Text board word text ∧
    track.Padded (if track.backward then text.reverse else text) glyphs

/-- The board shows this writing of a value: its words in turn, and then an empty word. A track
without room for further words shows at most one. -/
def Track.Shows (track : Track limits) (board : Board limits) (words : Words limits) : Prop :=
  match track.word with
  | none => words.length ≤ 1 ∧ track.Reads board 0 (words.getD 0 [])
  | some _ => ∀ word, word ≤ words.length → track.Reads board word (words.getD word [])

theorem Track.shows_single {track : Track limits} {board : Board limits} {glyphs : List (Glyph limits)} :
    track.Shows board [glyphs] ↔
      track.Reads board 0 glyphs ∧ (track.word ≠ none → track.Reads board 1 []) := by
  unfold Track.Shows
  cases track.word with
  | none => exact ⟨fun shows => ⟨shows.2, fun other => absurd rfl other⟩,
      fun read => ⟨Nat.le_refl _, read.1⟩⟩
  | some _ =>
    refine ⟨fun every => ⟨every 0 (Nat.zero_le _), fun _ => every 1 (Nat.le_refl _)⟩, fun read word within => ?_⟩
    match word with
    | 0 => exact read.1
    | 1 => exact read.2 (by simp)
    | _ + 2 => exact absurd within (by simp)

theorem Track.Text.unique {track : Track limits} {board : Board limits} {word : Nat}
    {first second : List (Glyph limits)} (one : track.Text board word first)
    (other : track.Text board word second) : first = second := by
  have least : ∀ {first second : List (Glyph limits)}, track.Text board word first →
      track.Text board word second → first.length ≤ second.length := by
    intro first second one other
    refine Nat.le_of_not_lt fun less => ?_
    have same := (one _ (Nat.le_of_lt less)).symm.trans (other _ (Nat.le_refl _))
    rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem less] at same
    cases same
  have length := Nat.le_antisymm (least one other) (least other one)
  refine List.ext_getElem? fun place => ?_
  by_cases inside : place ≤ first.length
  · exact (one _ inside).symm.trans (other _ (length ▸ inside))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- An answer layout has a track for each value of an answer. -/
abbrev AnswerLayout (limits : Limits) := Nat → Option (Track limits)

/-- A board shows a written answer when each value can be read along its track. If there is a
track for a further value, it shows nothing. -/
def AnswerLayout.Shows (layout : AnswerLayout limits) (written : List (Words limits))
    (board : Board limits) : Prop :=
  ∀ value, value ≤ written.length →
    match layout value with
    | none => value = written.length
    | some track => track.Shows board (written.getD value [])

/-- Two boards that look alike from the edge and from their cursors show the same answers. -/
theorem AnswerLayout.shows_congr (layout : AnswerLayout limits) {written : List (Words limits)}
    {board other : Board limits}
    (alike : ∀ (origin : Origin × Origin) (x y : Int),
      board.ink (origin.1.start board.pos.1 + x, origin.2.start board.pos.2 + y) =
        other.ink (origin.1.start other.pos.1 + x, origin.2.start other.pos.2 + y))
    (shows : layout.Shows written board) : layout.Shows written other := by
  have reads : ∀ (track : Track limits) word glyphs, track.Reads board word glyphs →
      track.Reads other word glyphs := by
    rintro track word glyphs ⟨text, along, padded⟩
    exact ⟨text, fun place inside => (alike track.origin _ _).symm.trans (along place inside), padded⟩
  intro value inside
  have here := shows value inside
  revert here
  cases layout value with
  | none => exact id
  | some track =>
    dsimp only [Track.Shows]
    cases track.word with
    | none => exact fun shows => ⟨shows.1, reads _ _ _ shows.2⟩
    | some _ => exact fun every word within => reads _ _ _ (every word within)

/-- The values that questions and answers are about. They come with the tasks and say nothing
about how anything is written. The values of a question have to determine the question, and
those of an answer the answer, or no sheet can present them. A composite value, such as an
expression or a list of factors, can be one value or be listed as its parts. Listed parts are
written separately, so none of them can carry a result that depends on the others. A value kept
whole leaves a DAG free to choose a notation for the whole. -/
structure Content {Tag : Type} (Input Output : Tag → Type) where
  Kind : Type
  Value : Kind → Type
  question : ∀ tag, Input tag → List (Sigma Value)
  answer : ∀ tag, Output tag → List (Sigma Value)

/-- The words write the listed values in order. -/
def Spells {Kind : Type} {Value : Kind → Type} (styles : ∀ kind, Notation limits (Value kind)) :
    List (Sigma Value) → List (Words limits) → Prop
  | [], [] => True
  | value :: values, words :: written =>
      (styles value.1).writes value.2 words ∧ Spells styles values written
  | _, _ => False

theorem spells_exists {Kind : Type} {Value : Kind → Type}
    (styles : ∀ kind, Notation limits (Value kind)) :
    ∀ values : List (Sigma Value), ∃ written, Spells styles values written
  | [] => ⟨[], trivial⟩
  | value :: values => by
    obtain ⟨words, writes⟩ := (styles value.1).writable value.2
    obtain ⟨written, rest⟩ := spells_exists styles values
    exact ⟨words :: written, writes, rest⟩

/-- A task written out: where its question and its answer go, on a sheet from which the
question can be recovered. -/
structure Worksheet {Kind : Type} {Value : Kind → Type} {Input Output : Type}
    (task : Task Input Output) (ask : Input → List (Sigma Value)) (reply : Output → List (Sigma Value))
    (asked answered : ∀ kind, Notation limits (Value kind)) where
  question : QuestionLayout limits
  answer : AnswerLayout limits
  displays : ∀ {input written}, Spells asked (ask input) written →
    Displays (fun site cell => question.cell (sizes written) site = cell) written
  legible : ∀ {first second firstWritten secondWritten},
    Spells asked (ask first) firstWritten → Spells asked (ask second) secondWritten →
      question.render firstWritten = question.render secondWritten → first = second

namespace Worksheet

variable {Kind : Type} {Value : Kind → Type} {Input Output : Type}
  {task : Task Input Output} {ask : Input → List (Sigma Value)} {reply : Output → List (Sigma Value)}
  {asked answered : ∀ kind, Notation limits (Value kind)}
  (sheet : Worksheet task ask reply asked answered)

/-- The board sets the question when some writing of it, laid out, gives that board. -/
def Sets (input : Input) (board : Board limits) : Prop :=
  ∃ written, Spells asked (ask input) written ∧ sheet.question.render written = board

/-- The board gives the answer when it shows a writing of it and of no other answer. -/
def Gives (board : Board limits) (output : Output) : Prop :=
  (∃ written, Spells answered (reply output) written ∧ sheet.answer.Shows written board) ∧
  ∀ other written, Spells answered (reply other) written → sheet.answer.Shows written board →
    other = output

open Classical in
/-- Every writing of every question is a legal sheet. A submission is read as the one answer that
it gives, if there is one. -/
noncomputable def representation : Representation task (Board limits) (Board limits) where
  valid board := ∃ input, sheet.Sets input board
  abstractInput board := board.property.choose
  covers input := by
    obtain ⟨written, spelled⟩ := spells_exists asked (ask input)
    have valid : ∃ other, sheet.Sets other (sheet.question.render written) := ⟨input, written, spelled, rfl⟩
    obtain ⟨other, otherSpelled, same⟩ := valid.choose_spec
    exact ⟨⟨_, valid⟩, sheet.legible otherSpelled spelled same⟩
  abstractOutput board := if given : ∃ output, sheet.Gives board output then some given.choose else none

/-- A legal sheet stands for the question it sets. -/
theorem abstractInput_eq (display : sheet.representation.ValidDisplay) {input : Input}
    (sets : sheet.Sets input display.val) : sheet.representation.abstractInput display = input := by
  obtain ⟨written, spelled, same⟩ := sets
  obtain ⟨other, otherSpelled, otherSame⟩ := display.property.choose_spec
  exact sheet.legible otherSpelled spelled (otherSame.trans same.symm)

/-- A submission is read as the answer that it gives. -/
theorem abstractOutput_eq {board : Board limits} {output : Output} (gives : sheet.Gives board output) :
    sheet.representation.abstractOutput board = some output := by
  have given : ∃ output, sheet.Gives board output := ⟨output, gives⟩
  refine (dite_eq_left given).trans (congrArg some ?_)
  obtain ⟨written, spelled, shown⟩ := given.choose_spec.1
  exact gives.2 _ written spelled shown

theorem gives_of_abstractOutput {board : Board limits} {output : Output}
    (read : sheet.representation.abstractOutput board = some output) : sheet.Gives board output := by
  classical
  by_cases given : ∃ output, sheet.Gives board output
  · exact Option.some.inj ((dite_eq_left given).symm.trans read) ▸ given.choose_spec
  · cases (dite_eq_right given).symm.trans read

end Worksheet

/-- Rewrite a value without changing it. -/
def rewriting {Value : Type} (inhabited : Nonempty Value) : Task Value Value :=
  ⟨inhabited, fun given written => written = given, fun given => ⟨given, rfl⟩⟩

/-- A sheet that gives a value in one notation and asks for it in another. -/
abbrev RewritingSheet {Value : Type} (inhabited : Nonempty Value)
    (source target : Notation limits Value) :=
  Worksheet (Kind := Unit) (Value := fun _ => Value) (rewriting inhabited)
    (fun value => [⟨(), value⟩]) (fun value => [⟨(), value⟩]) (fun _ => source) (fun _ => target)

/-- How a DAG writes a family of tasks. Each kind of value has a home notation, in which a value
has exactly one writing. That writing can still leave work to whoever reads it, or carry work
already done, as prime factors do. The effect is visible only in the tasks that read or write
values of that kind. The DAG may use other notations as well and choose among them task by task,
including loose ones. Nothing converts a value for the learner, so it then has to teach rewriting
from the home notation into one that its questions use, and back from one that its answers use.
Each task can then be done from start to finish in the home notations. -/
structure Presentation (limits : Limits) {Tag : Type} {Input Output : Tag → Type}
    (tasks : ∀ tag, Task (Input tag) (Output tag)) (content : Content Input Output) where
  Style : content.Kind → Type
  style : ∀ kind, Style kind → Notation limits (content.Value kind)
  home : ∀ kind, Style kind
  definite : ∀ kind {value first second}, (style kind (home kind)).writes value first →
    (style kind (home kind)).writes value second → first = second
  asked : Tag → ∀ kind, Style kind
  answered : Tag → ∀ kind, Style kind
  sheet : ∀ tag, Worksheet (tasks tag) (content.question tag) (content.answer tag)
    (fun kind => style kind (asked tag kind)) (fun kind => style kind (answered tag kind))
  inhabited : ∀ kind (other : Style kind), other ≠ home kind → Nonempty (content.Value kind)
  fromHome : ∀ kind other different, (∃ tag, asked tag kind = other) →
    RewritingSheet (inhabited kind other different) (style kind (home kind)) (style kind other)
  toHome : ∀ kind other different, (∃ tag, answered tag kind = other) →
    RewritingSheet (inhabited kind other different) (style kind other) (style kind (home kind))

/-- The boards on which a presentation sets a task, and how it reads the submissions. -/
noncomputable def Presentation.representations {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
    (presentation : Presentation limits tasks content) (tag : Tag) :
    Representation (tasks tag) (Board limits) (Board limits) :=
  (presentation.sheet tag).representation

/-- A presentation with one notation for each kind of value has no rewriting to teach. -/
def Presentation.single {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
    (notations : ∀ kind, Notation limits (content.Value kind))
    (definite : ∀ kind {value first second}, (notations kind).writes value first →
      (notations kind).writes value second → first = second)
    (sheet : ∀ tag, Worksheet (tasks tag) (content.question tag) (content.answer tag) notations notations) :
    Presentation limits tasks content where
  Style _ := Unit
  style kind _ := notations kind
  home _ := ()
  definite := definite
  asked _ _ := ()
  answered _ _ := ()
  sheet := sheet
  inhabited _ _ different := (different rfl).elim
  fromHome _ _ different := (different rfl).elim
  toHome _ _ different := (different rfl).elim

end Ink
