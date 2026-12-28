import InkMachine
import TaskContract

/-! How a mastery DAG writes the questions and answers of a task.

A task says which values a question gives and which values an answer gives. Each DAG chooses
how to write them and where on the board they go. An answer layout is not a function that reads
answers. It places the glyphs of a written answer, and it cannot compute with the position of the
learner's cursor. What a question layout adds to the written values, and what a notation puts
into a writing, are left for the DAG's author to justify. -/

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

/-- One cell of a layout: a mark that belongs to the sheet, or a glyph of a written value, with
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
them. Marks, and any use made of the lengths, are the sheet's own contribution. No condition here
limits what they can give away. The author of the DAG has to show that they are help a learner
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

def Origin.measure (origin : Origin) (cursor coordinate : Int) : Int :=
  match origin with
  | .edge => coordinate
  | .cursor => coordinate - cursor

/-- On which side of the cursor a coordinate lies. -/
def side (cursor coordinate : Int) : Ordering :=
  if coordinate < cursor then .lt else if cursor < coordinate then .gt else .eq

/-- An answer layout says which cells hold the glyphs of an answer. On each axis it measures a
cell from the sheet's edge or from the final cursor, and it sees on which side of the cursor the
cell lies. A learner can therefore show where an answer starts or stops. The layout never sees the
cursor's position itself, since a layout that did could work the answer out from it. It is told
nothing about the answer either. A cell with no entry is ignored. -/
abbrev AnswerLayout (limits : Limits) :=
  Origin × Origin → Site → Ordering × Ordering → Option (Cell limits)

/-- The layout places this cell of the answer at this site, by one of its ways of measuring. -/
def AnswerLayout.Places (layout : AnswerLayout limits) (cursor site : Site) (cell : Cell limits) : Prop :=
  ∃ origins : Origin × Origin,
    layout origins (origins.1.measure cursor.1 site.1, origins.2.measure cursor.2 site.2)
      (side cursor.1 site.1, side cursor.2 site.2) = some cell

/-- A board shows a written answer when every cell that the layout places agrees and every glyph
of the answer has a cell. -/
def AnswerLayout.Shows (layout : AnswerLayout limits) (written : List (Words limits))
    (board : Board limits) : Prop :=
  (∀ site cell, layout.Places board.pos site cell → board.ink site = cell.shown written) ∧
  Displays (layout.Places board.pos) written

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
including loose ones. It then has to teach rewriting between each of them and the home notation,
since nothing converts a value for the learner between tasks. -/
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
  fromHome : ∀ kind other different,
    RewritingSheet (inhabited kind other different) (style kind (home kind)) (style kind other)
  toHome : ∀ kind other different,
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
