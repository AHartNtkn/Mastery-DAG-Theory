import Filling
import Programs
import InkWorksheet

/-! Paper and mind as the model of computation for mastery DAGs.

A skill contributes a list of steps. A program is all the steps that its skills contribute, and each step applies wherever its
situation holds, whichever skill it came from. No skill mentions another. -/

set_option autoImplicit false

namespace Ink

open Contracts Mastery

variable {limits : Limits} {Tag : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {content : Content Input Output}

/-- The question sheets as pages of marks. The learner's marks include the glyphs that questions and answers are written in,
and can include others for the work in between. -/
structure Drawing (presentation : Presentation limits tasks content) (Mark : Type) [DecidableEq Mark] where
  mark : Glyph limits → Mark
  distinct : ∀ {first second}, mark first = mark second → first = second
  page : ∀ tag, Input tag → Page Mark
  drawn : ∀ tag {input board}, (presentation.sheet tag).Sets input board → ∀ site, (page tag input).at site = (board.ink site).map mark

namespace Drawing

variable {presentation : Presentation limits tasks content} {Mark : Type} [DecidableEq Mark] (drawing : Drawing presentation Mark)

/-- These are the steps that the program is made of. -/
def Lists (program : Step Mark → Prop) (all : List (Step Mark)) : Prop := ∀ step, step ∈ all ↔ program step

/-- The page that is left gives a right answer, read the way that the sheet says. -/
def Answers (tag : Tag) (input : Input tag) (page : Page Mark) : Prop :=
  ∀ start, (presentation.sheet tag).Sets input start → ∃ board : Board limits, board.pos = start.pos ∧
    (∀ site, page.at site = (board.ink site).map drawing.mark) ∧
    ∃ output, (presentation.sheet tag).Gives board output ∧ (tasks tag).accepts input output

omit [DecidableEq Mark] in
theorem lists_same {program : Step Mark → Prop} {one other : List (Step Mark)} (first : Lists program one)
    (second : Lists program other) (step : Step Mark) : step ∈ one ↔ step ∈ other := (first step).trans (second step).symm

end Drawing

/-- How a DAG writes the questions and answers of these tasks: a notation for each kind of value, a sheet for each task, and which
of the learner's marks are its glyphs. -/
structure Writing (tasks : ∀ tag, Task (Input tag) (Output tag)) (Mark : Type) [DecidableEq Mark] where
  {limits : Limits}
  {content : Content Input Output}
  {presentation : Presentation limits tasks content}
  drawing : Drawing presentation Mark

open Drawing

/-- With these steps, the work on this question is over within some number of steps, and then leaves a right answer, whatever the
learner chooses. -/
def Solved {presentation : Presentation limits tasks content} {Mark : Type} [DecidableEq Mark] (drawing : Drawing presentation Mark)
    (all : List (Step Mark)) (tag : Tag) (input : Input tag) : Prop :=
  (∃ count, OverWithin all count ⟨drawing.page tag input, []⟩) ∧
    ∀ last, Reaches all ⟨drawing.page tag input, []⟩ last → options all last = [] → drawing.Answers tag input last.page

/-- Skills that contribute steps on paper and in mind. -/
def paper (tasks : ∀ tag, Task (Input tag) (Output tag)) (Mark : Type) [DecidableEq Mark] : Model Input (Step Mark) where
  Writing := Writing tasks Mark
  solves writing program tag input := ∃ all, Lists program all ∧ Solved writing.drawing all tag input

theorem solves_iff {Mark : Type} [DecidableEq Mark] {writing : Writing tasks Mark} {program : Step Mark → Prop} {tag : Tag}
    {input : Input tag} {all : List (Step Mark)} (lists : Lists program all) :
    (paper tasks Mark).solves writing program tag input ↔ Solved writing.drawing all tag input := by
  refine ⟨fun ⟨other, lists', ⟨count, ends⟩, right⟩ => ?_, fun solved => ⟨all, lists, solved⟩⟩
  have same := lists_same lists lists'
  exact ⟨⟨count, ends.congr fun step => (same step).symm⟩, fun last reaches over => right last (reaches.congr same) (over_congr same over)⟩

end Ink
