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

open Classical in
/-- Whether a step is one of these, as a test. -/
noncomputable def among (steps : Step Mark → Prop) (step : Step Mark) : Bool := decide (steps step)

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

/-- Skills that contribute steps on paper and in mind. -/
noncomputable def paper (tasks : ∀ tag, Task (Input tag) (Output tag)) (Mark : Type) [DecidableEq Mark] : Model Input (Step Mark) where
  Writing := Writing tasks Mark
  right writing program tag input := ∃ all, Lists program all ∧ ∀ last, Reaches all ⟨writing.drawing.page tag input, []⟩ last →
    options all last = [] → writing.drawing.Answers tag input last.page
  attention writing automatic program tag input most := ∃ all, Lists program all ∧
    Takes all (among automatic) ⟨writing.drawing.page tag input, []⟩ most
  easier grows := fun ⟨all, lists, takes⟩ => ⟨all, lists, fun count =>
    Rat.le_trans (average_mono (fun step => by
      simp only [among, decide_eq_true_eq]
      exact grows step) count _) (takes count)⟩

section Paper

variable {Mark : Type} [DecidableEq Mark] {writing : Writing tasks Mark}
  {program automatic : Step Mark → Prop} {tag : Tag} {input : Input tag} {all : List (Step Mark)}

theorem right_iff (lists : Lists program all) : (paper tasks Mark).right writing program tag input ↔
    ∀ last, Reaches all ⟨writing.drawing.page tag input, []⟩ last → options all last = [] → writing.drawing.Answers tag input last.page := by
  refine ⟨fun ⟨other, lists', right⟩ last reaches over => ?_, fun right => ⟨all, lists, right⟩⟩
  have same := lists_same lists lists'
  exact right last (reaches.congr same) (over_congr same over)

theorem attention_iff (lists : Lists program all) (most : Rat) : (paper tasks Mark).attention writing automatic program tag input most ↔
    Takes all (among automatic) ⟨writing.drawing.page tag input, []⟩ most := by
  refine ⟨fun ⟨other, lists', takes⟩ count => ?_, fun takes => ⟨all, lists, takes⟩⟩
  rw [average_congr (lists_same lists lists') (fun _ _ => rfl)]
  exact takes count

end Paper

end Ink
