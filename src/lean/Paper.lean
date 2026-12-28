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
def Lists (program : List (Step Mark) → Prop) (all : List (Step Mark)) : Prop := ∀ step, step ∈ all ↔ ∃ part, program part ∧ step ∈ part

open Classical in
/-- The steps of these contributions. -/
noncomputable def among (parts : List (Step Mark) → Prop) (step : Step Mark) : Bool := decide (∃ part, parts part ∧ step ∈ part)

/-- The page that is left gives a right answer, read the way that the sheet says. -/
def Answers (tag : Tag) (input : Input tag) (page : Page Mark) : Prop :=
  ∀ start, (presentation.sheet tag).Sets input start → ∃ board : Board limits, board.pos = start.pos ∧
    (∀ site, page.at site = (board.ink site).map drawing.mark) ∧
    ∃ output, (presentation.sheet tag).Gives board output ∧ (tasks tag).accepts input output

omit [DecidableEq Mark] in
theorem lists_same {program : List (Step Mark) → Prop} {one other : List (Step Mark)} (first : Lists program one)
    (second : Lists program other) (step : Step Mark) : step ∈ one ↔ step ∈ other := (first step).trans (second step).symm

/-- The work reaches a point where this step can be taken. -/
def Meets (all : List (Step Mark)) (step : Step Mark) : Prop :=
  ∃ tag input work, Reaches all ⟨drawing.page tag input, []⟩ work ∧ step.acts work ≠ []

theorem Meets.congr {one other : List (Step Mark)} (same : ∀ step, step ∈ one ↔ step ∈ other) {step : Step Mark} :
    drawing.Meets one step → drawing.Meets other step :=
  fun ⟨tag, input, work, reaches, some_⟩ => ⟨tag, input, work, reaches.congr same, some_⟩

end Drawing

/-- How a DAG writes the questions and answers of these tasks: a notation for each kind of value, a sheet for each task, and which
of the learner's marks are its glyphs. -/
structure Writing (tasks : ∀ tag, Task (Input tag) (Output tag)) (Mark : Type) [DecidableEq Mark] where
  {limits : Limits}
  {content : Content Input Output}
  {presentation : Presentation limits tasks content}
  drawing : Drawing presentation Mark

open Drawing

/-- Skills that contribute steps on paper and in mind. A step is met when it can be taken at some point of the work on some
problem. -/
noncomputable def paper (tasks : ∀ tag, Task (Input tag) (Output tag)) (Mark : Type) [DecidableEq Mark] : Model Input (List (Step Mark)) where
  Writing := Writing tasks Mark
  content part := (part.map (·.size)).sum
  comesUp writing program part := ∃ all, Lists program all ∧ ∀ step ∈ part, writing.drawing.Meets all step
  right writing program tag input := ∃ all, Lists program all ∧ ∀ last, Reaches all ⟨writing.drawing.page tag input, []⟩ last →
    options all last = [] → writing.drawing.Answers tag input last.page
  attention writing automatic program tag input most := ∃ all, Lists program all ∧
    Takes all (among automatic) ⟨writing.drawing.page tag input, []⟩ most
  easier grows := fun ⟨all, lists, takes⟩ => ⟨all, lists, fun count =>
    Rat.le_trans (average_mono (fun step => by
      simp only [among, decide_eq_true_eq]
      exact fun ⟨part, known, member⟩ => ⟨part, grows part known, member⟩) count _) (takes count)⟩

section Paper

variable {Mark : Type} [DecidableEq Mark] {writing : Writing tasks Mark}
  {program automatic : List (Step Mark) → Prop} {tag : Tag} {input : Input tag} {all : List (Step Mark)}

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

theorem comesUp_iff (lists : Lists program all) {part : List (Step Mark)} : (paper tasks Mark).comesUp writing program part ↔
    ∀ step ∈ part, writing.drawing.Meets all step :=
  ⟨fun ⟨_, lists', meets⟩ step member => (meets step member).congr _ (lists_same lists' lists), fun meets => ⟨all, lists, meets⟩⟩

end Paper

/-- Take the first act that each of these steps offers, one step after another. -/
def follow {Mark : Type} [DecidableEq Mark] : List (Step Mark) → Work Mark → Option (Work Mark)
  | [], work => some work
  | step :: rest, work => match step.acts work with
    | [] => none
    | act :: _ => follow rest (work.after act)

theorem follow_reaches {Mark : Type} [DecidableEq Mark] {all : List (Step Mark)} : ∀ {steps : List (Step Mark)} {work last : Work Mark},
    (∀ step ∈ steps, step ∈ all) → follow steps work = some last → Reaches all work last
  | [], _, _, _, same => by cases same; exact .refl
  | step :: rest, work, last, known, same => by
    unfold follow at same
    split at same
    · cases same
    · rename_i act others here
      exact .step (mem_options.mpr ⟨step, known step (by simp), by simp [here]⟩)
        (follow_reaches (fun other member => known other (by simp [member])) same)

end Ink
