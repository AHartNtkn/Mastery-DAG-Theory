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

/-- Skills that contribute steps on paper and in mind. -/
noncomputable def model : Model Input (List (Step Mark)) where
  content part := (part.map (·.size)).sum
  right program tag input := ∃ all, Lists program all ∧ ∀ last, Reaches all ⟨drawing.page tag input, []⟩ last →
    options all last = [] → drawing.Answers tag input last.page
  attention automatic program tag input most := ∃ all, Lists program all ∧
    Takes all (among automatic) ⟨drawing.page tag input, []⟩ most
  easier grows := fun ⟨all, lists, takes⟩ => ⟨all, lists, fun count =>
    Rat.le_trans (average_mono (fun step => by
      simp only [among, decide_eq_true_eq]
      exact fun ⟨part, known, member⟩ => ⟨part, grows part known, member⟩) count _) (takes count)⟩

variable {drawing} {program automatic : List (Step Mark) → Prop} {tag : Tag} {input : Input tag} {all : List (Step Mark)}

theorem right_iff (lists : Lists program all) : drawing.model.right program tag input ↔
    ∀ last, Reaches all ⟨drawing.page tag input, []⟩ last → options all last = [] → drawing.Answers tag input last.page := by
  refine ⟨fun ⟨other, lists', right⟩ last reaches over => ?_, fun right => ⟨all, lists, right⟩⟩
  have same := lists_same lists lists'
  exact right last (reaches.congr same) (over_congr same over)

theorem attention_iff (lists : Lists program all) (most : Rat) : drawing.model.attention automatic program tag input most ↔
    Takes all (among automatic) ⟨drawing.page tag input, []⟩ most := by
  refine ⟨fun ⟨other, lists', takes⟩ count => ?_, fun takes => ⟨all, lists, takes⟩⟩
  rw [average_congr (lists_same lists lists') (fun _ _ => rfl)]
  exact takes count

end Drawing

/-! The steps that a DAG's skills contribute. -/

section Steps

variable {Mark Skill : Type} [DecidableEq Mark]

open Classical in
/-- The steps of these skills, listed. -/
noncomputable def steps (course : Course Tag (List (Step Mark)) Skill) (skills : Skill → Prop) : List (Step Mark) :=
  (course.dag.vertices.filter fun skill => skills skill).flatMap course.part

omit [DecidableEq Mark] in
theorem steps_list (course : Course Tag (List (Step Mark)) Skill) {skills : Skill → Prop}
    (within : ∀ skill, skills skill → skill ∈ course.dag.vertices) : Drawing.Lists (course.parts skills) (steps course skills) := by
  intro step
  simp only [steps, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Course.parts]
  constructor
  · rintro ⟨skill, ⟨_, taken⟩, member⟩; exact ⟨_, ⟨skill, taken, rfl⟩, member⟩
  · rintro ⟨_, ⟨skill, taken, rfl⟩, member⟩; exact ⟨skill, ⟨within skill taken, taken⟩, member⟩

end Steps
end Ink
