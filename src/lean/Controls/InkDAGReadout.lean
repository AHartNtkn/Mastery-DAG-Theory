import InkDAG

/-! Why a verdict accepts no reader of answers. A freely chosen reader lets a skill that does nothing
teach any tasks at no effort. On a worksheet it teaches only what the sheet and its notations
give away. -/

set_option autoImplicit false

namespace Ink.DAG.ReadoutControl

open Contracts SkillModel

variable {limits : Limits} {Skill : Type} [Skills Skill limits] {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}

open Classical in
/-- The original input boards are retained. On them the readout supplies a correct answer. -/
private noncomputable def answerReadout {Input Output : Type}
    (task : Task Input Output) (inputs : DataRepresentation Input (Board limits)) :
    Representation task (Board limits) (Board limits) where
  toDataRepresentation := inputs
  abstractOutput board := if valid : inputs.valid board then
    some (task.total (inputs.abstractInput ⟨board, valid⟩)).choose else none

/-- Working with the skill ends at once and leaves the sheet as it was. -/
def DoesNothing (skill : Skill) : Prop :=
  (∀ mastered board, Skills.Ends mastered skill board) ∧
    ∀ mastered board steps after, Skills.Finishes mastered skill board steps after → after = board

/-- One skill has no prerequisites. -/
def alone (skill : Skill) : Organization Skill where
  vertices := [skill]
  nodup := by simp
  before := fun _ _ => False
  ends := fun _ _ h => h.elim
  irrefl := fun _ h => h
  trans := fun _ _ _ h _ => h

variable (inputs : ∀ tag, DataRepresentation (Input tag) (Board limits)) {idle : Skill}

/-- For any tasks and any way of setting the questions, some reader lets a skill that does nothing teach
them all, however little effort it takes to learn. -/
theorem free_reader_lets_idle_teach (idles : DoesNothing idle) {effort : Nat} (learns : Skills.LearnsAt [] idle effort) :
    ∃ representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits),
      (∀ tag, (representations tag).toDataRepresentation = inputs tag) ∧
      Teaches representations (alone idle) ∧ Prepares (alone idle) ⟨effort, effort⟩ := by
  refine ⟨fun tag => answerReadout (tasks tag) (inputs tag), fun _ => rfl, fun tag => ⟨idle, List.mem_cons_self, fun display => ⟨idles.1 _ _, ?_⟩⟩,
    fun _ => effort, fun term member => ?_, by simp [Organization.learning, alone]⟩
  · intro steps board finished
    obtain rfl := idles.2 _ _ _ _ finished
    apply ((answerReadout (tasks tag) (inputs tag)).accepts_readout_iff display display.val).2
    refine ⟨(tasks tag |>.total ((inputs tag).abstractInput display)).choose, ?_,
      (tasks tag |>.total ((inputs tag).abstractInput display)).choose_spec⟩
    unfold answerReadout
    exact dite_eq_left display.property
  · obtain rfl : term = idle := by simpa [alone] using member
    exact learns.mono (List.nil_subset _)

/-- On a worksheet a skill that does nothing teaches a task only when every sheet already gives a right
answer as it is set. -/
theorem idle_teaches_only {content : Content Input Output} {presentation : Presentation limits tasks content}
    (idles : DoesNothing idle)
    (teaches : TeachesIn presentation (alone idle)) (tag : Tag)
    {input : Input tag} {board : Board limits} (sets : (presentation.sheet tag).Sets input board) :
    ∃ output, (tasks tag).accepts input output ∧ (presentation.sheet tag).Gives board output := by
  obtain ⟨method⟩ := teaches
  obtain ⟨member, performs⟩ := method.solves tag
  generalize method.solve tag = entry at member performs
  obtain rfl : entry = idle := by simpa [alone] using member
  let display : (presentation.sheet tag).representation.ValidDisplay := ⟨board, input, sets⟩
  obtain ⟨steps, after, finished⟩ := Skills.leaves (performs display).1
  obtain rfl := idles.2 _ _ _ _ finished
  obtain ⟨output, read, accepted⟩ := (performs display).2 _ _ finished
  have means : (presentation.sheet tag).representation.abstractInput display = input :=
    (presentation.sheet tag).abstractInput_eq display sets
  change (tasks tag).accepts ((presentation.sheet tag).representation.abstractInput display) output at accepted
  exact ⟨output, means ▸ accepted, (presentation.sheet tag).gives_of_abstractOutput read⟩

/-- A skill sees only the board. When it performs two tasks that can set the same board, some answer
sheet is accepted for both. -/
theorem shared_board {One Two OneOut TwoOut : Type} {one : Task One OneOut} {two : Task Two TwoOut}
    {first : Representation one (Board limits) (Board limits)} {second : Representation two (Board limits) (Board limits)}
    {organization : Organization Skill} {skill : Skill} (performs : Performs first organization skill)
    (also : Performs second organization skill) (display : first.ValidDisplay) (other : second.ValidDisplay)
    (same : display.val = other.val) :
    ∃ after, first.concreteTask.accepts display (first.abstractOutput after) ∧
      second.concreteTask.accepts other (second.abstractOutput after) := by
  obtain ⟨steps, after, finished⟩ := Skills.leaves (performs.2 display).1
  exact ⟨after, (performs.2 display).2 _ _ finished, (also.2 other).2 _ _ (same ▸ finished)⟩

end Ink.DAG.ReadoutControl
