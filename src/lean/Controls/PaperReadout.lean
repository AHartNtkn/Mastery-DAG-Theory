import Paper

/-! Why the comparison accepts no reader of answers. If a reader could be chosen freely, a DAG that teaches nothing would solve
any tasks. On a sheet it solves only what the sheet and its notations give away. -/

set_option autoImplicit false

namespace Ink.PaperReadout

open Contracts Mastery

open Classical in
/-- For any task and any way of setting its questions, some reader takes the untouched question as a right answer. -/
theorem free_reader {Input Output Page : Type} (task : Task Input Output) (inputs : DataRepresentation Input Page) :
    ∃ representation : Representation task Page Page, representation.toDataRepresentation = inputs ∧
      ∀ display : representation.ValidDisplay, representation.concreteTask.accepts display (representation.abstractOutput display.val) := by
  let read (page : Page) : Option Output :=
    if valid : inputs.valid page then some (task.total (inputs.abstractInput ⟨page, valid⟩)).choose else none
  refine ⟨{ inputs with abstractOutput := read }, rfl, fun display => ?_⟩
  refine (Representation.accepts_readout_iff _ display display.val).mpr ⟨_, dite_eq_left display.property, ?_⟩
  exact (task.total (inputs.abstractInput display)).choose_spec

variable {Tag : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {Mark Skill : Type} [DecidableEq Mark] {course : Course (paper tasks Mark) Skill}

/-- What a valid DAG leaves behind on some way of doing a problem, once everything is mastered. -/
theorem leaves (valid : course.Valid) (tag : Tag) (input : Input tag) : ∃ all last,
    Drawing.Lists (course.parts course.all) all ∧ Reaches all ⟨course.writing.drawing.page tag input, []⟩ last ∧ options all last = [] ∧
      course.writing.drawing.Answers tag input last.page := by
  obtain ⟨_, solves, ends⟩ := valid tag
  obtain ⟨all, lists, right⟩ := solves input
  obtain ⟨_, other, lists', takes⟩ := (ends input).2
  obtain ⟨last, reaches, over⟩ := takes.ends
  have same := Drawing.lists_same lists' lists
  have reaches := reaches.congr same
  have over := over_congr same over
  exact ⟨all, last, lists, reaches, over, right last reaches over⟩

/-- A DAG that teaches nothing solves a task only when every question sheet already gives a right answer. -/
theorem idle_solves_only (idle : ∀ skill, course.part skill = []) (valid : course.Valid) (tag : Tag)
    (input : Input tag) : course.writing.drawing.Answers tag input (course.writing.drawing.page tag input) := by
  obtain ⟨all, last, lists, reaches, _, answers⟩ := leaves valid tag input
  have none_ : all = [] := List.eq_nil_iff_forall_not_mem.mpr fun step member => by
    obtain ⟨_, ⟨skill, _, rfl⟩, inside⟩ := (lists step).mp member
    simp [idle skill] at inside
  subst none_
  cases reaches with
  | refl => exact answers
  | step can => simp [options] at can

/-- The learner sees only the page. If two tasks can set the same page, some finished page gives a right answer for both. -/
theorem shared_page (valid : course.Valid) {one two : Tag} {first : Input one} {second : Input two}
    (same : course.writing.drawing.page one first = course.writing.drawing.page two second) :
    ∃ page, course.writing.drawing.Answers one first page ∧ course.writing.drawing.Answers two second page := by
  obtain ⟨all, last, lists, reaches, over, answers⟩ := leaves valid one first
  have right := (valid two).2.1 second
  exact ⟨last.page, answers, (right_iff lists).mp right last (same ▸ reaches) over⟩

#print axioms free_reader
#print axioms idle_solves_only
#print axioms shared_page
end Ink.PaperReadout
