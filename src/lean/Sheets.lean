import Learner
import TaskContract

/-! How a mastery DAG writes its tasks on a page.

A task is about values and says nothing about how they are written. A DAG brings a notation, which gives each question a page and each answer a
written form, so that different values look different. Whether a notation is a good or a fair one is not decided here. It is judged on its own, before any DAG uses it. -/

set_option autoImplicit false

namespace Ink

open Contracts

/-- A written answer: what stands at certain squares, a mark or a blank. -/
abbrev Written (Mark : Type) := List (Site × Option Mark)

/-- This is what stands there. -/
def Page.Shows {Mark : Type} (page : Page Mark) (written : Written Mark) : Prop := ∀ square ∈ written, page.at square.1 = square.2

/-- This word along this line of squares, and a blank after it. -/
def write {Mark : Type} (line : Nat → Site) (word : List Mark) : Written Mark := (List.range (word.length + 1)).map fun place => (line place, word[place]?)

/-- The word, with this mark after it until it fills these many places. A word can run from right to left, so 5 can be 005. -/
def fill {Mark : Type} (pad : Option Mark) (places : Nat) (word : List Mark) : List Mark := word ++ (pad.map (List.replicate (places - word.length))).getD []

/-- How the questions and answers of one task are written. An answer is one or more words, the same words in every question. The question only decides where each
word stands, and how many places it fills. -/
structure Layout (Input Output Mark : Type) where
  question : Input → Page Mark
  words : Output → List (List Mark)
  /-- The mark that fills up the places after a word, if there is one. -/
  pad : Option Mark := none
  /-- The squares for each word. -/
  line : Input → Nat → Nat → Site
  /-- How many places each word fills, unless it needs more. -/
  places : Input → Nat → Nat := fun _ _ => 0

/-- A written answer to a question. -/
def Layout.answer {Input Output Mark : Type} (layout : Layout Input Output Mark) (input : Input) (output : Output) : Written Mark :=
  (layout.words output).zipIdx.flatMap fun (word, index) => write (layout.line input index) (fill layout.pad (layout.places input index) word)

/-- A notation represents the values of a task by what can be seen on a page. Different questions look different, and no page shows two different answers to a question. -/
structure Notation (Input Output Mark : Type) extends Layout Input Output Mark where
  questions_differ : ∀ {one other}, (question one).at = (question other).at → one = other
  answers_differ : ∀ {input one other} {page : Page Mark}, page.Shows (toLayout.answer input one) → page.Shows (toLayout.answer input other) → one = other

section Reading

variable {Mark : Type} {page : Page Mark} {line : Nat → Site}

theorem shows_write {word : List Mark} : page.Shows (write line word) ↔ ∀ place ≤ word.length, page.at (line place) = word[place]? := by
  simp only [Page.Shows, write, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  exact ⟨fun shows place few => shows _ ⟨place, few, rfl⟩, by rintro here _ ⟨place, few, rfl⟩; exact here place few⟩

/-- A line can be read in only one way. -/
theorem write_once {one other : List Mark} (first : page.Shows (write line one)) (second : page.Shows (write line other)) : one = other := by
  rw [shows_write] at first second
  have shorter : ∀ {one other : List Mark}, (∀ place ≤ one.length, page.at (line place) = one[place]?) → (∀ place ≤ other.length, page.at (line place) = other[place]?) →
      ¬ one.length < other.length := fun {one other} first second less => by
    have := (first one.length (Nat.le_refl _)).symm.trans (second one.length (Nat.le_of_lt less))
    rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem less] at this
    cases this
  have same : one.length = other.length := Nat.le_antisymm (Nat.le_of_not_lt (shorter second first)) (Nat.le_of_not_lt (shorter first second))
  refine List.ext_getElem? fun place => ?_
  by_cases inside : place ≤ one.length
  · exact (first place inside).symm.trans (second place (same ▸ inside))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

section OneWord

variable {Input Output : Type} {layout : Layout Input Output Mark} {input : Input} {output : Output} {word : List Mark}

/-- An answer that is one word. -/
theorem Layout.shows_one (one : layout.words output = [word]) (shows : page.Shows (write (layout.line input 0) (fill layout.pad (layout.places input 0) word))) :
    page.Shows (layout.answer input output) := by simpa [Layout.answer, one] using shows

theorem Layout.reads_one (shows : page.Shows (layout.answer input output)) (one : layout.words output = [word]) :
    page.Shows (write (layout.line input 0) (fill layout.pad (layout.places input 0) word)) := by simpa [Layout.answer, one] using shows

end OneWord

end Reading

/-- How a DAG asks these tasks. Its questions are the pages that its notation gives, and what counts as right shows an accepted answer. -/
structure Asks {Tag Question : Type} {Input Output : Tag → Type} {Mark : Type} (tasks : ∀ tag, Task (Input tag) (Output tag))
    (subject : Subject Mark Question) (asked : Tag → Question → Prop) where
  notations : ∀ tag, Notation (Input tag) (Output tag) Mark
  ask : ∀ tag, Input tag → Question
  every : ∀ tag question, asked tag question ↔ ∃ input, question = ask tag input
  drawn : ∀ tag input, (subject.page (ask tag input)).at = ((notations tag).question input).at
  right : ∀ tag input page, subject.right (ask tag input) page = true →
    ∃ output, (tasks tag).accepts input output ∧ page.Shows ((notations tag).toLayout.answer input output)

/-- A DAG covers these tasks: it asks them in its notation, and from the page of any input the work always ends showing an accepted answer. Two DAGs that
cover the same tasks can be compared, whatever notations they use. -/
structure Covers {Tag Question Skill : Type} {Input Output : Tag → Type} {Mark : Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    {subject : Subject Mark Question} {asked : Tag → Question → Prop} (course : Mastery.Course (learner subject asked) Skill) where
  asks : Asks tasks subject asked
  valid : course.Valid

open Classical in
/-- Any notation can be used to ask the tasks. That doesn't mean that a DAG can cover them. -/
noncomputable def Asks.of {Tag : Type} {Input Output : Tag → Type} {Mark : Type} (tasks : ∀ tag, Task (Input tag) (Output tag))
    (notations : ∀ tag, Notation (Input tag) (Output tag) Mark) :
    Asks (Mark := Mark) tasks (subject := {
      page := fun question : Sigma Input => (notations question.1).question question.2
      right := fun question page => decide (∃ output, (tasks question.1).accepts question.2 output ∧ page.Shows ((notations question.1).toLayout.answer question.2 output)) })
      (fun tag question => ∃ input, question = ⟨tag, input⟩) where
  notations := notations
  ask tag input := ⟨tag, input⟩
  every _ _ := Iff.rfl
  drawn _ _ := rfl
  right _ _ _ fine := of_decide_eq_true fine

end Ink
