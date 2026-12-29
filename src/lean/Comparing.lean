import Effort
import Programs

/-! Draft: when one mastery DAG is better than another.

Nobody says what a learner knows before a skill. It is worked out from the DAG: exactly what the skills before it contribute. Before the
first skill the learner knows no rules at all. They can see marks, act on a rule and keep marks in mind. If learners are to know
anything else at the start, it has to be a skill in the DAG, and it is counted.

Besides the DAG, an author only gives each skill its questions. The totals count only for a DAG that covers its tasks and whose skills can
all be mastered on their questions. -/

set_option autoImplicit false

namespace Ink

open Mastery

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}

/-- A learner who works in the way described in `Effort.lean`. Each task has some of the subject's questions as its problems. With a
program, the learner solves a problem when the work always ends with a right answer. -/
def learner (subject : Subject Mark Question) (tasks : Tag → Question → Prop) : Model (fun tag => {question // tasks tag question}) (Step Mark) where
  Writing := Unit
  solves _ program _ problem := ∃ all count, (∀ step, step ∈ all ↔ program step) ∧ EndsRight all (subject.right problem.1) count (subject.start problem.1)

section Known

variable (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What the learner knows before a skill: what every skill before it in the DAG contributes, and nothing else. -/
def known (skill : Skill) : List (Step Mark) := (course.dag.vertices.filter fun other => course.dag.before other skill).flatMap course.part

variable {course}

/-- So the learner of a skill works with the skill's program in the DAG. -/
theorem program_known (skill : Skill) (step : Step Mark) : step ∈ known course skill ++ course.part skill ↔ course.parts (course.program skill) step := by
  simp only [known, List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Course.parts, Course.program]
  constructor
  · rintro (⟨other, ⟨_, before⟩, member⟩ | member)
    · exact ⟨other, .inr before, member⟩
    · exact ⟨skill, .inl rfl, member⟩
  · rintro ⟨other, rfl | before, member⟩
    · exact .inr member
    · exact .inl ⟨other, ⟨(course.dag.ends _ _ before).1, before⟩, member⟩

/-- Nothing is known before a skill that has no prerequisites. -/
theorem known_first {skill : Skill} (first : ∀ other, ¬ course.dag.before other skill) : known course skill = [] := by simp [known, first]

variable [DecidableEq Skill] (course)

/-- What the learner knows before a skill from all its prerequisites but this one. -/
def knownWithout (left : Skill) (skill : Skill) : List (Step Mark) :=
  (course.dag.vertices.filter fun other => course.dag.before other skill ∧ other ≠ left).flatMap course.part

/-- This prerequisite helps with this skill, on the skill's own questions. -/
def EdgeHelps (questions : Skill → Weights Question) (first second : Skill) : Prop :=
  course.dag.before first second ∧ Helps subject (knownWithout course first second) (course.part first) (course.part second) (questions second)

end Known

variable (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]
  (questions : Skill → Weights Question)

/-- The DAG covers its tasks, and each skill can be mastered on its questions with what the skills before it teach. The skill that a task
is about is mastered on whole problems of that task. The count is a number of moves that is enough for every question. Any other that is
enough gives the same cost and load, by `learning_same` and `load_same`. -/
structure Works (count : Nat) : Prop where
  covers : course.Valid
  mastered : ∀ skill ∈ course.dag.vertices, Masters subject (known course skill) (course.part skill) count (questions skill)
  anchored : ∀ tag, Anchors subject (known course (course.anchor tag)) (course.part (course.anchor tag)) count
    (questions (course.anchor tag)) fun page => ∃ question, tasks tag question ∧ page = subject.page question

/-- By these habits, one for each skill, every rule is practised. -/
def Practised (count : Nat) (habits : Skill → Habit Mark) : Prop := ∀ skill ∈ course.dag.vertices,
  Practises subject (known course skill) (course.part skill) (habits skill) count (questions skill)

/-- The first axis for comparing DAGs: what all the skills cost to learn. -/
def totalLearning (count : Nat) (habits : Skill → Habit Mark) : Rat := (course.dag.vertices.map fun skill =>
  learning subject (known course skill) (course.part skill) (habits skill) count (questions skill)).sum

/-- The second axis: the most that the learner has to think about at any moment, in any of the skills. -/
def maxLoad (count : Nat) (habits : Skill → Habit Mark) : Nat := highest (course.dag.vertices.map fun skill =>
  load subject (known course skill) (course.part skill) (habits skill) count (questions skill))

/-- Learning this DAG can come to this total and this load. Habits aren't part of a DAG, and nobody declares them. They are found by whoever
proves how little effort a DAG can take. -/
def LearnableIn (total : Rat) (most : Nat) : Prop := ∃ count habits, Works course questions count ∧ Practised course questions count habits ∧
  totalLearning course questions count habits = total ∧ maxLoad course questions count habits = most

/-- One DAG is better than another for the same tasks. However the other is learned, there is a way to learn this one that does no worse on
either axis, and better on one. -/
def Better {Other : Type} (course : Course (learner subject tasks) Skill) (rival : Course (learner subject tasks) Other)
    [∀ first second, Decidable (course.dag.before first second)] [∀ first second, Decidable (rival.dag.before first second)]
    (questions : Skill → Weights Question) (theirs : Other → Weights Question) : Prop :=
  (∃ count, Works course questions count) ∧ (∃ count, Works rival theirs count) ∧
    ∀ total most, LearnableIn rival theirs total most → ∃ less load, LearnableIn course questions less load ∧ less ≤ total ∧ load ≤ most ∧ (less < total ∨ load < most)

#print axioms program_known
end Ink
