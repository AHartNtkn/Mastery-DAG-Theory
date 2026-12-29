import Effort
import Programs

/-! Draft: when one mastery DAG is better than another.

The author of a DAG gives each skill its own questions, and may pick a habit for it. What a learner knows before a skill isn't up to the
author. It is exactly what the skills before it in the DAG contribute. The totals count only for a DAG that covers its tasks and whose
skills can all be mastered in this way. -/

set_option autoImplicit false

namespace Ink

open Mastery

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}

/-- A learner who works in the way described in `Effort.lean`. Each task has some of the subject's questions as its problems. With a
program, the learner solves a problem when the work always ends with a right answer. -/
def learner (subject : Subject Mark Question) (tasks : Tag → Question → Prop) : Model (fun tag => {question // tasks tag question}) (Step Mark) where
  Writing := Unit
  solves _ program _ problem := ∃ all count, (∀ step, step ∈ all ↔ program step) ∧ EndsRight all (subject.right problem.1) count (subject.start problem.1)

/-- How the skills of a DAG are to be mastered. -/
structure Teaching (course : Course (learner subject tasks) Skill) where
  /-- The questions that each skill is mastered on. -/
  questions : Skill → Weights Question
  /-- More moves than any question takes. -/
  count : Nat

namespace Teaching

variable {course : Course (learner subject tasks) Skill} [∀ first second, Decidable (course.dag.before first second)]

/-- What the learner knows before a skill: what every skill before it in the DAG contributes, and nothing else. -/
def known (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)] (skill : Skill) : List (Step Mark) :=
  (course.dag.vertices.filter fun other => course.dag.before other skill).flatMap course.part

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

variable (teaching : Teaching course)

/-- The DAG covers its tasks, and each skill can be mastered with what the skills before it teach. The skill that a task is about is
mastered on whole problems of that task. -/
structure Works : Prop where
  covers : course.Valid
  mastered : ∀ skill ∈ course.dag.vertices, Masters subject (known course skill) (course.part skill) teaching.count (teaching.questions skill)
  anchored : ∀ tag, Anchors subject (known course (course.anchor tag)) (course.part (course.anchor tag)) teaching.count
    (teaching.questions (course.anchor tag)) fun page => ∃ question, tasks tag question ∧ page = subject.page question

/-- By these habits, one for each skill, every rule is practised. -/
def Practised (habits : Skill → Habit Mark) : Prop := ∀ skill ∈ course.dag.vertices,
  Practises subject (known course skill) (course.part skill) (habits skill) teaching.count (teaching.questions skill)

/-- The first axis for comparing DAGs: what all the skills cost to learn. -/
def totalLearning (habits : Skill → Habit Mark) : Rat := (course.dag.vertices.map fun skill =>
  learning subject (known course skill) (course.part skill) (habits skill) teaching.count (teaching.questions skill)).sum

/-- The second axis: the most that the learner has to think about at any moment, in any of the skills. -/
def maxLoad (habits : Skill → Habit Mark) : Nat := highest (course.dag.vertices.map fun skill =>
  load subject (known course skill) (course.part skill) (habits skill) teaching.count (teaching.questions skill))

end Teaching

/-- One DAG is better than another for the same tasks. Whatever habits the learner of the other DAG has, there are habits for this one
that do no worse on either axis, and better on one. -/
def Better {Other : Type} {course : Course (learner subject tasks) Skill} {rival : Course (learner subject tasks) Other}
    [∀ first second, Decidable (course.dag.before first second)] [∀ first second, Decidable (rival.dag.before first second)]
    (teaching : Teaching course) (other : Teaching rival) : Prop :=
  teaching.Works ∧ other.Works ∧ ∀ theirs, other.Practised theirs → ∃ habits, teaching.Practised habits ∧
    teaching.totalLearning habits ≤ other.totalLearning theirs ∧ teaching.maxLoad habits ≤ other.maxLoad theirs ∧
      (teaching.totalLearning habits < other.totalLearning theirs ∨ teaching.maxLoad habits < other.maxLoad theirs)

#print axioms Teaching.program_known
end Ink
