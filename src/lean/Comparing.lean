import Effort
import Apart
import Programs

/-! Draft: when one mastery DAG is better than another.

Nobody says what a learner knows before a skill. It is worked out from the DAG: exactly what the skills before it contribute, both rules and
limits. A limit only reaches the skills that come after the one that teaches it. Before the first skill the learner knows no rules at all. They can see marks, act on a rule and keep marks in mind. If learners are to know
anything else at the start, it has to be a skill in the DAG, and it is counted.

Besides the DAG, an author only gives each skill its questions. The totals count only for a DAG that covers its tasks and whose skills can
all be mastered on their questions. -/

set_option autoImplicit false

namespace Ink

open Mastery

variable {Tag Skill Question Mark : Type} [DecidableEq Mark] {subject : Subject Mark Question} {tasks : Tag → Question → Prop}

/-- A learner who works in the way described in `Effort.lean`. Each task has some of the subject's questions as its problems. With a
program, the learner solves a problem when the work always ends with a right answer. -/
def learner (subject : Subject Mark Question) (tasks : Tag → Question → Prop) : Model (fun tag => {question // tasks tag question}) (Entry Mark) where
  Writing := Unit
  solves _ program _ problem := ∃ all count, (∀ entry, entry ∈ all ↔ program entry) ∧ EndsRight all (subject.right problem.1) count (subject.start problem.1)

section Known

variable (course : Course (learner subject tasks) Skill) [∀ first second, Decidable (course.dag.before first second)]

/-- What the learner knows before a skill: what every skill before it in the DAG contributes, and nothing else. -/
def known (skill : Skill) : List (Entry Mark) := (course.dag.vertices.filter fun other => course.dag.before other skill).flatMap course.part

variable {course}

/-- So the learner of a skill works with the skill's program in the DAG. -/
theorem program_known (skill : Skill) (entry : Entry Mark) : entry ∈ known course skill ++ course.part skill ↔ course.parts (course.program skill) entry := by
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
def knownWithout (left : Skill) (skill : Skill) : List (Entry Mark) :=
  (course.dag.vertices.filter fun other => course.dag.before other skill ∧ other ≠ left).flatMap course.part

/-- This prerequisite helps with this skill, on the skill's own questions. No skill comes between the two. If one did, what is left
without the prerequisite could not have been learned either. -/
def EdgeHelps (questions : Skill → Weights Question) (first second : Skill) : Prop :=
  SkillModel.Cover course.dag first second ∧ Helps subject (knownWithout course first second) (course.part first) (course.part second) (questions second)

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

/-- Everything that the DAG teaches. -/
def everything : List (Entry Mark) := course.dag.vertices.flatMap course.part

/-- What it costs to tell apart all the rules that the DAG teaches. This is about the whole DAG, because tasks are done with everything in it
mastered. It is counted once, and not for any one skill. So it doesn't matter in which order the rules are learned, how they are split into
skills, or whether two of them only meet in a task. -/
def tellingApart : Nat := apartCost (clashes (rules (everything course)))

/-- The first axis for comparing DAGs: what all the skills cost to learn, and what it costs to tell their rules apart. -/
def totalLearning (count : Nat) : Rat := (course.dag.vertices.map fun skill =>
  learning subject (known course skill) (course.part skill) count (questions skill)).sum + (tellingApart course : Rat)

/-- The second axis: the most that the learner has to think about at any moment, in any of the skills. -/
def maxLoad (count : Nat) : Nat := highest (course.dag.vertices.map fun skill =>
  load subject (known course skill) (course.part skill) count (questions skill))

/-- With everything in the DAG mastered, the learner can still answer the questions of this skill, by this skill's method or by another. It
fails when a limit takes away what the skill was good for and nothing else does it, or when another skill's rule gets in the way. That isn't forbidden, and the tasks don't say so.
It needs no tasks, only the skill's own questions. -/
def Kept (skill : Skill) : Prop := ∃ count, Answers subject (everything course) count (questions skill)

section More

/-! More moves than are needed change nothing. -/

variable {course} {questions}

theorem Works.more {count : Nat} (works : Works course questions count) (more : Nat) : Works course questions (count + more) where
  covers := works.covers
  mastered skill member := (works.mastered skill member).more subject more
  anchored tag := by
    obtain ⟨masters, tasks_, all⟩ := works.anchored tag
    refine ⟨masters.more subject more, tasks_, fun page task way can entry member up => ?_⟩
    obtain ⟨pair, there, uses⟩ := all page task way can entry member up
    exact ⟨pair, there, by unfold waysWith at uses ⊢; rwa [ways_more more (masters.ends pair there)]⟩

theorem Works.same {one other : Nat} (first : Works course questions one) (second : Works course questions other) :
    totalLearning course questions one = totalLearning course questions other ∧ maxLoad course questions one = maxLoad course questions other :=
  ⟨congrArg (· + (tellingApart course : Rat)) (congrArg List.sum (List.map_congr_left fun skill member =>
      learning_same subject (first.mastered skill member) (second.mastered skill member))),
    congrArg highest (List.map_congr_left fun skill member => load_same subject (first.mastered skill member) (second.mastered skill member))⟩

end More

omit [∀ first second, Decidable (course.dag.before first second)] in
/-- DAGs that teach the same rules have the same to tell apart. -/
theorem tellingApart_is {all : List (Step Mark)} (same : ∀ rule, (∃ skill ∈ course.dag.vertices, .step rule ∈ course.part skill) ↔ rule ∈ all) :
    tellingApart course = apartCost (clashes all) := by
  have same : ∀ rule, rule ∈ rules (everything course) ↔ rule ∈ all := fun rule => by
    rw [← same]
    simp only [rules, everything, List.mem_filterMap, List.mem_flatMap]
    constructor
    · rintro ⟨entry, ⟨skill, there, member⟩, is_⟩
      cases entry with
      | step this => cases is_; exact ⟨skill, there, member⟩
      | limit _ => cases is_
    · rintro ⟨skill, there, member⟩; exact ⟨_, ⟨skill, there, member⟩, rfl⟩
  exact Nat.le_antisymm (apartCost_le (clashes_nodup _) fun _ => clashes_mono fun rule => (same rule).mp)
    (apartCost_le (clashes_nodup _) fun _ => clashes_mono fun rule => (same rule).mpr)

/-- One DAG is better than another for the same tasks: no worse on either axis, and better on one. -/
def Better {Other : Type} (course : Course (learner subject tasks) Skill) (rival : Course (learner subject tasks) Other)
    [∀ first second, Decidable (course.dag.before first second)] [∀ first second, Decidable (rival.dag.before first second)]
    (questions : Skill → Weights Question) (theirs : Other → Weights Question) : Prop :=
  ∃ count, Works course questions count ∧ Works rival theirs count ∧
    totalLearning course questions count ≤ totalLearning rival theirs count ∧ maxLoad course questions count ≤ maxLoad rival theirs count ∧
      (totalLearning course questions count < totalLearning rival theirs count ∨ maxLoad course questions count < maxLoad rival theirs count)

#print axioms program_known
#print axioms tellingApart_is
end Ink
