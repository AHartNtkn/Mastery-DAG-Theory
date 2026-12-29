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

/-- A rule that the learner of a skill knows is taught by that skill or by one before it. -/
theorem rule_from {skill : Skill} {rule : Step Mark} (member : rule ∈ rules (known course skill ++ course.part skill)) :
    ∃ other, (other = skill ∨ course.dag.before other skill) ∧ .step rule ∈ course.part other := by
  obtain ⟨entry, there, same⟩ := List.mem_filterMap.mp member
  cases entry with
  | step this => cases same; exact (program_known skill _).mp there
  | limit _ => cases same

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

/-- What the learner of a skill has to tell apart for the first time: every clash between the rules known by then that no earlier skill has
already met. That can be a clash with a new rule, or between rules from two branches that come together here. -/
def firstMet (skill : Skill) : List (Step Mark × Option (Step Mark)) :=
  (clashes (rules (known course skill ++ course.part skill))).filter fun clash =>
    !course.dag.vertices.any fun other => decide (course.dag.before other skill) && clash ∈ clashes (rules (known course other ++ course.part other))

/-- What a skill costs in all: learning what is new in it, and telling apart what comes together in it. A skill that teaches nothing new and
brings nothing together that clashes costs nothing. -/
def skillCost (count : Nat) (skill : Skill) : Rat :=
  learning subject (known course skill) (course.part skill) count (questions skill) + (apartCost (firstMet course skill) : Rat)

/-- The first axis for comparing DAGs: what all the skills cost. -/
def totalLearning (count : Nat) : Rat := (course.dag.vertices.map (skillCost course questions count)).sum

/-- The second axis: the most that the learner has to think about at any moment, in any of the skills. -/
def maxLoad (count : Nat) : Nat := highest (course.dag.vertices.map fun skill =>
  load subject (known course skill) (course.part skill) count (questions skill))

/-- Everything that the DAG teaches. -/
def everything : List (Entry Mark) := course.dag.vertices.flatMap course.part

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
  ⟨congrArg List.sum (List.map_congr_left fun skill member => by
      unfold skillCost; rw [learning_same subject (first.mastered skill member) (second.mastered skill member)]),
    congrArg highest (List.map_congr_left fun skill member => load_same subject (first.mastered skill member) (second.mastered skill member))⟩

end More

section Apart

/-! How much has to be told apart in a whole DAG. -/

variable {course}

/-- The total is what the new things cost and what has to be told apart. -/
theorem totalLearning_is (count : Nat) : totalLearning course questions count = (course.dag.vertices.map fun skill =>
    learning subject (known course skill) (course.part skill) count (questions skill)).sum +
      (((course.dag.vertices.map fun skill => apartCost (firstMet course skill)).sum : Nat) : Rat) := by
  unfold totalLearning
  generalize course.dag.vertices = skills
  induction skills with
  | nil => simp [Rat.add_zero]
  | cons skill skills ih => simp only [List.map_cons, List.sum_cons, ih, skillCost]; push_cast; grind

theorem mem_firstMet {skill : Skill} {clash : Step Mark × Option (Step Mark)} : clash ∈ firstMet course skill ↔
    clash ∈ clashes (rules (known course skill ++ course.part skill)) ∧
      ∀ other, course.dag.before other skill → clash ∉ clashes (rules (known course other ++ course.part other)) := by
  simp only [firstMet, List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact and_congr_right fun _ => ⟨fun none_ other before => none_ other (course.dag.ends _ _ before).1 before, fun none_ other _ before => none_ other before⟩

/-- Every clash is met for the first time in some skill. -/
theorem met_somewhere {clash : Step Mark × Option (Step Mark)} : ∀ (size : Nat) (skill : Skill), skill ∈ course.dag.vertices →
    (course.dag.vertices.filter fun other => course.dag.before other skill).length ≤ size →
    clash ∈ clashes (rules (known course skill ++ course.part skill)) → ∃ first ∈ course.dag.vertices, clash ∈ firstMet course first := by
  intro size
  induction size with
  | zero =>
    intro skill there few member
    refine ⟨skill, there, mem_firstMet.mpr ⟨member, fun other before => ?_⟩⟩
    have : other ∈ course.dag.vertices.filter fun other => course.dag.before other skill := List.mem_filter.mpr ⟨(course.dag.ends _ _ before).1, by simpa using before⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp few)] at this; cases this
  | succ size ih =>
    intro skill there few member
    by_cases earlier : ∃ other, course.dag.before other skill ∧ clash ∈ clashes (rules (known course other ++ course.part other))
    · obtain ⟨other, before, here⟩ := earlier
      refine ih other (course.dag.ends _ _ before).1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few)) here
      have sub : (course.dag.vertices.filter fun this => course.dag.before this other).Sublist (course.dag.vertices.filter fun this => course.dag.before this skill) :=
by
        have : (course.dag.vertices.filter fun this => course.dag.before this other) =
            (course.dag.vertices.filter fun this => course.dag.before this skill).filter fun this => course.dag.before this other := by
          rw [List.filter_filter]
          refine List.filter_congr fun this _ => ?_
          by_cases early : course.dag.before this other
          · simp [early, course.dag.trans _ _ _ early before]
          · simp [early]
        rw [this]; exact List.filter_sublist
      refine Nat.lt_of_le_of_ne sub.length_le fun same => ?_
      have mine : other ∈ course.dag.vertices.filter fun this => course.dag.before this skill := List.mem_filter.mpr ⟨(course.dag.ends _ _ before).1, by simpa using before⟩
      rw [← sub.eq_of_length same] at mine
      exact course.dag.irrefl other (by simpa using (List.mem_filter.mp mine).2)
    · exact ⟨skill, there, mem_firstMet.mpr ⟨member, fun other before here => earlier ⟨other, before, here⟩⟩⟩

omit [DecidableEq Mark] in
theorem apartCost_flatMap (skills : List Skill) (met : Skill → List (Step Mark × Option (Step Mark))) :
    apartCost (skills.flatMap met) = (skills.map fun skill => apartCost (met skill)).sum := by
  induction skills with
  | nil => rfl
  | cons skill skills ih => rw [List.flatMap_cons, apartCost_append, ih]; rfl

/-- However a DAG is arranged, everything that clashes in the program of one of its skills has to be told apart somewhere. -/
theorem apart_least {skill : Skill} (there : skill ∈ course.dag.vertices) {all : List (Step Mark)}
    (known_ : ∀ rule ∈ all, rule ∈ rules (known course skill ++ course.part skill)) :
    apartCost (clashes all) ≤ (course.dag.vertices.map fun skill => apartCost (firstMet course skill)).sum := by
  rw [← apartCost_flatMap]
  refine apartCost_le (clashes_nodup _) fun clash member => ?_
  obtain ⟨first, here, met⟩ := met_somewhere _ skill there (Nat.le_refl _) (clashes_mono known_ member)
  exact List.mem_flatMap.mpr ⟨first, here, met⟩

/-- If separate branches have no rules in common, nothing is told apart twice. Then the order of the skills and how they are split make no
difference to this part of the cost. -/
theorem apart_most {all : List (Step Mark)} (only : ∀ skill ∈ course.dag.vertices, ∀ rule ∈ rules (known course skill ++ course.part skill), rule ∈ all)
    (separate : ∀ one ∈ course.dag.vertices, ∀ other ∈ course.dag.vertices, one ≠ other → ¬ course.dag.before one other → ¬ course.dag.before other one →
      ∀ rule ∈ rules (known course one ++ course.part one), rule ∉ rules (known course other ++ course.part other)) :
    (course.dag.vertices.map fun skill => apartCost (firstMet course skill)).sum ≤ apartCost (clashes all) := by
  rw [← apartCost_flatMap]
  refine apartCost_le ?_ fun clash member => ?_
  · have once : ∀ one ∈ course.dag.vertices, ∀ other ∈ course.dag.vertices, one ≠ other → ∀ clash ∈ firstMet course one, clash ∉ firstMet course other := by
      intro one there other here different clash first second
      have first := mem_firstMet.mp first
      have second := mem_firstMet.mp second
      by_cases before : course.dag.before one other
      · exact second.2 one before first.1
      by_cases after : course.dag.before other one
      · exact first.2 other after second.1
      exact separate one there other here different before after _ (mem_clashes.mp first.1).1 (mem_clashes.mp second.1).1
    have nodup := course.dag.nodup
    generalize course.dag.vertices = skills at once nodup
    induction skills with
    | nil => simp
    | cons skill skills ih =>
      rw [List.nodup_cons] at nodup
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨(clashes_nodup _).filter _, ih (fun one there other here => once one (List.mem_cons_of_mem _ there) other (List.mem_cons_of_mem _ here)) nodup.2, ?_⟩
      rintro clash first _ second rfl
      obtain ⟨other, there, second⟩ := List.mem_flatMap.mp second
      exact once skill List.mem_cons_self other (List.mem_cons_of_mem _ there) (by rintro rfl; exact nodup.1 there) clash first second
  · obtain ⟨skill, there, met⟩ := List.mem_flatMap.mp member
    exact clashes_mono (only skill there) (mem_firstMet.mp met).1

end Apart

/-- One DAG is better than another for the same tasks: no worse on either axis, and better on one. -/
def Better {Other : Type} (course : Course (learner subject tasks) Skill) (rival : Course (learner subject tasks) Other)
    [∀ first second, Decidable (course.dag.before first second)] [∀ first second, Decidable (rival.dag.before first second)]
    (questions : Skill → Weights Question) (theirs : Other → Weights Question) : Prop :=
  ∃ count, Works course questions count ∧ Works rival theirs count ∧
    totalLearning course questions count ≤ totalLearning rival theirs count ∧ maxLoad course questions count ≤ maxLoad rival theirs count ∧
      (totalLearning course questions count < totalLearning rival theirs count ∨ maxLoad course questions count < maxLoad rival theirs count)

#print axioms program_known
#print axioms apart_least
#print axioms apart_most
end Ink
