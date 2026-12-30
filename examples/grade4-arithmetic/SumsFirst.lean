import Adding
import Splitting

/-! Mastering the digit sums before column addition is better than learning column addition alone, than learning the digit sums afterwards, and than teaching both with no edge between them.

These are the rules that a learner can use together with those for subtracting, multiplying and dividing. In column addition, the learner sees the plus sign and notes over each column that
it is to be added. A digit sum goes by that note: 7 over 8 isn't added in a subtraction.

Column addition is meant in full: it contains all hundred digit sums, in every one of these DAGs. If they are mastered first, only the other 89 rules are new in it. All of this is about numbers of
any length. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.SumsFirst

open Mastery Columns Together Adding
open ColumnAddition (Problem ordinary Skill)

def subject : Subject Mark Problem := ⟨page, added⟩

def asked : Unit → Problem → Prop := fun _ problem => ∃ numbers, problem = ordinary numbers

def asks : Asks ColumnAddition.adding subject asked where
  notations _ := columnNotation
  ask _ := ordinary
  every _ _ := Iff.rfl
  drawn _ _ := rfl
  right _ _ _ fine := ⟨_, rfl, added_shows fine⟩

/-- Column addition with everything in it. -/
def inFull : List (Entry Mark) := steps sums ++ steps columns

/-- Column addition as the only skill. -/
def alone : Course (learner subject asked) Unit := ⟨⟨ColumnAddition.alone, fun _ => inFull⟩, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

def parts : Skill → List (Entry Mark) | .digitSums => steps sums | .columns => inFull

/-- Digit sums first, and then column addition. -/
def sumsFirst : Course (learner subject asked) Skill := ⟨⟨ColumnAddition.sumsFirst.dag, parts⟩, fun _ => .columns, fun _ => ColumnAddition.sumsFirst.taught ()⟩

/-- The same two skills the other way round. -/
def sumsLast : Course (learner subject asked) Skill := ⟨⟨ColumnAddition.sumsLast.dag, parts⟩, fun _ => .columns, fun _ => .head _⟩

/-- The same two skills with no edge between them. -/
def noEdge : Course (learner subject asked) Skill where
  dag := { ColumnAddition.sumsFirst.dag with before := fun _ _ => False, ends := fun _ _ => False.elim, irrefl := fun _ => id, trans := fun _ _ _ => False.elim }
  part := parts
  anchor _ := .columns
  taught _ := ColumnAddition.sumsFirst.taught ()

instance : ∀ one other, Decidable (alone.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)
instance : ∀ one other, Decidable (sumsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))
instance : ∀ one other, Decidable (sumsLast.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))
instance : ∀ one other, Decidable (noEdge.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)

/-- Whoever knows all the rules, and no others, gets every addition right. -/
theorem solves {Skill : Type} {course : Course (learner subject asked) Skill} {skills : Skill → Prop} (all : ∀ entry, entry ∈ steps (sums ++ columns) ↔ course.parts skills entry) :
    course.Solves skills () := fun ⟨problem, _⟩ =>
  let ⟨count, ends⟩ := (settles problem).ends fun _ => added_right
  ⟨_, count, all, ends⟩

/-- So a DAG of these skills covers addition wherever column addition is mastered. -/
theorem parts_all {course : Course (learner subject asked) Skill} {skills : Skill → Prop} (same : course.part = parts) (adds : skills .columns) (entry : Entry Mark) :
    entry ∈ steps (sums ++ columns) ↔ course.parts skills entry := by
  have full : steps (sums ++ columns) = inFull := by simp [steps, inFull]
  simp only [Course.parts, same, full]
  exact ⟨fun member => ⟨.columns, adds, member⟩, fun ⟨skill, _, here⟩ => by cases skill; exact List.mem_append_left _ here; exact here⟩

theorem alone_valid : alone.Valid := by
  refine fun _ => ⟨solves fun entry => ?_, solves fun entry => ?_⟩ <;>
    simp [alone, inFull, Course.parts, Course.program, Course.all, ColumnAddition.alone, steps]

theorem sumsFirst_valid : sumsFirst.Valid := fun _ => ⟨solves (parts_all rfl (.inl rfl)), solves (parts_all rfl (.tail _ (.head _)))⟩
theorem sumsLast_valid : sumsLast.Valid := fun _ => ⟨solves (parts_all rfl (.inl rfl)), solves (parts_all rfl (.head _))⟩
theorem noEdge_valid : noEdge.Valid := fun _ => ⟨solves (parts_all rfl (.inl rfl)), solves (parts_all rfl (.tail _ (.head _)))⟩

def alonePlan : Plan ColumnAddition.adding := ⟨alone, ⟨asks, alone_valid⟩⟩
def sumsFirstPlan : Plan ColumnAddition.adding := ⟨sumsFirst, ⟨asks, sumsFirst_valid⟩⟩
def sumsLastPlan : Plan ColumnAddition.adding := ⟨sumsLast, ⟨asks, sumsLast_valid⟩⟩
def noEdgePlan : Plan ColumnAddition.adding := ⟨noEdge, ⟨asks, noEdge_valid⟩⟩

theorem first_turn : InTurn sumsFirst (steps sums) inFull := ⟨.digitSums, .columns, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem last_turn : InTurn sumsLast inFull (steps sums) := ⟨.columns, .digitSums, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem sums_inside : ∀ entry ∈ steps sums, entry ∈ inFull := fun _ => List.mem_append_left _
theorem sums_new : fresh [] (steps sums) ≠ [] := by decide +kernel
theorem columns_new : fresh (steps sums) inFull ≠ [] := by decide +kernel

/-- Mastering the digit sums first is better than column addition alone. -/
theorem better_alone : Better sumsFirstPlan alonePlan :=
  split_better _ _ rfl first_turn ⟨(), rfl, rfl⟩ (fun entry => ⟨.inr, fun there => there.elim (sums_inside entry) id⟩) sums_new columns_new

/-- It is better than mastering them last. -/
theorem better_last : Better sumsFirstPlan sumsLastPlan := part_first _ _ rfl first_turn last_turn sums_inside sums_new columns_new

/-- And leaving out the edge makes the DAG worse, because the learner of column addition then learns the sums once more. -/
theorem better_edge : Better sumsFirstPlan noEdgePlan := by
  obtain ⟨entry, there⟩ := List.exists_mem_of_ne_nil _ sums_new
  have here := (mem_fresh.mp there).1
  refine (edges_better (one := sumsFirst) (other := noEdge) rfl rfl (fun _ _ => False.elim) _ _ rfl).mpr ⟨Skill.columns, .tail _ (.head _), entry, sums_inside entry here,
    ((known_turn (course := sumsFirst) (one := .digitSums) rfl ⟨rfl, rfl⟩).2 entry).mpr here, ?_⟩
  rw [show known noEdge Skill.columns = [] from known_first fun _ => id]
  exact List.not_mem_nil

/-! What it takes, with 1 for each other new thing. -/

#guard learningEffort sumsFirst = 21685
#guard learningEffort alone = 39485
#guard learningEffort sumsLast = 39485
#guard learningEffort noEdge = 51785
#guard learningLoad sumsFirst = 4 ∧ learningLoad alone = 4
#guard sums.length = 100 ∧ columns.length = 89

/-! Learning first to work in the columns, without any sums, does as well: that is a part of column addition too. -/

#guard effort [] (steps columns) + effort (steps columns) inFull = 21685

end Ink.SumsFirst
