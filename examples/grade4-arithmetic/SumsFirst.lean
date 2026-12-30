import Adding
import Splitting

/-! Digit sums before column addition is better than learning both as one skill.

These are the rules that a learner can use together with those for subtracting, multiplying and dividing. In column addition, the learner sees the plus sign and notes over each column that
it is to be added. A digit sum goes by that note: 7 over 8 isn't added in a subtraction.

Both DAGs teach the same rules, for numbers of any length. In 47 + 38, whoever learns everything at once comes to the tens having only just worked out both 4 + 3 = 7 and the
carried 1. Then they have to think about three new things: the sum, the carry, and what to do with them. If the sums are mastered, that never happens.

The definitions don't say which of the two should come first. That is the author's choice. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.SumsFirst

open Mastery Columns Together Adding
open Columns.Mark (digit both carry)
open ColumnAddition (Problem ordinary Skill)

def subject : Subject Mark Problem := ⟨page, added⟩

def asked : Unit → Problem → Prop := fun _ problem => ∃ numbers, problem = ordinary numbers

def asks : Asks ColumnAddition.adding subject asked where
  notations _ := columnNotation
  ask _ := ordinary
  every _ _ := Iff.rfl
  drawn _ _ := rfl
  right _ _ _ fine := ⟨_, rfl, added_shows fine⟩

/-- All of it as one skill. -/
def together : Course (learner subject asked) Unit := ⟨⟨ColumnAddition.alone, fun _ => steps sums ++ steps columns⟩, fun _ => (), fun _ => List.mem_singleton.mpr rfl⟩

def parts : Skill → List (Entry Mark) | .digitSums => steps sums | .columns => steps columns

/-- Digit sums first, and then the rest of column addition. -/
def sumsFirst : Course (learner subject asked) Skill := ⟨⟨ColumnAddition.sumsFirst.dag, parts⟩, fun _ => .columns, fun _ => ColumnAddition.sumsFirst.taught ()⟩

/-- The same two skills the other way round. -/
def columnsFirst : Course (learner subject asked) Skill := ⟨⟨ColumnAddition.sumsLast.dag, parts⟩, fun _ => .digitSums, fun _ => ColumnAddition.sumsLast.taught ()⟩

instance : ∀ one other, Decidable (together.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)
instance : ∀ one other, Decidable (sumsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))
instance : ∀ one other, Decidable (columnsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))

/-- Whoever knows all the rules, and no others, gets every addition right. -/
theorem solves {Skill : Type} {course : Course (learner subject asked) Skill} {skills : Skill → Prop} (all : ∀ entry, entry ∈ steps (sums ++ columns) ↔ course.parts skills entry) :
    course.Solves skills () := fun ⟨problem, _⟩ =>
  let ⟨count, ends⟩ := (settles problem).ends fun _ => added_right
  ⟨_, count, all, ends⟩

theorem parts_all {course : Course (learner subject asked) Skill} {skills : Skill → Prop} (same : course.part = parts) (every : ∀ skill, skills skill) (entry : Entry Mark) :
    entry ∈ steps (sums ++ columns) ↔ course.parts skills entry := by
  simp only [steps, List.map_append, List.mem_append, Course.parts, same]
  exact ⟨fun member => member.elim (fun here => ⟨.digitSums, every _, here⟩) fun here => ⟨.columns, every _, here⟩,
    fun ⟨skill, _, here⟩ => by cases skill; exact .inl here; exact .inr here⟩

theorem together_valid : together.Valid := by
  refine fun _ => ⟨solves fun entry => ?_, solves fun entry => ?_⟩ <;>
    simp [together, Course.parts, Course.program, Course.all, ColumnAddition.alone, steps]

theorem sumsFirst_valid : sumsFirst.Valid := by
  refine fun _ => ⟨solves (parts_all rfl fun skill => ?_), solves (parts_all rfl fun skill => ?_)⟩ <;> cases skill
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl
  · exact .head _
  · exact .tail _ (.head _)

theorem columnsFirst_valid : columnsFirst.Valid := by
  refine fun _ => ⟨solves (parts_all rfl fun skill => ?_), solves (parts_all rfl fun skill => ?_)⟩ <;> cases skill
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl⟩
  · exact .tail _ (.head _)
  · exact .head _

def togetherPlan : Plan ColumnAddition.adding := ⟨together, ⟨asks, together_valid⟩⟩
def sumsFirstPlan : Plan ColumnAddition.adding := ⟨sumsFirst, ⟨asks, sumsFirst_valid⟩⟩
def columnsFirstPlan : Plan ColumnAddition.adding := ⟨columnsFirst, ⟨asks, columnsFirst_valid⟩⟩

/-! What the learner works on in 47 + 38. -/

def start : Work Mark := subject.start (ordinary (47, 38))

/-- Make the moves that write on these squares, one after the other. -/
def writing (all : List (Entry Mark)) : List Site → Work Mark → List (Move Mark)
  | [], _ => []
  | site :: rest, work => match (choices all work).find? (·.act.done.spot = .square site) with
    | none => []
    | some move => move :: writing all rest (work.after move.act)

/-- The learner notes that the ones are to be added, writes the first carry of 0, notes the same over the tens, adds 7 and 8, carries the 1, and adds 4 and 3. -/
def way : List (Move Mark) := writing (steps sums ++ steps columns) [(-1, -2), (-1, -1), (-2, -2), (-1, 2), (-2, -1), (-2, 2)] start

/-- See 7 under the tens and a 1 over them, and write 8. -/
def tens : Move Mark := ⟨see [((0, 0), some (both 7)), ((0, -3), some (carry 1))] (0, 1) (digit 8), (-2, 2), ⟨[], .written (-2, 3) (digit 8)⟩⟩

/-- For whoever learns everything at once, this takes 16. -/
theorem tens_together : (Entry.step tens.step).Takes (steps sums ++ steps columns) (fresh [] (steps sums ++ steps columns)) 16 :=
  ⟨start, way, _, _, Way.proceeds (by decide +kernel), uses_move (move := tens) (by decide +kernel) rfl, by decide +kernel⟩

/-- With the sums mastered, it never takes more than 11, on any page. -/
theorem tens_apart {cost : Nat} (takes : (Entry.step tens.step).Takes (usable (steps sums) ++ steps columns) (fresh (steps sums) (steps columns)) cost) : cost ≤ 11 :=
  Nat.le_trans (takes_most takes) (by decide +kernel)

theorem no_limits {all : List (Step Mark)} {stop : Limit Mark} : .limit stop ∉ steps all := by simp [steps]

theorem in_turn : InTurn sumsFirst (steps sums) (steps columns) := ⟨.digitSums, .columns, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Mastering the digit sums first and then column addition is better than mastering all of it as one skill, for numbers of any length. -/
theorem sumsFirst_better : Better sumsFirstPlan togetherPlan :=
  split_better _ _ rfl in_turn ⟨(), rfl, rfl⟩ (fun _ there => absurd there no_limits) (fun _ there => absurd there no_limits) (mem_fresh.mpr ⟨by decide +kernel, by decide +kernel⟩) (by decide) tens_together (by decide +kernel)
    fun _ => tens_apart

theorem sums_apart : ∀ entry ∈ steps sums, entry ∉ steps columns := by decide +kernel

/-- The order of the two makes no difference. The learner can practice the columns first, while someone else writes in the sums. -/
theorem order_ties : NoWorse columnsFirstPlan sumsFirstPlan ∧ NoWorse sumsFirstPlan columnsFirstPlan := by
  have last : InTurn columnsFirst (steps columns) (steps sums) := ⟨.columns, .digitSums, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨turn_around _ _ rfl in_turn last (by simp [steps]) sums_apart, turn_around _ _ rfl last in_turn (by simp [steps]) fun entry here there => sums_apart entry there here⟩

end Ink.SumsFirst
