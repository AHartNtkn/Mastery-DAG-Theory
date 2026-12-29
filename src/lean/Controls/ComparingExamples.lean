import Comparing
import Filling

/-! Two small DAGs for the same task, with a proof that one is better. The task is to write two sums on one page. One DAG has a skill for
each sum, and then a skill that only practises both together. The other teaches both sums as one skill. -/

set_option autoImplicit false

namespace Ink.ComparingExamples

open Mastery

/-- What is on the page: 7 above 8, or 2 above 3, or both next to each other. -/
inductive Question where
  | left | right | both
deriving DecidableEq

def subject : Subject Nat Question where
  page
    | .left => [((0, 0), 7), ((0, 1), 8)]
    | .right => [((1, 0), 2), ((1, 1), 3)]
    | .both => [((0, 0), 7), ((0, 1), 8), ((1, 0), 2), ((1, 1), 3)]
  right question page := (question = .right || page.at (0, 2) = some 15) && (question = .left || page.at (1, 2) = some 5)

/-- The only task is to do the page with both sums. -/
def tasks : Unit → Question → Prop := fun _ question => question = .both

def fifteen : List (Step Nat) := [see [((0, 0), some 7), ((0, 1), some 8)] (0, 2) 15]
def five : List (Step Nat) := [see [((0, 0), some 2), ((0, 1), some 3)] (0, 2) 5]

inductive Skill where
  | fifteen | five | together
deriving DecidableEq

/-- Each sum first. The last skill contributes nothing new. -/
def parts : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.fifteen, .five, .together]
    nodup := by decide
    before := fun first second => first ≠ .together ∧ second = .together
    ends := by rintro (_ | _ | _) (_ | _ | _) <;> simp
    irrefl := by rintro _ ⟨one, two⟩; exact one two
    trans := by rintro _ _ _ ⟨_, two⟩ ⟨three, _⟩; exact absurd two three }
  part := fun | .fifteen => fifteen | .five => five | .together => []
  anchor _ := .together
  taught _ := by decide
  writing := ()

def whole : Course (learner subject tasks) Unit where
  dag := {
    vertices := [()]
    nodup := by decide
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }
  part _ := fifteen ++ five
  anchor _ := ()
  taught _ := by decide
  writing := ()

instance (first second : Skill) : Decidable (parts.dag.before first second) := inferInstanceAs (Decidable (_ ∧ _))
instance (first second : Unit) : Decidable (whole.dag.before first second) := inferInstanceAs (Decidable False)

def questions : Skill → Weights Question
  | .fifteen => [(.left, 1)]
  | .five => [(.right, 1)]
  | .together => [(.both, 1)]
def atOnce : Unit → Weights Question := fun _ => [(.both, 1)]

/-- Both DAGs give the learner these steps for the task, and all of them come up in it. -/
theorem all_used : ∀ step ∈ fifteen ++ five, waysWith subject (fifteen ++ five) [] step 3 .both ≠ [] := by decide +kernel
theorem all_right : EndsRight (fifteen ++ five) (subject.right .both) 3 (subject.start .both) := by decide +kernel

theorem together_masters : Masters subject (known parts .together) (parts.part .together) 3 [(.both, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem whole_masters : Masters subject (known whole ()) (whole.part ()) 3 [(.both, 1)] := ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem parts_works : Works parts questions 3 where
  covers := fun _ => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨_, rfl⟩ <;> refine ⟨fifteen ++ five, 3, fun step => ?_, all_right⟩ <;> rw [List.mem_append] <;> constructor
    · rintro (member | member)
      · exact ⟨.fifteen, .inr (by simp [parts]), member⟩
      · exact ⟨.five, .inr (by simp [parts]), member⟩
    · rintro ⟨_ | _ | _, _, member⟩
      · exact .inl member
      · exact .inr member
      · cases member
    · rintro (member | member)
      · exact ⟨.fifteen, by simp [Course.all, parts], member⟩
      · exact ⟨.five, by simp [Course.all, parts], member⟩
    · rintro ⟨_ | _ | _, _, member⟩
      · exact .inl member
      · exact .inr member
      · cases member
  mastered := by
    rintro (_ | _ | _) _
    · exact ⟨by decide, by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide, by decide +kernel, by decide +kernel⟩
    · exact together_masters
  anchored := fun _ => ⟨together_masters, by simp [questions, parts, tasks],
    fun _ _ way can move member => ⟨(.both, 1), by simp [questions, parts], all_used _ (steps_of_way can move member)⟩⟩

theorem whole_works : Works whole atOnce 3 where
  covers := fun _ => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨_, rfl⟩ <;> refine ⟨fifteen ++ five, 3, fun step => ⟨fun member => ⟨(), ?_, member⟩, fun ⟨_, _, member⟩ => member⟩, all_right⟩
    · exact .inl rfl
    · simp [Course.all, whole]
  mastered := fun _ _ => whole_masters
  anchored := fun _ => ⟨whole_masters, by simp [atOnce, tasks],
    fun _ _ way can move member => ⟨(.both, 1), by simp [atOnce], all_used _ (steps_of_way can move member)⟩⟩

/-- One sum at a time costs 10 with a load of 3. The last skill costs nothing. -/
theorem parts_takes : LearnableIn parts questions 10 3 :=
  ⟨3, fun _ => [], parts_works, fun skill member => (parts_works.mastered skill member).practises, by decide +kernel, by decide +kernel⟩

/-- Both at once can cost 13 with a load of 4. -/
theorem whole_takes : LearnableIn whole atOnce 13 4 := ⟨3, fun _ => [], whole_works, fun _ _ => whole_masters.practises, by decide +kernel, by decide +kernel⟩

/-- Learning one sum at a time is better. -/
theorem parts_better : Better parts whole questions atOnce := by
  refine ⟨⟨3, parts_works⟩, ⟨3, whole_works⟩, fun total most ⟨count, habits, works, practised, cost, most_⟩ => ⟨10, 3, parts_takes, ?_, ?_⟩⟩
  · have := learning_least subject (works.mastered () (by decide)) (practised () (by decide))
    have same : ((((fresh (known whole ()) (whole.part ())).map Step.least).sum : Nat) : Rat) = 10 := by decide +kernel
    rw [same] at this
    rw [← cost]
    show (10 : Rat) ≤ learning subject _ _ (habits ()) _ _ + 0
    rw [Rat.add_zero]; exact this
  · have : 4 ≤ maxLoad whole atOnce count habits := by
      refine le_highest (List.mem_map.mpr ⟨(), by decide, rfl⟩) ?_
      rw [load_same subject (works.mastered () (by decide)) whole_masters]
      exact load_least subject (.both, 1) (by decide) (by decide +kernel)
    exact ⟨by omega, .inr (by omega)⟩

#print axioms parts_better
end Ink.ComparingExamples
