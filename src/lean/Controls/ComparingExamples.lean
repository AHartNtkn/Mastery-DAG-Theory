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
  right question page := (question = .right || page.at (0, 2) = some 15) && (question = .left || page.at (1, 2) = some 5) &&
    page.at (0, 3) = none && page.at (1, 3) = none

/-- The only task is to do the page with both sums. -/
def tasks : Unit → Question → Prop := fun _ question => question = .both

/-- The task gives 7, 8, 2 and 3, and wants the sum of the first two and the sum of the other two. -/
def pairs (_ : Unit) : Contracts.Task Unit (Nat × Nat) := ⟨⟨()⟩, fun _ sums => sums = (7 + 8, 2 + 3), fun _ => ⟨_, rfl⟩⟩

def content : Content (fun _ : Unit => Unit) (fun _ => Nat × Nat) where
  Kind := Unit
  Value _ := Nat
  question _ _ := [⟨(), 7⟩, ⟨(), 8⟩, ⟨(), 2⟩, ⟨(), 3⟩]
  answer _ sums := [⟨(), sums.1⟩, ⟨(), sums.2⟩]

/-- Both DAGs ask it on the page with both sums. Every number is one mark. -/
def asks : Asks pairs content subject tasks := .plain (fun _ number => [number]) (fun _ _ _ => List.singleton_inj.mp)
  (fun _ => { value := fun index => { first := ([(0, 0), (0, 1), (1, 0)] : List Site).getD index (1, 1), step := (0, 1) }, answer := fun index => { first := ([(0, 2), (1, 2)] : List Site).getD index (0, 3), step := (0, 1) } })
  (fun _ => ⟨fun _ same => (by cases same), fun _ => ⟨rfl, rfl⟩⟩)
  (fun _ _ => .both) (fun _ _ => ⟨fun here => ⟨(), here⟩, fun ⟨_, here⟩ => here⟩) (fun _ _ _ => rfl) (fun _ _ => Sheet.apart_marks (marks := [7, 8, 2, 3]) (fun _ => rfl) fun one other less inside => by
    match one, other with
    | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => decide
    | _, _ + 4 => simp at inside; omega
    | _ + 1, 1 | _ + 2, 2 | _ + 3, 3 => omega) (by
    intro _ _ page fine
    simp [subject] at fine
    refine ⟨_, rfl, fun index value here => ?_, fun one other first second here there less place few place' few' => ?_, fine.1.2⟩
    rotate_left
    · match one, other with
      | 0, 1 =>
        cases here; cases there
        obtain rfl : place = 0 := Nat.lt_one_iff.mp few
        obtain rfl : place' = 0 := Nat.lt_one_iff.mp few'
        decide
      | _ + 1, 1 | _, 0 => omega
      | _, _ + 2 => cases there
    match index with
    | 0 =>
      cases here
      refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place few => ?_, by decide, fun given => (by simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Track.front, Place.site, Page.at] at given)⟩
      · match place with | 0 => exact fine.1.1.1 | 1 => exact fine.1.2
      · match place with | 0 | 1 => simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
    | 1 =>
      cases here
      refine ⟨List.cons_ne_nil _ _, fun place few => ?_, fun place few => ?_, by decide, fun given => (by simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Track.front, Place.site, Page.at] at given)⟩
      · match place with | 0 => exact fine.1.1.2 | 1 => exact fine.2
      · match place with | 0 | 1 => simp [content, Sheet.page, Sheet.draw, Sheet.printed, Track.at, Place.site, Page.at]
    | _ + 2 => cases here)

def fifteen : List (Entry Nat) := steps [see [((0, 0), some 7), ((0, 1), some 8)] (0, 2) 15]
def five : List (Entry Nat) := steps [see [((0, 0), some 2), ((0, 1), some 3)] (0, 2) 5]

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

instance (first second : Skill) : Decidable (parts.dag.before first second) := inferInstanceAs (Decidable (_ ∧ _))
instance (first second : Unit) : Decidable (whole.dag.before first second) := inferInstanceAs (Decidable False)

def questions : Skill → Weights Question
  | .fifteen => [(.left, 1)]
  | .five => [(.right, 1)]
  | .together => [(.both, 1)]
def atOnce : Unit → Weights Question := fun _ => [(.both, 1)]

/-- Both DAGs give the learner these steps for the task, and all of them come up in it. -/
theorem all_used : ∀ step ∈ fifteen ++ five, waysWith subject (fifteen ++ five) step 3 .both ≠ [] := by decide +kernel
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
    fun _ _ _ _ entry member _ => ⟨(.both, 1), by simp [questions, parts], all_used entry member⟩⟩

theorem whole_works : Works whole atOnce 3 where
  covers := fun _ => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨_, rfl⟩ <;> refine ⟨fifteen ++ five, 3, fun step => ⟨fun member => ⟨(), ?_, member⟩, fun ⟨_, _, member⟩ => member⟩, all_right⟩
    · exact .inl rfl
    · simp [Course.all, whole]
  mastered := fun _ _ => whole_masters
  anchored := fun _ => ⟨whole_masters, by simp [atOnce, tasks],
    fun _ _ _ _ entry member _ => ⟨(.both, 1), by simp [atOnce], all_used entry member⟩⟩

/-- Nothing is new again on the page with both sums, because no shorter cue goes wrong there. The two sums have no number in common. -/
theorem never_again : ∀ skill ∈ parts.dag.vertices, newAgain parts questions skill = [] := by
  rintro (_ | _ | _) _
  · exact newAgain_first (by simp [parts])
  · exact newAgain_first (by simp [parts])
  · rw [newAgain_is (count := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- There is as much to learn either way: 6. One sum at a time has a load of 4, and both at once have a load of 5. -/
theorem numbers : totalLearning parts = 6 ∧ maxLoad parts questions 3 = 4 ∧ totalLearning whole = 6 ∧ maxLoad whole atOnce 3 = 5 := by
  rw [taught_only 3 never_again, taught_only (course := whole) (questions := atOnce) 3 fun _ _ => newAgain_first (by simp [whole])]; decide +kernel

/-- In both DAGs the practice is enough for the page with both sums. Looking at one number of each sum would be enough there. -/
theorem both_enough (mix : Mix tasks) : PractisedEnough parts questions mix ∧ PractisedEnough whole atOnce mix := by
  have only : ∀ tag, ∀ question ∈ (mix.problems tag).map (·.1), question ∈ [Question.both] := fun tag question member => by
    obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
    exact List.mem_singleton.mpr (mix.fair tag pair there).1
  have one : Ready subject 3 (everything parts) (parts.dag.vertices.map (practiceOf parts questions)) [.both] :=
    ready_of_one (one := practiceOf parts questions .together) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  have two : Ready subject 3 (everything whole) (whole.dag.vertices.map (practiceOf whole atOnce)) [.both] :=
    ready_of_one (one := practiceOf whole atOnce ()) (by decide +kernel) (List.mem_map.mpr ⟨_, by decide, rfl⟩) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨3, fun more tag => (one.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only (only tag)⟩,
    ⟨3, fun more tag => (two.always (by decide +kernel) (by decide +kernel) (by decide +kernel) more).only (only tag)⟩⟩

/-- Learning one sum at a time is better, however often each problem comes up. The work of the tasks is the same, because the rules are. -/
theorem parts_better (problems : Problems fun _ : Unit => Unit) : Better problems asks asks parts whole questions atOnce := by
  refine better_of_same asks parts_works whole_works (fun entry => ?_) ?_ ?_ (.inr ?_) problems (both_enough _)
  · show entry ∈ fifteen ++ (five ++ []) ↔ entry ∈ (fifteen ++ five) ++ []
    simp
  · rw [numbers.1, numbers.2.2.1]; decide
  · rw [numbers.2.1, numbers.2.2.2]; decide
  · rw [numbers.2.1, numbers.2.2.2]; decide

end Ink.ComparingExamples
