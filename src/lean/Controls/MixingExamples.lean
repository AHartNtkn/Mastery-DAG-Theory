import Comparing
import Filling

/-! Two ways to teach four sums that share their numbers: 7 + 8, 7 + 3, 2 + 8 and 2 + 3. One DAG gives each sum a lesson of its own and then practises all
four together. The other mixes them from the start. In a lesson of its own a sum can be answered from one of its numbers, so all four are new again
when they are first mixed, and the separate lessons cost twice as much. -/

set_option autoImplicit false

namespace Ink.MixingExamples

open Mastery

abbrev Question := Nat × Nat
def subject : Subject Nat Question where
  page | (a, b) => [((0, 0), a), ((0, 1), b)]
  right | (a, b), page => page.at (0, 2) = some (100 + a + b)
def fact (pair : Question) : Entry Nat := .step (see [((0, 0), some pair.1), ((0, 1), some pair.2)] (0, 2) (100 + pair.1 + pair.2))
def four : List Question := [(7, 8), (7, 3), (2, 8), (2, 3)]
def ask (questions : List Question) : Weights Question := questions.map (·, 1)
/-- The only task is to do all of these sums. -/
def tasks : Unit → Question → Prop := fun _ question => question ∈ four

inductive Skill where
  | one (which : Fin 4) | mixed
deriving DecidableEq

def lessons : List Skill := [.one 0, .one 1, .one 2, .one 3, .mixed]

theorem every_lesson : ∀ skill, skill ∈ lessons := by
  rintro (which | _)
  · revert which; decide
  · decide

/-- One sum in each lesson, and then all of them. The last skill teaches nothing new. -/
def apart : Course (learner subject tasks) Skill where
  dag := {
    vertices := lessons
    nodup := by decide
    before := fun first second => first ≠ .mixed ∧ second = .mixed
    ends := fun first second _ => ⟨every_lesson first, every_lesson second⟩
    irrefl := by rintro _ ⟨one, two⟩; exact one two
    trans := by rintro _ _ _ ⟨_, two⟩ ⟨three, _⟩; exact absurd two three }
  part := fun | .one which => [fact four[which]] | .mixed => []
  anchor _ := .mixed
  taught _ := by decide
  writing := ()

/-- All four sums in one skill. -/
def together : Course (learner subject tasks) Unit where
  dag := {
    vertices := [()]
    nodup := by decide
    before := fun _ _ => False
    ends := by simp
    irrefl := by simp
    trans := by simp }
  part _ := four.map fact
  anchor _ := ()
  taught _ := by decide
  writing := ()

instance (first second : Skill) : Decidable (apart.dag.before first second) := inferInstanceAs (Decidable (_ ∧ _))
instance (first second : Unit) : Decidable (together.dag.before first second) := inferInstanceAs (Decidable False)

def questions : Skill → Weights Question
  | .one which => ask [four[which]]
  | .mixed => ask four
def atOnce : Unit → Weights Question := fun _ => ask four

theorem all_right : ∀ question ∈ four, EndsRight (four.map fact) (subject.right question) 2 (subject.start question) := by decide +kernel
theorem all_used : ∀ entry ∈ four.map fact, ∃ pair ∈ ask four, waysWith subject (four.map fact) entry 2 pair.1 ≠ [] := by decide +kernel

theorem same (skills : Skill → Prop) (every : ∀ which, skills (.one which)) (entry : Entry Nat) : entry ∈ four.map fact ↔ apart.parts skills entry := by
  constructor
  · intro member
    obtain ⟨which, rfl⟩ : ∃ which : Fin 4, entry = fact four[which] := by revert entry; decide +kernel
    exact ⟨.one which, every which, List.mem_singleton.mpr rfl⟩
  · rintro ⟨which | _, _, member⟩
    · rw [List.mem_singleton.mp member]; exact (by decide +kernel : ∀ which : Fin 4, fact four[which] ∈ four.map fact) which
    · cases member

theorem mixed_masters : Masters subject (known apart .mixed) (apart.part .mixed) 2 (ask four) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem together_masters : Masters subject (known together ()) (together.part ()) 2 (ask four) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem apart_works : Works apart questions 2 where
  covers := fun _ => ⟨fun ⟨question, member⟩ => ⟨_, 2, same _ fun _ => .inr (by simp [apart]), all_right question member⟩,
    fun ⟨question, member⟩ => ⟨_, 2, same _ fun which => every_lesson _, all_right question member⟩⟩
  mastered := by
    have each : ∀ skill ∈ lessons, Masters subject (known apart skill) (apart.part skill) 2 (questions skill) := fun skill member =>
      ⟨by revert skill; decide +kernel, by revert skill; decide +kernel, by revert skill; decide +kernel⟩
    exact each
  anchored := fun _ => ⟨mixed_masters, by simp [questions, apart, ask, tasks, four],
    fun _ _ _ _ entry member _ => all_used entry member⟩

theorem together_works : Works together atOnce 2 where
  covers := fun _ => ⟨fun ⟨question, member⟩ => ⟨four.map fact, 2, fun _ => ⟨fun member => ⟨(), .inl rfl, member⟩, fun ⟨_, _, member⟩ => member⟩, all_right question member⟩,
    fun ⟨question, member⟩ => ⟨four.map fact, 2, fun _ => ⟨fun member => ⟨(), by simp [Course.all, together], member⟩, fun ⟨_, _, member⟩ => member⟩, all_right question member⟩⟩
  mastered := fun _ _ => together_masters
  anchored := fun _ => ⟨together_masters, by simp [atOnce, ask, tasks, four], fun _ _ _ _ entry member _ => all_used entry member⟩

/-- All four sums are new again when they are first mixed. -/
theorem again : newAgain apart questions .mixed = four.map fact := by
  rw [newAgain_is (count := 2) (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- One sum in each lesson costs 24, and mixing them from the start costs 12. The load is the same. -/
theorem numbers : totalLearning apart questions 2 = 24 ∧ maxLoad apart questions 2 = 4 ∧ totalLearning together atOnce 2 = 12 ∧ maxLoad together atOnce 2 = 4 := by
  have first : ∀ which, newAgain apart questions (.one which) = [] := fun _ => newAgain_first (by simp [apart])
  have mixed := taught_only (course := together) (questions := atOnce) 2 fun _ _ => newAgain_first (by simp [together])
  rw [mixed.1, mixed.2]
  simp only [totalLearning, maxLoad, show apart.dag.vertices = lessons from rfl, lessons, List.map_cons, List.map_nil, skillCost, skillLoad, first, again]
  decide +kernel

theorem apart_ready (more : Nat) : Ready subject (2 + more) (everything apart) (apart.dag.vertices.map (practiceOf apart questions)) four :=
  ready_always (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) more
theorem together_ready (more : Nat) : Ready subject (2 + more) (everything together) (together.dag.vertices.map (practiceOf together atOnce)) four :=
  ready_always (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) more

/-- In both DAGs the practice ends with all four sums, and that is enough for them. -/
theorem both_enough (mix : Mix tasks) : PractisedEnough apart questions mix ∧ PractisedEnough together atOnce mix := by
  have only : ∀ tag, ∀ question ∈ (mix.problems tag).map (·.1), question ∈ four := fun tag question member => by
    obtain ⟨pair, there, rfl⟩ := List.mem_map.mp member
    exact (mix.fair tag pair there).1
  exact ⟨⟨2, fun more tag => (apart_ready more).only (only tag)⟩, ⟨2, fun more tag => (together_ready more).only (only tag)⟩⟩

/-- So mixing from the start is better, however often each sum is asked for. -/
theorem mixing_better (mix : Mix tasks) : Better mix together apart atOnce questions := by
  refine better_of_same together_works apart_works (fun entry => ?_) ?_ ?_ (.inl ?_) mix (both_enough mix).symm
  · show entry ∈ four.map fact ++ [] ↔ entry ∈ everything apart
    rw [show everything apart = four.map fact by decide +kernel, List.append_nil]
  · rw [numbers.1, numbers.2.2.1]; decide
  · rw [numbers.2.1, numbers.2.2.2]; decide
  · rw [numbers.1, numbers.2.2.1]; decide

#print axioms mixing_better
end Ink.MixingExamples
