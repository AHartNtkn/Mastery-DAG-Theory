import Better

/-! When teaching something as two skills, one after the other, is better than teaching it as one. -/

set_option autoImplicit false

namespace Ink

open Mastery Contracts

variable {Tag Question Mark : Type} {Input Output : Tag → Type} [DecidableEq Mark] {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {subject : Subject Mark Question} {asked : Tag → Question → Prop} {first second : List (Entry Mark)}

/-- This DAG teaches all of it as one skill. -/
def Whole {Skill : Type} (course : Course (learner subject asked) Skill) (all : List (Entry Mark)) : Prop := ∃ skill, course.dag.vertices = [skill] ∧ course.part skill = all

/-- This DAG teaches the first part, and then the second. -/
def InTurn {Skill : Type} (course : Course (learner subject asked) Skill) (first second : List (Entry Mark)) : Prop :=
  ∃ one other, course.dag.vertices = [one, other] ∧ course.dag.before one other ∧ course.part one = first ∧ course.part other = second

section Whole

variable {Skill : Type} {course : Course (learner subject asked) Skill} [∀ first second, Decidable (course.dag.before first second)] {all : List (Entry Mark)}

theorem known_whole {skill : Skill} (only : course.dag.vertices = [skill]) : known course skill = [] := by
  refine known_first fun other before => ?_
  have := (course.dag.ends _ _ before).1
  rw [only] at this
  exact course.dag.irrefl _ (List.mem_singleton.mp this ▸ before)

theorem Whole.least (whole : Whole course all) : leastEffort course = Ink.least [] all := by
  obtain ⟨skill, only, rfl⟩ := whole
  simp [leastEffort, only, known_whole only]

theorem Whole.effort (whole : Whole course all) : learningEffort course = Ink.effort [] all := by
  obtain ⟨skill, only, rfl⟩ := whole
  simp [learningEffort, only, known_whole only]

theorem Whole.load (whole : Whole course all) : learningLoad course = Ink.load [] all := by
  obtain ⟨skill, only, rfl⟩ := whole
  simp [learningLoad, only, known_whole only]

omit [∀ first second, Decidable (course.dag.before first second)] in
theorem Whole.everything (whole : Whole course all) : everything course = all := by
  obtain ⟨skill, only, rfl⟩ := whole
  simp [Ink.everything, only]

end Whole

section InTurn

variable {Skill : Type} {course : Course (learner subject asked) Skill} [∀ first second, Decidable (course.dag.before first second)]

theorem known_turn {one other : Skill} (both : course.dag.vertices = [one, other]) (before : course.dag.before one other) :
    known course one = [] ∧ ∀ entry, entry ∈ known course other ↔ entry ∈ course.part one := by
  have ends : ∀ {skill later}, course.dag.before skill later → skill = one ∨ skill = other := fun before => by
    have := (course.dag.ends _ _ before).1; rw [both] at this; simpa using this
  constructor
  · refine known_first fun skill earlier => ?_
    rcases ends earlier with rfl | rfl
    · exact course.dag.irrefl _ earlier
    · exact course.dag.irrefl _ (course.dag.trans _ _ _ before earlier)
  · intro entry
    simp only [known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨skill, ⟨_, earlier⟩, there⟩
      rcases ends earlier with rfl | rfl
      · exact there
      · exact absurd earlier (course.dag.irrefl _)
    · exact fun there => ⟨one, ⟨by simp [both], before⟩, there⟩

theorem InTurn.learning (turn : InTurn course first second) : leastEffort course = Ink.least [] first + Ink.least first second ∧
    learningEffort course = Ink.effort [] first + Ink.effort first second ∧ learningLoad course = max (Ink.load [] first) (Ink.load first second) := by
  obtain ⟨one, other, both, before, rfl, rfl⟩ := turn
  have known_ := known_turn both before
  have same := skill_same (known := known course other) (known' := course.part one) (part := course.part other) (part' := course.part other) fun entry => by rw [mem_fresh, mem_fresh, known_.2]
  simp [leastEffort, learningEffort, learningLoad, both, known_.1, same]

omit [∀ first second, Decidable (course.dag.before first second)] in
theorem InTurn.everything (turn : InTurn course first second) : everything course = first ++ second := by
  obtain ⟨one, other, both, _, rfl, rfl⟩ := turn
  simp [Ink.everything, both]

end InTurn

/-- Teaching the first part before the second is better than teaching both as one skill, if something in the second part takes more while the first is still new. This holds whatever the tasks
are. -/
theorem split_better {Skill Skill' : Type} {turn : Course (learner subject asked) Skill} {whole : Course (learner subject asked) Skill'}
    [∀ first second, Decidable (turn.dag.before first second)] [∀ first second, Decidable (whole.dag.before first second)] (covers : Covers tasks turn) (covers' : Covers tasks whole)
    (asks : covers.asks.ask = covers'.asks.ask) (turn_ : InTurn turn first second) (whole_ : Whole whole (first ++ second)) {entry : Entry Mark} (there : entry ∈ fresh first second)
    (more : entry.takes (fresh first second) < entry.takes (fresh [] (first ++ second))) : Better (tasks := tasks) ⟨turn, covers⟩ ⟨whole, covers'⟩ := by
  have same : ∀ entry, entry ∈ everything turn ↔ entry ∈ everything whole := fun entry => by rw [turn_.everything, whole_.everything]
  have lower : learningEffort turn < learningEffort whole := by rw [turn_.learning.2.1, whole_.effort]; exact effort_builds (known := []) there more
  refine ⟨⟨?_, Nat.le_of_lt lower, ?_, fun tag input limit within => ?_, fun tag input limit within => ?_⟩, fun back => Nat.not_le.mpr lower back.effort⟩
  · exact Nat.le_of_eq (turn_.learning.1.trans ((least_split [] first second).symm.trans whole_.least.symm))
  · rw [turn_.learning.2.2, whole_.load]; exact Nat.max_le.mpr (load_split [] first second)
  · show LoadWithin turn (covers.asks.ask tag input) limit
    rw [asks]; exact doing_same same within
  · show WorkWithin turn (covers.asks.ask tag input) limit
    rw [asks]; exact work_same same within

/-- If neither part repeats anything of the other, the order of the two makes no difference. The author has to decide it in some other way. -/
theorem turn_around {Skill Skill' : Type} {one : Course (learner subject asked) Skill} {other : Course (learner subject asked) Skill'}
    [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)] (covers : Covers tasks one) (covers' : Covers tasks other)
    (asks : covers.asks.ask = covers'.asks.ask) (one_ : InTurn one first second) (other_ : InTurn other second first) (apart : ∀ entry ∈ first, entry ∉ second) :
    NoWorse (tasks := tasks) ⟨other, covers'⟩ ⟨one, covers⟩ := by
  have early := skill_alone apart
  have late := skill_alone fun entry (here : entry ∈ second) there => apart entry there here
  have same : ∀ entry, entry ∈ everything other ↔ entry ∈ everything one := fun entry => by rw [one_.everything, other_.everything]; simp [Or.comm]
  refine ⟨Nat.le_of_eq ?_, Nat.le_of_eq ?_, Nat.le_of_eq ?_, fun tag input limit within => ?_, fun tag input limit within => ?_⟩
  · simp only [one_.learning, other_.learning, early, late, Nat.add_comm]
  · simp only [one_.learning, other_.learning, early, late, Nat.add_comm]
  · simp only [one_.learning, other_.learning, early, late, Nat.max_comm]
  · show LoadWithin other (covers'.asks.ask tag input) limit
    rw [← asks]; exact doing_same same within
  · show WorkWithin other (covers'.asks.ask tag input) limit
    rw [← asks]; exact work_same same within

end Ink
