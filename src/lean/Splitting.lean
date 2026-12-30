import Better

/-! When teaching something as two skills is better than teaching it as one, when their order matters, and when an edge makes a DAG better. All of this holds whatever the tasks are.

A skill is meant in full here: column addition contains the digit sums, whether or not another skill teaches them first. What was taught first is only no longer new in it. -/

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

theorem Whole.effort (whole : Whole course all) (finding : Nat → Nat) : learningEffort course finding = Ink.effort [] all finding := by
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

theorem InTurn.learning (turn : InTurn course first second) : (∀ finding, learningEffort course finding = Ink.effort [] first finding + Ink.effort first second finding) ∧
    learningLoad course = max (Ink.load [] first) (Ink.load first second) := by
  obtain ⟨one, other, both, before, rfl, rfl⟩ := turn
  have known_ := known_turn both before
  have same := skill_same (known := known course other) (known' := course.part one) (part := course.part other) (part' := course.part other) fun entry => by rw [mem_fresh, mem_fresh, known_.2]
  simp [learningEffort, learningLoad, both, known_.1, same]

omit [∀ first second, Decidable (course.dag.before first second)] in
theorem InTurn.everything (turn : InTurn course first second) : everything course = first ++ second := by
  obtain ⟨one, other, both, _, rfl, rfl⟩ := turn
  simp [Ink.everything, both]

end InTurn

section Tasks

variable {Skill Skill' : Type} {one : Course (learner subject asked) Skill} {other : Course (learner subject asked) Skill'}
  [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)] (covers : Covers tasks one) (covers' : Covers tasks other)
  (asks : covers.asks.ask = covers'.asks.ask)
include asks

/-- DAGs that teach the same rules and limits, and ask for the tasks in the same way, are compared by their learning effort and load alone. -/
theorem same_rules (same : ∀ entry, entry ∈ everything one ↔ entry ∈ everything other) (effort_ : ∀ {finding}, Finding finding → learningEffort one finding ≤ learningEffort other finding)
    (load_ : learningLoad one ≤ learningLoad other) : NoWorse (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ := by
  refine ⟨effort_, load_, fun tag input limit within => ?_, fun tag input limit within => ?_⟩
  · show LoadWithin one (covers.asks.ask tag input) limit
    rw [asks]; exact doing_same same within
  · show WorkWithin one (covers.asks.ask tag input) limit
    rw [asks]; exact work_same same within

/-- Teaching the first part before the second is better than teaching all of it as one skill, if there is something new in both. The second skill may repeat the first in full. -/
theorem split_better {all : List (Entry Mark)} (turn : InTurn one first second) (whole : Whole other all) (same : ∀ entry, entry ∈ all ↔ entry ∈ first ∨ entry ∈ second)
    (some_ : fresh [] first ≠ []) (some' : fresh first second ≠ []) : Better (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ := by
  have all_ := skill_same (known := []) (known' := []) (part := all) (part' := first ++ second) fun entry => by simp only [mem_fresh, same, List.mem_append]
  refine .of_effort finding_id (same_rules covers covers' asks (fun entry => by rw [turn.everything, whole.everything, List.mem_append, same]) (fun fine => ?_) ?_) ?_
  · rw [turn.learning.1, whole.effort, all_.1]; exact effort_split [] first second fine
  · rw [turn.learning.2, whole.load, all_.2]; exact Nat.max_le.mpr (load_split [] first second)
  · show learningEffort one id < learningEffort other id
    rw [turn.learning.1, whole.effort, all_.1]; exact effort_builds (known := []) some_ some'

/-- If one skill is a part of another, teaching the part first is better than teaching it last. Once the larger skill is mastered, nothing of the part is new. -/
theorem part_first (turn : InTurn one first second) (turn' : InTurn other second first) (inside : ∀ entry ∈ first, entry ∈ second)
    (some_ : fresh [] first ≠ []) (some' : fresh first second ≠ []) : Better (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ := by
  have all_ := skill_same (known := []) (known' := []) (part := second) (part' := first ++ second) fun entry => by
    simp only [mem_fresh, List.mem_append]; exact ⟨fun there => ⟨.inr there.1, there.2⟩, fun there => ⟨there.1.elim (inside entry) id, there.2⟩⟩
  have none_ : fresh second first = [] := List.eq_nil_iff_forall_not_mem.mpr fun entry there => (mem_fresh.mp there).2 (inside entry (mem_fresh.mp there).1)
  have after : (∀ finding, effort second first finding = 0) ∧ load second first = 0 := by simp [effort, load, none_, search]
  refine .of_effort finding_id (same_rules covers covers' asks (fun entry => by rw [turn.everything, turn'.everything, List.mem_append, List.mem_append, Or.comm]) (fun fine => ?_) ?_) ?_
  · rw [turn.learning.1, turn'.learning.1, after.1, all_.1]; exact effort_split [] first second fine
  · rw [turn.learning.2, turn'.learning.2, after.2, all_.2, Nat.max_zero]; exact Nat.max_le.mpr (load_split [] first second)
  · show learningEffort one id < learningEffort other id
    rw [turn.learning.1, turn'.learning.1, after.1, all_.1]; exact effort_builds (known := []) some_ some'

/-- If neither part repeats anything of the other, the order of the two makes no difference. The author has to decide it in some other way. -/
theorem turn_around (turn : InTurn one first second) (turn' : InTurn other second first) (apart : ∀ entry ∈ first, entry ∉ second) :
    NoWorse (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ := by
  have early := skill_alone apart
  have late := skill_alone fun entry (here : entry ∈ second) there => apart entry there here
  refine same_rules covers covers' asks (fun entry => by rw [turn.everything, turn'.everything, List.mem_append, List.mem_append, Or.comm]) (fun _ => Nat.le_of_eq ?_) (Nat.le_of_eq ?_)
  · simp only [turn.learning, turn'.learning, early, late, Nat.add_comm]
  · simp only [turn.learning, turn'.learning, early, late, Nat.max_comm]

end Tasks

/-! What edges do in any DAG. -/

section Edges

variable {Skill : Type} {one other : Course (learner subject asked) Skill} [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)]
  (skills : one.dag.vertices = other.dag.vertices) (parts : one.part = other.part)
include skills

omit [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)] in
include parts in
theorem everything_same (entry : Entry Mark) : entry ∈ everything one ↔ entry ∈ everything other := by unfold everything; rw [skills, parts]

variable (more : ∀ first second, other.dag.before first second → one.dag.before first second)
include parts more

theorem known_more {skill : Skill} {entry : Entry Mark} (there : entry ∈ known other skill) : entry ∈ known one skill := by
  simp only [known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, skills, parts] at there ⊢
  obtain ⟨earlier, ⟨here, before⟩, there⟩ := there
  exact ⟨earlier, ⟨here, more _ _ before⟩, there⟩

theorem fresh_more {skill : Skill} : ∀ entry ∈ fresh (known one skill) (one.part skill), entry ∈ fresh (known other skill) (other.part skill) := fun entry there => by
  rw [mem_fresh] at there ⊢; exact ⟨parts ▸ there.1, fun back => there.2 (known_more skills parts more back)⟩

/-- Take the same skills with more edges between them. This is better exactly if some skill contains something that is now taught before it and wasn't before. So an edge helps exactly if what it
puts before a skill teaches a part of the skill that nothing else before the skill teaches. -/
theorem edges_better (covers : Covers tasks one) (covers' : Covers tasks other) (asks : covers.asks.ask = covers'.asks.ask) :
    Better (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ ↔ ∃ skill ∈ one.dag.vertices, ∃ entry ∈ one.part skill, entry ∈ known one skill ∧ entry ∉ known other skill := by
  have sub := fun skill => skill_sub (fresh_more skills parts more (skill := skill))
  have no_worse : NoWorse (tasks := tasks) ⟨one, covers⟩ ⟨other, covers'⟩ := by
    refine same_rules covers covers' asks (everything_same skills parts) (fun fine => ?_) ?_
    · unfold learningEffort; rw [← skills]; exact sum_le fun skill _ => (sub skill).1 fine
    · unfold learningLoad; rw [← skills]
      refine max_le.mpr fun _ found => ?_
      obtain ⟨skill, member, rfl⟩ := List.mem_map.mp found
      exact Nat.le_trans (sub skill).2 (le_max (List.mem_map.mpr ⟨skill, member, rfl⟩))
  constructor
  · intro better
    refine Classical.byContradiction fun none_ => better.2 ?_
    have same : ∀ skill ∈ one.dag.vertices, (∀ finding, effort (known one skill) (one.part skill) finding = effort (known other skill) (other.part skill) finding) ∧
        load (known one skill) (one.part skill) = load (known other skill) (other.part skill) := fun skill member => skill_same fun entry => ⟨fresh_more skills parts more entry, fun there => by
      rw [mem_fresh] at there ⊢
      have here : entry ∈ one.part skill := parts ▸ there.1
      exact ⟨here, fun back => none_ ⟨skill, member, entry, here, back, there.2⟩⟩⟩
    refine same_rules covers' covers asks.symm (fun entry => (everything_same skills parts entry).symm) (fun _ => Nat.le_of_eq ?_) (Nat.le_of_eq ?_)
    · unfold learningEffort; rw [← skills]; exact congrArg _ (List.map_congr_left fun skill member => ((same skill member).1 _).symm)
    · unfold learningLoad; rw [← skills]; exact congrArg _ (List.map_congr_left fun skill member => (same skill member).2.symm)
  · rintro ⟨skill, member, entry, here, there, new_⟩
    refine .of_effort finding_id no_worse ?_
    show learningEffort one id < learningEffort other id
    unfold learningEffort; rw [← skills]
    refine sum_lt (fun skill _ => (sub skill).1 finding_id) ⟨skill, member, ?_⟩
    have less := (edge_helps (known := known other skill) (known one skill) (one.part skill) finding_id).mpr ⟨entry, there, here, new_⟩
    rw [parts] at less ⊢
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq ((skill_same fun other_ => ?_).1 id)) less
    rw [mem_fresh, mem_fresh, List.mem_append, not_or]
    exact ⟨fun there => ⟨there.1, fun back => there.2 (known_more skills parts more back), there.2⟩, fun there => ⟨there.1, there.2.2⟩⟩

end Edges

end Ink
