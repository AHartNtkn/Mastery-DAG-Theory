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

theorem Whole.effort (whole : Whole course all) {limit : Nat} (within : EffortWithin course limit) : ∃ each, Within [] all each ∧ ((fresh [] all).map each).sum ≤ limit := by
  obtain ⟨skill, only, rfl⟩ := whole
  obtain ⟨each, within, total⟩ := within
  have none_ := known_whole only
  exact ⟨each skill, none_ ▸ within skill (by simp [only]), by simpa [only, none_] using total⟩

theorem Whole.load (whole : Whole course all) {limit : Nat} (within : LearningWithin course limit) : Within [] all fun _ => limit := by
  obtain ⟨skill, only, rfl⟩ := whole
  exact known_whole only ▸ within skill (by simp [only])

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

theorem InTurn.least (turn : InTurn course first second) : leastEffort course = Ink.least [] first + Ink.least first second := by
  obtain ⟨one, other, both, before, rfl, rfl⟩ := turn
  have known_ := known_turn both before
  have same : Ink.least (known course other) (course.part other) = Ink.least (course.part one) (course.part other) := ((fresh_perm known_.2 fun _ => Iff.rfl).map _).sum_nat
  simp [leastEffort, both, known_.1, same]

theorem InTurn.effort (turn : InTurn course first second) {limit : Nat} : EffortWithin course limit ↔
    ∃ early late, Within [] first early ∧ Within first second late ∧ ((fresh [] first).map early).sum + ((fresh first second).map late).sum ≤ limit := by
  obtain ⟨one, other, both, before, rfl, rfl⟩ := turn
  have known_ := known_turn both before
  have same := fun each : Entry Mark → Nat => ((fresh_perm known_.2 fun entry => (Iff.rfl : entry ∈ course.part other ↔ _)).map each).sum_nat
  constructor
  · rintro ⟨each, within, total⟩
    refine ⟨each one, each other, known_.1 ▸ within one (by simp [both]), (within other (by simp [both])).same (fun entry => (known_.2 entry).symm) fun _ => Iff.rfl, ?_⟩
    simpa [both, known_.1, same] using total
  · rintro ⟨early, late, first_, second_, total⟩
    classical
    have apart : other ≠ one := fun same => course.dag.irrefl _ (same ▸ before)
    refine ⟨fun skill => if skill = one then early else late, fun skill member => ?_, ?_⟩
    · rw [both] at member
      rcases List.mem_cons.mp member with rfl | member
      · rw [known_.1]; simpa using first_
      · obtain rfl := List.mem_singleton.mp member
        simpa [apart] using second_.same known_.2 fun _ => Iff.rfl
    · simpa [both, known_.1, same, apart] using total

theorem InTurn.load (turn : InTurn course first second) {limit : Nat} : LearningWithin course limit ↔ Within [] first (fun _ => limit) ∧ Within first second fun _ => limit := by
  obtain ⟨one, other, both, before, rfl, rfl⟩ := turn
  have known_ := known_turn both before
  constructor
  · exact fun within => ⟨known_.1 ▸ within one (by simp [both]), (within other (by simp [both])).same (fun entry => (known_.2 entry).symm) fun _ => Iff.rfl⟩
  · intro ⟨first_, second_⟩ skill member
    rw [both] at member
    rcases List.mem_cons.mp member with rfl | member
    · rw [known_.1]; exact first_
    · obtain rfl := List.mem_singleton.mp member
      exact second_.same known_.2 fun _ => Iff.rfl

omit [∀ first second, Decidable (course.dag.before first second)] in
theorem InTurn.everything (turn : InTurn course first second) : everything course = first ++ second := by
  obtain ⟨one, other, both, _, rfl, rfl⟩ := turn
  simp [Ink.everything, both]

end InTurn

/-- Teaching the first part before the second is better than teaching both as one skill, if something in the second part takes more while the first is still new than it ever does once
the first is mastered. This holds whatever the tasks are. -/
theorem split_better {Skill Skill' : Type} {turn : Course (learner subject asked) Skill} {whole : Course (learner subject asked) Skill'}
    [∀ first second, Decidable (turn.dag.before first second)] [∀ first second, Decidable (whole.dag.before first second)] (covers : Covers tasks turn) (covers' : Covers tasks whole)
    (asks : covers.asks.ask = covers'.asks.ask) (turn_ : InTurn turn first second) (whole_ : Whole whole (first ++ second)) (limits_ : ∀ stop, .limit stop ∈ second → .limit stop ∈ first) {entry : Entry Mark} (there : entry ∈ fresh first second) {less more : Nat} (lower : less < more)
    (together : entry.Takes (first ++ second) (fresh [] (first ++ second)) more) (least_ : entry.least ≤ less)
    (apart : ∀ cost, entry.Takes (first ++ second) (fresh first second) cost → cost ≤ less) : Better (tasks := tasks) ⟨turn, covers⟩ ⟨whole, covers'⟩ := by
  have drops : ∀ limit, EffortWithin whole limit → ∃ less < limit, EffortWithin turn less := fun limit within => by
    obtain ⟨each, within, total⟩ := whole_.effort within
    obtain ⟨each', one, other, lower⟩ := within.builds (known := []) limits_ there lower together least_ apart
    exact ⟨_, Nat.lt_of_lt_of_le lower total, turn_.effort.mpr ⟨each', each', one, other, Nat.le_refl _⟩⟩
  have same : ∀ entry, entry ∈ everything turn ↔ entry ∈ everything whole := fun entry => by rw [turn_.everything, whole_.everything]
  refine ⟨⟨?_, fun limit within => ?_, fun limit within => ?_, fun tag input limit within => ?_, fun tag input limit within => ?_⟩, fun back => ?_⟩
  · exact Nat.le_of_eq (turn_.least.trans ((least_split [] first second).symm.trans whole_.least.symm))
  · obtain ⟨less, lower, each, fine, total⟩ := drops limit within
    exact ⟨each, fine, Nat.le_trans total (Nat.le_of_lt lower)⟩
  · exact turn_.load.mpr ((whole_.load within).split (known := []) limits_)
  · show LoadWithin turn (covers.asks.ask tag input) limit
    rw [asks]; exact doing_same same within
  · show WorkWithin turn (covers.asks.ask tag input) limit
    rw [asks]; exact work_same same within
  · obtain ⟨skill, only, _⟩ := whole_
    obtain ⟨limit, within, none_⟩ := smallest (does := EffortWithin whole) ⟨fun skill => Entry.most (fresh (known whole skill) (whole.part skill)), fun _ _ => within_most _ _, Nat.le_refl _⟩
    obtain ⟨less, less_, within⟩ := drops limit within
    exact none_ less less_ (back.effort less within)

/-- If nothing in the first part goes by a mark that something else in it leaves, and there are no limits, then turning the two parts around makes nothing worse. So this doesn't say
which of them should come first. -/
theorem turn_around {Skill Skill' : Type} {one : Course (learner subject asked) Skill} {other : Course (learner subject asked) Skill'}
    [∀ first second, Decidable (one.dag.before first second)] [∀ first second, Decidable (other.dag.before first second)] (covers : Covers tasks one) (covers' : Covers tasks other)
    (asks : covers.asks.ask = covers'.asks.ask) (one_ : InTurn one first second) (other_ : InTurn other second first) (none_ : ∀ stop, .limit stop ∉ first ++ second)
    (apart : ∀ entry ∈ first, entry ∉ second) (flat : ∀ entry ∈ first, entry.most (fresh [] first) = entry.least) : NoWorse (tasks := tasks) ⟨other, covers'⟩ ⟨one, covers⟩ := by
  have apart' : ∀ entry ∈ second, entry ∉ first := fun entry here there => apart entry there here
  have swap : ∀ early late : Entry Mark → Nat, Within [] first early → Within first second late → Within [] second late ∧ Within second first early := fun early late first_ second_ =>
    ⟨second_.grow (fun _ there => List.mem_append.mpr (.inr there)) (fun stop there => absurd there (none_ stop)) (fun _ there => fresh_apart apart' ▸ there), fun entry there => by
      have fine := (first_ entry (fresh_apart apart ▸ there)).1
      refine ⟨fine, fun cost takes => Nat.le_trans (takes_most takes) ?_⟩
      rw [fresh_apart apart, flat entry (mem_fresh.mp there).1]; exact fine⟩
  have same : ∀ entry, entry ∈ everything other ↔ entry ∈ everything one := fun entry => by rw [one_.everything, other_.everything]; simp [Or.comm]
  refine ⟨?_, fun limit within => ?_, fun limit within => ?_, fun tag input limit within => ?_, fun tag input limit within => ?_⟩
  · refine Nat.le_of_eq (other_.least.trans (.trans ?_ one_.least.symm))
    unfold Ink.least; rw [fresh_apart apart, fresh_apart apart', Nat.add_comm]
  · obtain ⟨early, late, first_, second_, total⟩ := one_.effort.mp within
    have both := swap early late first_ second_
    refine other_.effort.mpr ⟨late, early, both.1, both.2, ?_⟩
    rw [fresh_apart apart'] at total; rw [fresh_apart apart, Nat.add_comm]; exact total
  · have both := one_.load.mp within
    exact other_.load.mpr (swap _ _ both.1 both.2)
  · show LoadWithin other (covers'.asks.ask tag input) limit
    rw [← asks]; exact doing_same same within
  · show WorkWithin other (covers'.asks.ask tag input) limit
    rw [← asks]; exact work_same same within

end Ink
