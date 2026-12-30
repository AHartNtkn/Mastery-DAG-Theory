import ColumnAddition
import Better

/-! Digit sums before column addition is better than learning both at once.

Both DAGs teach the same rules, for numbers of any length. So the least effort and the work are the same. But whoever learns both at once can come to a column where they have only just
worked out the sum, and then they have to think about two new things: the sum of two digits, and what to do with it in the column. If the sums are mastered, that never happens.

The definitions don't say that the sums should come first. Learning columns before sums is no worse. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.ColumnAddition

open Mastery Decimal Mark

instance : ∀ one other, Decidable (oneSkill.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)
instance {first last : Skill} (different : first ≠ last) : ∀ one other, Decidable ((two first last different).dag.before one other) :=
  fun one other => inferInstanceAs (Decidable (one = first ∧ other = last))
instance : ∀ one other, Decidable (sumsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable ((two _ _ _).dag.before one other))
instance : ∀ one other, Decidable (sumsLast.dag.before one other) := fun one other => inferInstanceAs (Decidable ((two _ _ _).dag.before one other))

/-- The work only depends on what is taught in the end. -/
theorem doing_alike {Skill Skill' : Type} {one : Course (learner subject tasks) Skill} {other : Course (learner subject tasks) Skill'}
    (same : ∀ entry, entry ∈ everything one ↔ entry ∈ everything other) (question : Question) (limit : Nat) :
    (LoadWithin other question limit → LoadWithin one question limit) ∧ (WorkWithin other question limit → WorkWithin one question limit) := ⟨doing_same same, work_same same⟩

def sumsFirstPlan : Plan adding := ⟨sumsFirst, ⟨asks, sumsFirst_valid⟩⟩

def bothPlan : Plan adding := ⟨oneSkill, ⟨asks, oneSkill_valid⟩⟩

def sumsLastPlan : Plan adding := ⟨sumsLast, ⟨asks, sumsLast_valid⟩⟩

theorem same_rules : ∀ entry, entry ∈ everything sumsFirst ↔ entry ∈ everything oneSkill := by
  intro entry
  simp [everything, sumsFirst, two, oneSkill, alone, addition, steps]

theorem same_rules_last : ∀ entry, entry ∈ everything sumsFirst ↔ entry ∈ everything sumsLast := by
  intro entry
  show entry ∈ steps digitSums ++ (steps columns ++ []) ↔ entry ∈ steps columns ++ (steps digitSums ++ [])
  rw [List.append_nil, List.append_nil, List.mem_append, List.mem_append]
  exact Or.comm

theorem known_two {first last : Skill} (different : first ≠ last) :
    known (two first last different) first = [] ∧ ∀ entry, entry ∈ known (two first last different) last ↔ entry ∈ (two first last different).part first := by
  constructor
  · exact known_first fun other before => different before.2
  · intro entry
    simp only [known, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨_, before⟩, there⟩ => before.1 ▸ there, fun there => ⟨first, ⟨List.mem_cons_self, rfl, rfl⟩, there⟩⟩

theorem no_limits {all : List (Step Mark)} {stop : Limit Mark} : .limit stop ∉ steps all := by simp [steps]

/-- What holds for both together holds for the sums and for the columns after them. -/
theorem both_split {limit : Entry Mark → Nat} (within : Within [] (steps addition) limit) :
    Within [] (steps digitSums) limit ∧ Within (steps digitSums) (steps columns) limit :=
  Within.split (known := []) (first := steps digitSums) (second := steps columns) (fun _ there => absurd there no_limits) (by simpa [steps, addition] using within)

/-- The rule for a column with the sum 12 and a carry of 1. -/
def twelve : Entry Mark := .step (writeDigit 12 1)

/-- 57 + 78, as the question is asked. -/
def asked : Work Mark := subject.start (.add (ordinary (57, 78)))

/-- Make the move that writes on this square, one after the other. -/
def writing (all : List (Entry Mark)) : List Site → Work Mark → List (Move Mark)
  | [], _ => []
  | site :: rest, work => match (choices all work).find? (·.act.done.spot = .square site) with
    | none => []
    | some move => move :: writing all rest (work.after move.act)

/-- The learner works out the first column, and then the sum in the second. -/
def way : List (Move Mark) := writing (steps addition) [(-1, -1), (-1, 2), (-2, -1), (-2, 2)] asked

/-- In the second column of 57 + 78, whoever learns both at once has only just worked out both the sum and the carry. -/
theorem twelve_together : twelve.Takes (steps addition) (fresh [] (steps addition)) 14 := by
  refine ⟨asked, way, [.square (-2, 2), .square (-2, -1)], by decide +kernel, ?_, by decide +kernel⟩
  exact uses_move (move := ⟨writeDigit 12 1, (-2, 2), ⟨[], .written (-2, 3) (digit 3)⟩⟩) (by decide +kernel) rfl

/-- With the sums mastered, the carry is all that the learner can have worked out with a new rule. -/
theorem twelve_apart {cost : Nat} (takes : twelve.Takes (steps digitSums ++ steps columns) (fresh (steps digitSums) (steps columns)) cost) : cost ≤ 11 :=
  Nat.le_trans (takes_most takes) (by decide +kernel)

/-! From the skills to the DAGs. -/

theorem sums_apart : ∀ entry ∈ steps digitSums, entry ∉ steps columns := by decide +kernel

theorem columns_apart : ∀ entry ∈ steps columns, entry ∉ steps digitSums := fun entry there here => sums_apart entry here there

theorem least_two {first last : Skill} (different : first ≠ last) {one other : List (Entry Mark)} (first_ : (two first last different).part first = one)
    (last_ : (two first last different).part last = other) : leastEffort (two first last different) = least [] one + least one other := by
  show ([first, last].map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, (known_two different).1, ← first_, ← last_]
  exact congrArg _ ((fresh_perm (known_two different).2 fun _ => Iff.rfl).map _).sum_nat

theorem least_first : leastEffort sumsFirst = least [] (steps digitSums) + least (steps digitSums) (steps columns) := least_two (by decide) rfl rfl

theorem known_one : known oneSkill () = [] := known_first fun _ => id

theorem effort_one {limit : Nat} (within : EffortWithin oneSkill limit) : ∃ each, Within [] (steps addition) each ∧ ((fresh [] (steps addition)).map each).sum ≤ limit := by
  obtain ⟨each, within, total⟩ := within
  exact ⟨each (), known_one ▸ within () (List.mem_singleton.mpr rfl), by
    have total : ([()].map fun skill => ((fresh (known oneSkill skill) (oneSkill.part skill)).map (each skill)).sum).sum ≤ limit := total
    rw [List.map_singleton, List.sum_singleton, known_one] at total
    exact total⟩

section Two

variable {first last : Skill} (different : first ≠ last)

theorem within_two {each : Skill → Entry Mark → Nat} (one : Within [] ((two first last different).part first) (each first))
    (other : Within ((two first last different).part first) ((two first last different).part last) (each last)) :
    ∀ skill ∈ (two first last different).dag.vertices, Within (known (two first last different) skill) ((two first last different).part skill) (each skill) := by
  intro skill member
  rcases List.mem_cons.mp member with rfl | member
  · rw [(known_two different).1]; exact one
  · cases List.mem_singleton.mp member
    exact other.same (known_two different).2 fun _ => Iff.rfl

theorem effort_two {limit : Nat} {each : Skill → Entry Mark → Nat} (one : Within [] ((two first last different).part first) (each first))
    (other : Within ((two first last different).part first) ((two first last different).part last) (each last))
    (total : ((fresh [] ((two first last different).part first)).map (each first)).sum +
      ((fresh ((two first last different).part first) ((two first last different).part last)).map (each last)).sum ≤ limit) : EffortWithin (two first last different) limit := by
  refine ⟨each, within_two different one other, ?_⟩
  show ([first, last].map _).sum ≤ limit
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, (known_two different).1]
  rw [((fresh_perm (known_two different).2 fun _ => Iff.rfl).map _).sum_nat]
  exact total

end Two

theorem addition_parts : steps addition = steps digitSums ++ steps columns := List.map_append ..

theorem least_both : leastEffort sumsFirst = leastEffort oneSkill := by
  have one : leastEffort oneSkill = least (known oneSkill ()) (steps addition) := Nat.add_zero _
  rw [one, known_one, addition_parts, least_split, least_first, List.nil_append]

/-- Mastering the digit sums first and then column addition is better than mastering both as one skill, with nothing assumed about how long the numbers are. -/
theorem sumsFirst_better : Better sumsFirstPlan bothPlan := by
  have lower : ∀ limit, EffortWithin oneSkill limit → ∃ less < limit, EffortWithin sumsFirst less := fun limit within => by
    obtain ⟨each, within, total⟩ := effort_one within
    obtain ⟨each', one, other, less⟩ := Within.builds (known := []) (first := steps digitSums) (second := steps columns) (entry := twelve) (less := 11) (more := 14)
      (fun _ there => absurd there no_limits) (by simpa [steps, addition] using within) (mem_fresh.mpr ⟨by decide +kernel, by decide +kernel⟩) (by decide)
      (by simpa [steps, addition] using twelve_together) (by decide +kernel) (fun _ => twelve_apart)
    refine ⟨_, Nat.lt_of_lt_of_le less (Nat.le_trans (Nat.le_of_eq ?_) total), effort_two (by decide) (each := fun _ => each') one other (Nat.le_refl _)⟩
    simp [steps, addition]
  have some_ : ∃ limit, EffortWithin oneSkill limit :=
    ⟨_, fun _ => Entry.most (fresh [] (steps addition)), fun _ _ => known_one ▸ within_most _ _, Nat.le_refl _⟩
  refine ⟨⟨Nat.le_of_eq least_both, ?_, fun limit within => ?_, fun tag input limit => (doing_alike same_rules (bothPlan.question tag input) limit).1,
    fun tag input limit => (doing_alike same_rules (bothPlan.question tag input) limit).2⟩, fun back => ?_⟩
  · intro limit within
    obtain ⟨less, lower, each, fine, total⟩ := lower limit within
    exact ⟨each, fine, Nat.le_trans total (Nat.le_of_lt lower)⟩
  · have both := both_split (known_one ▸ within () (List.mem_singleton.mpr rfl))
    exact within_two (by decide) (each := fun _ _ => limit) both.1 both.2
  · obtain ⟨limit, within⟩ := some_
    obtain ⟨limit, within, none_⟩ := smallest (does := EffortWithin oneSkill) within
    obtain ⟨less, less_, within⟩ := lower limit within
    exact none_ less less_ (back.effort less within)

/-! The other order. -/

theorem least_last : leastEffort sumsLast = leastEffort sumsFirst := by
  have last : leastEffort sumsLast = least [] (steps columns) + least (steps columns) (steps digitSums) := least_two (by decide) rfl rfl
  rw [last, least_first]
  unfold least
  rw [fresh_apart sums_apart, fresh_apart columns_apart, Nat.add_comm]

/-- No digit sum goes by what another digit sum writes. So they never take more than the least, whatever else is known. -/
theorem sums_least : ∀ entry ∈ steps digitSums, entry.most (fresh (steps columns) (steps digitSums)) = entry.least := by
  rw [fresh_apart sums_apart]; decide +kernel

/-- With the columns first, nothing gets worse. So the definitions don't say that the sums should come first. -/
theorem order_ties : NoWorse sumsLastPlan sumsFirstPlan := by
  have swap : ∀ each : Skill → Entry Mark → Nat, (∀ skill ∈ sumsFirst.dag.vertices, Within (known sumsFirst skill) (sumsFirst.part skill) (each skill)) →
      Within [] (steps columns) (each .columns) ∧ Within (steps columns) (steps digitSums) (each .digitSums) := fun each within => by
    have one : Within [] (steps digitSums) (each .digitSums) := (known_two (first := .digitSums) (last := .columns) Skill.noConfusion).1 ▸ within .digitSums (by decide)
    have other : Within (steps digitSums) (steps columns) (each .columns) :=
      (within .columns (by decide)).same (fun entry => ((known_two (first := .digitSums) (last := .columns) Skill.noConfusion).2 entry).symm) fun _ => Iff.rfl
    refine ⟨other.grow (fun _ there => List.mem_append.mpr (.inr there)) (fun _ there => absurd there (by simp [steps])) (fun _ there => fresh_apart columns_apart ▸ there), fun entry there => ?_⟩
    have member := (mem_fresh.mp there).1
    have fine := (one entry (mem_fresh.mpr ⟨member, List.not_mem_nil⟩)).1
    exact ⟨fine, fun cost takes => Nat.le_trans (sums_least entry member ▸ takes_most takes) fine⟩
  have alike := fun entry => (same_rules_last entry).symm
  refine ⟨Nat.le_of_eq least_last, fun limit within => ?_, fun limit within => ?_, fun tag input limit => (doing_alike alike (sumsFirstPlan.question tag input) limit).1,
    fun tag input limit => (doing_alike alike (sumsFirstPlan.question tag input) limit).2⟩
  · obtain ⟨each, within, total⟩ := within
    have both := swap each within
    have total : ([Skill.digitSums, .columns].map fun skill => ((fresh (known sumsFirst skill) (sumsFirst.part skill)).map (each skill)).sum).sum ≤ limit := total
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at total
    have one : fresh (known sumsFirst .digitSums) (sumsFirst.part .digitSums) = fresh (steps columns) (steps digitSums) := by
      rw [fresh_apart sums_apart]; exact congrArg (fresh · _) (known_two (first := .digitSums) (last := .columns) Skill.noConfusion).1
    have other : fresh (known sumsFirst .columns) (sumsFirst.part .columns) = fresh [] (steps columns) :=
      fresh_apart fun entry there here => columns_apart entry there (((known_two (first := .digitSums) (last := .columns) Skill.noConfusion).2 entry).mp here)
    rw [one, other, Nat.add_comm] at total
    exact effort_two (by decide) both.1 both.2 total
  · have both := swap (fun _ _ => limit) within
    exact within_two (by decide) (each := fun _ _ => limit) both.1 both.2

end Ink.ColumnAddition
