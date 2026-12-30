import ColumnAddition
import Better

/-! Digit sums before column addition is better than learning both at once.

Both DAGs teach the same rules, for numbers of any length. So the least effort and the work are the same. The most effort and the highest load are lower when
the sums come first, because the learner then doesn't have to think about two new things at once: the sum of two digits, and what to do with it in a column.

The definitions don't say which of the two should come first. Learning columns before sums ties with learning sums before columns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.ColumnAddition

open Mastery Decimal Mark

instance : ∀ one other, Decidable (oneSkill.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)
instance : ∀ one other, Decidable (sumsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))
instance : ∀ one other, Decidable (sumsLast.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))

/-- The work only depends on what is taught in the end. -/
theorem doing_alike {Skill Skill' : Type} {one : Course (learner subject tasks) Skill} {other : Course (learner subject tasks) Skill'}
    (same : ∀ entry, entry ∈ everything one ↔ entry ∈ everything other) (question : Question) (limit : Nat) :
    (LoadWithin other question limit → LoadWithin one question limit) ∧ (WorkWithin other question limit → WorkWithin one question limit) := ⟨doing_same same, work_same same⟩

def sumsFirstPlan : Plan adding content := ⟨sumsFirst, ⟨asks, sumsFirst_valid⟩⟩

def bothPlan : Plan adding content := ⟨oneSkill, ⟨asks, oneSkill_valid⟩⟩

def sumsLastPlan : Plan adding content := ⟨sumsLast, ⟨asks, sumsLast_valid⟩⟩

theorem same_rules : ∀ entry, entry ∈ everything sumsFirst ↔ entry ∈ everything oneSkill := by
  intro entry
  simp [everything, sumsFirst, two, oneSkill, alone, addition, steps]

theorem same_rules_last : ∀ entry, entry ∈ everything sumsFirst ↔ entry ∈ everything sumsLast := by
  intro entry
  show entry ∈ steps digitSums ++ (steps columns ++ []) ↔ entry ∈ steps columns ++ (steps digitSums ++ [])
  rw [List.append_nil, List.append_nil, List.mem_append, List.mem_append]
  exact Or.comm

/-- Mastering the digit sums first and then column addition is better than mastering both as one skill, with nothing assumed about how long the numbers are. -/
theorem sumsFirst_better : Better sumsFirstPlan bothPlan := by
  have less : mostEffort sumsFirst < mostEffort oneSkill := by decide +kernel
  refine ⟨⟨?_, Nat.le_of_lt less, ?_, fun tag input limit => (doing_alike same_rules (bothPlan.question tag input) limit).1, fun tag input limit => (doing_alike same_rules (bothPlan.question tag input) limit).2⟩, fun back => Nat.not_le_of_lt less back.most⟩
  · show leastEffort sumsFirst ≤ leastEffort oneSkill; decide +kernel
  · show highestLoad sumsFirst ≤ highestLoad oneSkill; decide +kernel

theorem least_ties : leastEffort sumsFirst = leastEffort sumsLast := by decide +kernel
theorem most_ties : mostEffort sumsFirst = mostEffort sumsLast := by decide +kernel
theorem load_ties : highestLoad sumsFirst = highestLoad sumsLast := by decide +kernel

/-- With the sums last, nothing gets better or worse. -/
theorem order_ties : NoWorse sumsFirstPlan sumsLastPlan ∧ NoWorse sumsLastPlan sumsFirstPlan :=
  ⟨{  least := Nat.le_of_eq least_ties, most := Nat.le_of_eq most_ties, load := Nat.le_of_eq load_ties
      doing := fun tag input limit => (doing_alike same_rules_last (sumsLastPlan.question tag input) limit).1
      work := fun tag input limit => (doing_alike same_rules_last (sumsLastPlan.question tag input) limit).2 },
    { least := Nat.le_of_eq least_ties.symm, most := Nat.le_of_eq most_ties.symm, load := Nat.le_of_eq load_ties.symm
      doing := fun tag input limit => (doing_alike (fun entry => (same_rules_last entry).symm) (sumsFirstPlan.question tag input) limit).1
      work := fun tag input limit => (doing_alike (fun entry => (same_rules_last entry).symm) (sumsFirstPlan.question tag input) limit).2 }⟩

end Ink.ColumnAddition
