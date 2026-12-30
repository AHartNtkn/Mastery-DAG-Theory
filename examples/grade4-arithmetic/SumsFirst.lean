import ColumnAddition
import Better

/-! Digit sums before column addition is better than learning both at once.

Both DAGs teach the same rules, for numbers of any length. So the least effort and the work are the same. The most effort and the highest load are lower when
the sums come first, because the learner then doesn't have to think about two new things at once: the sum of two digits, and what to do with it in a column. The wrong way
round isn't a DAG that can be compared, because nobody can learn what to do with a total before they can get one. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.ColumnAddition

open Mastery Decimal Mark

instance : ∀ one other, Decidable (oneSkill.dag.before one other) := fun _ _ => inferInstanceAs (Decidable False)
instance : ∀ one other, Decidable (sumsFirst.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))
instance : ∀ one other, Decidable (sumsLast.dag.before one other) := fun one other => inferInstanceAs (Decidable (one = _ ∧ other = _))

/-! Everything can come up when its turn comes. -/

theorem shown_plus : Shown subject tasks plus := by
  have fits : width 0 ≤ 1 ∧ width 0 ≤ 1 := ⟨width_le (by decide) (by decide), width_le (by decide) (by decide)⟩
  exact ⟨(), .add ⟨0, 0, 1, fits⟩, (0, 0), ⟨_, rfl⟩, by simp [subject, page, Page.at, givenSites, finished]⟩

theorem shown_digit {value : Nat} (small : value < 10) : Shown subject tasks (digit value) := by
  have fits : width value ≤ 1 ∧ width 0 ≤ 1 := ⟨width_le (by decide) (by omega), width_le (by decide) (by decide)⟩
  refine ⟨(), .add ⟨value, 0, 1, fits⟩, (-1, 0), ⟨_, rfl⟩, ?_⟩
  show (page _).at (-1, 0) = _
  rw [given_at, ite_eq_left (.inr ⟨by decide, by simp [size], .inl rfl⟩), at_first (by decide) (by simp [size])]
  simp [digitOf, Nat.mod_eq_of_lt small]

/-- The marks that column addition goes by. -/
def Used : Mark → Prop
  | plus => True
  | digit value => value < 10
  | sum value => value < 19
  | carry value => value < 2

instance : DecidablePred Used := fun mark => by cases mark <;> simp only [Used] <;> infer_instance

/-- Every mark that a rule goes by is one of these. -/
theorem goes_by {all : List (Entry Mark)} {used : Mark → Prop} [DecidablePred used]
    (checked : (all.all fun entry => entry.items.all fun item => match item.sign with | .mark mark => decide (used mark) | .name _ => true) = true)
    {entry : Entry Mark} (member : entry ∈ all) : ∀ item ∈ entry.items, ∀ mark, item.sign = .mark mark → used mark := by
  intro item there mark is
  have := List.all_eq_true.mp (List.all_eq_true.mp checked entry member) item there
  rw [is] at this; exact of_decide_eq_true this

theorem addition_goes : ∀ entry ∈ steps addition, ∀ item ∈ entry.items, ∀ mark, item.sign = .mark mark → Used mark := fun _ => goes_by (by decide +kernel)

theorem sums_go : ∀ entry ∈ steps digitSums, ∀ item ∈ entry.items, ∀ mark, item.sign = .mark mark → Used mark ∧ mark ≠ carry 0 ∧ mark ≠ carry 1 ∧ ∀ value < 19, mark ≠ sum value :=
  fun _ => goes_by (by decide +kernel)

/-- A learner who has the digit sums can get every total. -/
theorem sum_comes {all : List (Entry Mark)} (has : ∀ entry ∈ steps digitSums, entry ∈ all) {value : Nat} (small : value < 19) : ComesUp (Shown subject tasks) all (sum value) := by
  have some_ : ∀ value < 19, ∃ entry ∈ steps digitSums, ∃ rule, entry = .step rule ∧ rule.does.leaves.sign = .mark (sum value) := by
    intro value small
    refine ⟨_, List.mem_map.mpr ⟨see [((0, 0), digit (min value 9)), ((0, 1), digit (value - 9))] (0, 2) (sum (min value 9 + (value - 9))), ?_, rfl⟩, _, rfl, ?_⟩
    · simp only [digitSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨min value 9, by omega, value - 9, by omega, rfl⟩
    · show Sign.mark (sum _) = _; congr 2; omega
  obtain ⟨_, member, rule, rfl, leaves⟩ := some_ value small
  refine .written (has _ member) (fun item there mark is => ?_) leaves
  obtain ⟨used, one, two, three⟩ := sums_go _ member item there mark is
  cases mark with
  | plus => exact .shown shown_plus
  | digit value => exact .shown (shown_digit used)
  | sum value => exact absurd rfl (three value used)
  | carry value => match value, used with
    | 0, _ => exact absurd rfl one
    | 1, _ => exact absurd rfl two

theorem used_comes {all : List (Entry Mark)} (has : ∀ entry ∈ steps addition, entry ∈ all) {mark : Mark} (used : Used mark) : ComesUp (Shown subject tasks) all mark := by
  have sums : ∀ entry ∈ steps digitSums, entry ∈ all := fun entry member => has entry (by rw [addition, steps, List.map_append]; exact List.mem_append.mpr (.inl member))
  have only : ∀ rule ∈ addition, (∀ item ∈ (Entry.step rule).items, ∀ other, item.sign = .mark other → ComesUp (Shown subject tasks) all other) →
      ∀ {mark}, rule.does.leaves.sign = .mark mark → ComesUp (Shown subject tasks) all mark := fun rule member goes _ leaves => .written (has _ (List.mem_map.mpr ⟨rule, member, rfl⟩)) goes leaves
  have none_ : ComesUp (Shown subject tasks) all (carry 0) := only firstCarry (mem_addition.mpr (.inr (.inl rfl))) (by
    have : ∀ item ∈ (Entry.step firstCarry).items, item.sign = .mark plus := by decide +kernel
    intro item there other is; rw [this item there] at is; cases is; exact .shown shown_plus) rfl
  cases mark with
  | plus => exact .shown shown_plus
  | digit value => exact .shown (shown_digit used)
  | sum value => exact sum_comes sums used
  | carry value => match value, used with
    | 0, _ => exact none_
    | 1, _ =>
      refine only (writeCarry 10 0) (mem_addition.mpr (.inr (.inr (.inr ⟨10, by decide, 0, by decide, .inr rfl⟩)))) ?_ rfl
      have : ∀ item ∈ (Entry.step (writeCarry 10 0)).items, item.sign = .mark (sum 10) ∨ item.sign = .mark (carry 0) := by decide +kernel
      intro item there other is
      rcases this item there with same | same <;> rw [same] at is <;> cases is
      · exact sum_comes sums (by decide)
      · exact none_

theorem ready {all : List (Entry Mark)} (has : ∀ entry ∈ steps addition, entry ∈ all) {entry : Entry Mark} (member : entry ∈ steps addition) : entry.Ready (Shown subject tasks) all :=
  ⟨fun item there mark is => used_comes has (addition_goes entry member item there mark is), fun this is => by
    obtain ⟨_, _, same⟩ := List.mem_map.mp member; rw [is] at same; cases same⟩

theorem oneSkill_learnable : Learnable oneSkill := fun _ _ _ member => ready (fun _ there => List.mem_append.mpr (.inr there)) member

theorem sumsFirst_learnable : Learnable sumsFirst := by
  intro skill _ entry member
  cases skill with
  | digitSums =>
    have member : entry ∈ steps digitSums := member
    refine ⟨fun item there mark is => ?_, fun this is => by obtain ⟨_, _, same⟩ := List.mem_map.mp member; rw [is] at same; cases same⟩
    obtain ⟨used, one, two, three⟩ := sums_go _ member item there mark is
    cases mark with
    | plus => exact .shown shown_plus
    | digit value => exact .shown (shown_digit used)
    | sum value => exact absurd rfl (three value used)
    | carry value => match value, used with
      | 0, _ => exact absurd rfl one
      | 1, _ => exact absurd rfl two
  | columns =>
    have all : known sumsFirst .columns = steps digitSums := by decide +kernel
    rw [all]
    refine ready (fun entry there => ?_) ?_ <;> simp only [addition, steps, List.map_append] at *
    · exact there
    · exact List.mem_append.mpr (.inr member)

/-- The other way round, the learner would have to learn what to do with a total when no total can come up. -/
theorem sumsLast_not_learnable : ¬ Learnable sumsLast := by
  intro can
  have first : known sumsLast .columns = [] := by decide +kernel
  have ready := (can .columns (by simp [sumsLast, two]) (.step (writeDigit 0 0)) (List.mem_map.mpr ⟨_, by simp only [columns, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨0, by decide, 0, by decide, .head _⟩, rfl⟩)).1
  rw [first] at ready
  have comes := ready ⟨false, .mark (sum 0)⟩ (.head _) _ rfl
  suffices ∀ mark, ComesUp (Shown subject tasks) ([] ++ steps columns) mark → ∀ value, mark ≠ sum value from this _ comes 0 rfl
  intro mark comes
  cases comes with
  | shown there =>
    obtain ⟨_, _, ⟨x, y⟩, ⟨problem, rfl⟩, here⟩ := there
    rintro value rfl
    have here : (page problem).at (x, y) = _ := here
    rw [given_at] at here
    split at here
    · rename_i given
      have row := (of_sum here).2.1
      rcases given with ⟨_, zero⟩ | ⟨_, _, zero | one⟩ <;> omega
    · cases here
  | written member _ leaves =>
    have none_ : ((steps columns).all fun entry => match entry with | .step rule => (match rule.does.leaves.sign with | .mark (sum _) => false | _ => true) | .limit _ => true) = true := by decide +kernel
    rintro value rfl
    have := List.all_eq_true.mp none_ _ member
    simp [leaves] at this

/-! The comparison. -/

def sumsFirstPlan : Plan adding content := ⟨sumsFirst, ⟨asks, sumsFirst_valid⟩, sumsFirst_learnable⟩

def bothPlan : Plan adding content := ⟨oneSkill, ⟨asks, oneSkill_valid⟩, oneSkill_learnable⟩

theorem same_rules : ∀ entry, entry ∈ everything sumsFirst ↔ entry ∈ everything oneSkill := by
  intro entry
  simp [everything, sumsFirst, two, oneSkill, alone, addition, steps]

/-- Mastering the digit sums first and then column addition is better than mastering both as one skill, with nothing assumed about how long the numbers are. -/
theorem sumsFirst_better : Better sumsFirstPlan bothPlan := by
  have less : mostEffort sumsFirst < mostEffort oneSkill := by decide +kernel
  refine ⟨⟨?_, Nat.le_of_lt less, ?_, fun _ _ _ => doing_same same_rules, fun _ _ _ => work_same same_rules⟩, fun back => Nat.not_le_of_lt less back.most⟩
  · show leastEffort sumsFirst ≤ leastEffort oneSkill; decide +kernel
  · show highestLoad sumsFirst ≤ highestLoad oneSkill; decide +kernel

end Ink.ColumnAddition
