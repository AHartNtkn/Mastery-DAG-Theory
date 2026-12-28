import InkControl

/-! The decisions written in a procedure, and the weight of learning a set of them. -/

set_option autoImplicit false

namespace Ink.Control.Installation

open SkillModel

variable {limits : Limits}

/-- A decision key records a read or control instruction and its routing.
A lookup uses the same continuation for every row, so its key records the
ports and table of possible writes. Conditional controls retain their actual
destinations. A call also identifies the acquired procedure it invokes. -/
inductive Key (limits : Limits) where
  | lookup (table : Table limits)
  | occupied (offset : Offset limits) (rest : Term limits)
  | branch (field : Field limits) (cases : Cases field)
      (arms : {sample // sample ∈ cases.samples} → Term limits)
  | sweep (sensor : Sensor limits) (body rest : Term limits)
  | call (target onSuccess onDecline : Term limits)
  | recall (field : Field limits)

def Key.ofInstruction : Term limits → Option (Key limits)
  | .inferAt table _ => some (.lookup table)
  | .occupied offset rest => some (.occupied offset rest)
  | .branch field cases arms => some (.branch field cases arms)
  | .sweep sensor body rest => some (.sweep sensor body rest)
  | .call target onSuccess onDecline => some (.call target onSuccess onDecline)
  | .recall field => some (.recall field)
  | _ => none

/-- The decision keys of every local instruction in a procedure. -/
def keys (term : Term limits) : List (Key limits) :=
  (instructions term).filterMap Key.ofInstruction

/-- A lookup or branch costs one unit per row or case, with a minimum of one.
Each other decision costs one unit. -/
def Key.weight : Key limits → Nat
  | .lookup table => max 1 table.rows.length
  | .branch _ cases _ => max 1 cases.samples.length
  | _ => 1

/-- A decision without the destinations it leads to, which stand at `stop`. Splicing a
procedure before a new tail changes destinations only. -/
def Key.withoutDestinations : Key limits → Key limits
  | .lookup table => .lookup table
  | .occupied offset _ => .occupied offset .stop
  | .branch field cases _ => .branch field cases fun _ => .stop
  | .sweep sensor _ _ => .sweep sensor .stop .stop
  | .call target _ _ => .call target .stop .stop
  | .recall field => .recall field

@[simp] theorem Key.weight_withoutDestinations (key : Key limits) :
    key.withoutDestinations.weight = key.weight := by
  cases key <;> rfl

open Classical in
/-- A duplicate-free list of the same members. -/
noncomputable def distinct {α : Type} : List α → List α
  | [] => []
  | key :: rest =>
    if key ∈ rest then distinct rest else key :: distinct rest

@[simp] theorem mem_distinct {α : Type} {key : α} {items : List α} :
    key ∈ distinct items ↔ key ∈ items := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    classical
    by_cases present : head ∈ tail
    · simp only [distinct, present, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun same => same ▸ present) id⟩
    · simp [distinct, present, ih]

theorem nodup_distinct {α : Type} (items : List α) : (distinct items).Nodup := by
  induction items with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    classical
    by_cases present : head ∈ tail <;> simp [distinct, present, ih, List.nodup_cons]

/-- The weight of learning a list of decisions. A repeated decision is learned once. -/
noncomputable def weight (decisions : List (Key limits)) : Nat :=
  ((distinct decisions).map Key.weight).sum

@[simp] theorem weight_nil : weight ([] : List (Key limits)) = 0 := rfl

/-- Any duplicate-free enumeration of the same decisions has the same weight. -/
theorem weight_eq_sum {decisions enumeration : List (Key limits)} (distinctKeys : enumeration.Nodup)
    (covers : ∀ key, key ∈ decisions ↔ key ∈ enumeration) :
    weight decisions = (enumeration.map Key.weight).sum := by
  have perm := (List.perm_ext_iff_of_nodup (nodup_distinct decisions) distinctKeys).mpr
    (fun key => mem_distinct.trans (covers key))
  exact (perm.map Key.weight).sum_nat

theorem weight_of_nodup {decisions : List (Key limits)} (distinctKeys : decisions.Nodup) :
    weight decisions = (decisions.map Key.weight).sum :=
  weight_eq_sum distinctKeys (fun _ => Iff.rfl)

private theorem sum_le_of_sublist {first second : List Nat} (sublist : first.Sublist second) :
    first.sum ≤ second.sum := by
  induction sublist with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem weight_mono {first second : List (Key limits)} (included : first ⊆ second) :
    weight first ≤ weight second := by
  classical
  let select : Key limits → Bool := fun key => decide (key ∈ first)
  have same := weight_eq_sum (decisions := first) ((nodup_distinct second).filter select) (by
    intro key
    simp only [List.mem_filter, select, decide_eq_true_eq, mem_distinct]
    exact ⟨fun member => ⟨included member, member⟩, And.right⟩)
  rw [same]
  exact sum_le_of_sublist ((List.filter_sublist (p := select) (l := distinct second)).map Key.weight)

/-- Distinct members weigh no more than the whole list. -/
theorem sum_le_weight {decisions enumeration : List (Key limits)} (distinctKeys : enumeration.Nodup)
    (included : enumeration ⊆ decisions) : (enumeration.map Key.weight).sum ≤ weight decisions := by
  rw [← weight_of_nodup distinctKeys]
  exact weight_mono included

/-- Repetitions can only add to the sum. -/
theorem weight_le_sum (decisions : List (Key limits)) :
    weight decisions ≤ (decisions.map Key.weight).sum := by
  classical
  unfold weight
  induction decisions with
  | nil => exact Nat.le_refl _
  | cons key rest ih =>
    by_cases repeated : key ∈ rest <;> simp [distinct, repeated] <;> omega

theorem weight_append_le (first second : List (Key limits)) :
    weight (first ++ second) ≤ weight first + weight second := by
  classical
  unfold weight
  induction first with
  | nil => simp [distinct]
  | cons key rest ih =>
    by_cases repeated : key ∈ rest
    · simpa [distinct, repeated] using ih
    · by_cases later : key ∈ second <;> simp [distinct, repeated, later] <;> omega

open Classical in
/-- The decisions of a list that occur in no acquired procedure. -/
noncomputable def unmastered (acquired : List (Term limits)) (decisions : List (Key limits)) :
    List (Key limits) :=
  decisions.filter fun key => decide (key ∉ acquired.flatMap keys)

@[simp] theorem mem_unmastered {acquired : List (Term limits)} {decisions : List (Key limits)}
    {key : Key limits} :
    key ∈ unmastered acquired decisions ↔ key ∈ decisions ∧ key ∉ acquired.flatMap keys := by
  classical
  simp only [unmastered, List.mem_filter, decide_eq_true_eq]

/-- Acquiring more procedures cannot leave more decisions to learn. -/
theorem unmastered_subset {fewer more : List (Term limits)} (included : fewer ⊆ more)
    (decisions : List (Key limits)) : unmastered more decisions ⊆ unmastered fewer decisions := by
  intro key member
  obtain ⟨listed, absent⟩ := mem_unmastered.mp member
  refine mem_unmastered.mpr ⟨listed, fun present => absent ?_⟩
  obtain ⟨term, known, keyed⟩ := List.mem_flatMap.mp present
  exact List.mem_flatMap.mpr ⟨term, included known, keyed⟩

end Ink.Control.Installation
