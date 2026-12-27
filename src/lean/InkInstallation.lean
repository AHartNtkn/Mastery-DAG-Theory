import InkControl

/-! Installation counts each distinct decision in acquired procedures once. -/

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

open Classical in
private noncomputable def distinct {α : Type} : List α → List α
  | [] => []
  | key :: rest =>
    if key ∈ rest then distinct rest else key :: distinct rest

@[simp] private theorem mem_distinct {α : Type} {key : α} {items : List α} :
    key ∈ distinct items ↔ key ∈ items := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    classical
    by_cases present : head ∈ tail
    · simp only [distinct, present, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun same => same ▸ present) id⟩
    · simp [distinct, present, ih]

private theorem nodup_distinct {α : Type} (items : List α) : (distinct items).Nodup := by
  induction items with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    classical
    by_cases present : head ∈ tail <;> simp [distinct, present, ih, List.nodup_cons]

/-- A duplicate-free list of the decision keys installed across the procedures. -/
noncomputable def installed (terms : List (Term limits)) : List (Key limits) :=
  distinct (terms.flatMap keys)

@[simp] theorem mem_installed {terms : List (Term limits)} {key : Key limits} :
    key ∈ installed terms ↔ key ∈ terms.flatMap keys := mem_distinct

theorem installed_nodup (terms : List (Term limits)) : (installed terms).Nodup :=
  nodup_distinct _

/-- A repertoire's installation weight is the sum over its set of decision keys. -/
noncomputable def weight (terms : List (Term limits)) : Nat :=
  ((installed terms).map Key.weight).sum

@[simp] theorem weight_nil : weight ([] : List (Term limits)) = 0 := rfl

/-- Any duplicate-free enumeration of the installed set computes the same weight. -/
theorem weight_eq_sum {terms : List (Term limits)} {enumeration : List (Key limits)}
    (distinctKeys : enumeration.Nodup)
    (covers : ∀ key, key ∈ terms.flatMap keys ↔ key ∈ enumeration) :
    weight terms = (enumeration.map Key.weight).sum := by
  have perm := (List.perm_ext_iff_of_nodup (installed_nodup terms) distinctKeys).mpr
    (fun key => mem_installed.trans (covers key))
  exact (perm.map Key.weight).sum_nat

theorem weight_of_nodup_keys {terms : List (Term limits)}
    (distinctKeys : (terms.flatMap keys).Nodup) :
    weight terms = ((terms.flatMap keys).map Key.weight).sum :=
  weight_eq_sum distinctKeys (fun _ => Iff.rfl)

theorem weight_eq_of_same_keys {first second : List (Term limits)}
    (same : ∀ key, key ∈ first.flatMap keys ↔ key ∈ second.flatMap keys) :
    weight first = weight second := by
  have perm := (List.perm_ext_iff_of_nodup (installed_nodup first) (installed_nodup second)).mpr
    (fun key => by simpa only [mem_installed] using same key)
  exact (perm.map Key.weight).sum_nat

theorem weight_perm {first second : List (Term limits)} (perm : first.Perm second) :
    weight first = weight second :=
  weight_eq_of_same_keys (fun _ => (perm.flatMap_right keys).mem_iff)

private theorem sum_le_of_sublist {first second : List Nat} (sublist : first.Sublist second) :
    first.sum ≤ second.sum := by
  induction sublist with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem weight_mono {first second : List (Term limits)} (included : first ⊆ second) :
    weight first ≤ weight second := by
  classical
  let select : Key limits → Bool := fun key => decide (key ∈ installed first)
  have perm : (installed first).Perm ((installed second).filter select) := by
    apply (List.perm_ext_iff_of_nodup (installed_nodup first) ((installed_nodup second).filter _)).mpr
    intro key
    simp only [List.mem_filter, select, decide_eq_true_eq, iff_and_self]
    intro present
    obtain ⟨term, member, keyed⟩ := List.mem_flatMap.mp (mem_installed.mp present)
    exact mem_installed.mpr (List.mem_flatMap.mpr ⟨term, included member, keyed⟩)
  unfold weight
  rw [(perm.map Key.weight).sum_nat]
  have sublist := (List.filter_sublist (p := select) (l := installed second)).map Key.weight
  exact sum_le_of_sublist sublist

/-- Installation contributes investment and no concurrent study load. -/
noncomputable def charge (prices : Weights) (terms : List (Term limits)) : SkillCost :=
  ⟨prices.bind * weight terms, 0, 0, 0, 0⟩

end Ink.Control.Installation
