import InkDAGOrder

/-! Preparation-preserving rearrangements of Ink prerequisite orders. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits} {candidate middle baseline : Organization limits}

/-- Every old preparation has a replacement within the same study budget. -/
def PreservesPreparation (candidate baseline : Organization limits) : Prop :=
  ∀ prices capacity preparation, Prepares prices capacity baseline preparation →
    ∃ replacement, Prepares prices capacity candidate replacement ∧ SkillCost.le replacement preparation

theorem PreservesPreparation.refl (organization : Organization limits) :
    PreservesPreparation organization organization :=
  fun _ _ preparation prepared => ⟨preparation, prepared, SkillCost.orderedCost.le_refl preparation⟩

theorem PreservesPreparation.trans (first : PreservesPreparation candidate middle)
    (second : PreservesPreparation middle baseline) : PreservesPreparation candidate baseline := by
  intro prices capacity preparation prepared
  obtain ⟨interim, interimPrepared, interimLe⟩ := second prices capacity preparation prepared
  obtain ⟨replacement, replacementPrepared, replacementLe⟩ := first prices capacity interim interimPrepared
  exact ⟨replacement, replacementPrepared, SkillCost.orderedCost.le_trans replacementLe interimLe⟩

/-- Preparation equivalence fixes the skills and preserves all
preparation budgets in both directions. It allows arbitrary changes to the
prerequisite order. -/
structure PreparationEquivalent (candidate baseline : Organization limits) : Prop where
  sameVertices : candidate.vertices = baseline.vertices
  candidatePreserves : PreservesPreparation candidate baseline
  baselinePreserves : PreservesPreparation baseline candidate

theorem PreparationEquivalent.refl (organization : Organization limits) :
    PreparationEquivalent organization organization :=
  ⟨rfl, PreservesPreparation.refl organization, PreservesPreparation.refl organization⟩

theorem PreparationEquivalent.symm (same : PreparationEquivalent candidate baseline) :
    PreparationEquivalent baseline candidate :=
  ⟨same.sameVertices.symm, same.baselinePreserves, same.candidatePreserves⟩

theorem PreparationEquivalent.trans (first : PreparationEquivalent candidate middle)
    (second : PreparationEquivalent middle baseline) : PreparationEquivalent candidate baseline :=
  ⟨first.sameVertices.trans second.sameVertices, first.candidatePreserves.trans second.candidatePreserves,
    second.baselinePreserves.trans first.baselinePreserves⟩

/-- A weaker organization keeps the skills and uses a suborder of
the original strict ancestry relation. -/
structure OrderWeakening (candidate baseline : Organization limits) : Prop where
  sameVertices : candidate.vertices = baseline.vertices
  included : ∀ ⦃earlier later⦄, candidate.before earlier later → baseline.before earlier later

/-- To justify a weakening it suffices to match preparations of the original
order. The reverse match can reuse the same study derivations. -/
structure EquivalentWeakening (candidate baseline : Organization limits) : Prop where
  weaker : OrderWeakening candidate baseline
  preserves : PreservesPreparation candidate baseline

theorem EquivalentWeakening.equivalent (step : EquivalentWeakening candidate baseline) :
    PreparationEquivalent candidate baseline :=
  ⟨step.weaker.sameVertices, step.preserves, fun _ _ _ prepared =>
    prepared.of_stronger_order step.weaker.sameVertices.symm step.weaker.included⟩

theorem EquivalentWeakening.refl (organization : Organization limits) :
    EquivalentWeakening organization organization :=
  ⟨⟨rfl, fun {_ _} known => known⟩, PreservesPreparation.refl organization⟩

theorem EquivalentWeakening.trans (first : EquivalentWeakening candidate middle)
    (second : EquivalentWeakening middle baseline) : EquivalentWeakening candidate baseline :=
  ⟨⟨first.weaker.sameVertices.trans second.weaker.sameVertices,
    fun {_ _} known => second.weaker.included (first.weaker.included known)⟩, first.preserves.trans second.preserves⟩

/-- A removal step strictly reduces the ancestry relation. Both endpoints are
strict orders, so a step may remove several ancestry pairs together. -/
def NormalizationStep (baseline candidate : Organization limits) : Prop :=
  EquivalentWeakening candidate baseline ∧
    ∃ earlier later, baseline.before earlier later ∧ ¬ candidate.before earlier later

theorem equivalentWeakening_of_reachable (path : Order.ReachFrom NormalizationStep baseline candidate) :
    EquivalentWeakening candidate baseline := by
  induction path with
  | start => exact EquivalentWeakening.refl baseline
  | step _ next preserves => exact next.1.trans preserves

section Comparison

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  {representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits)}
  {standard : Standard Input} {capacity : Nat}

private theorem dominates_of_preserves (sameVertices : candidate.vertices = baseline.vertices)
    (preserves : PreservesPreparation candidate baseline) :
    Dominates representations representations standard capacity candidate baseline := by
  rintro prices budget ⟨teaches, preparation, prepared, within⟩
  obtain ⟨replacement, replacementPrepared, replacementLe⟩ :=
    preserves prices capacity preparation prepared
  exact ⟨teaches.of_same_vertices sameVertices, replacement, replacementPrepared,
    SkillCost.orderedCost.le_trans replacementLe within⟩

/-- Either equivalent organization achieves every budget of the other under
the same representations and standard, at all common prices. -/
theorem PreparationEquivalent.mutually_dominates (equivalent : PreparationEquivalent candidate baseline) :
    Dominates representations representations standard capacity candidate baseline ∧
    Dominates representations representations standard capacity baseline candidate :=
  ⟨dominates_of_preserves equivalent.sameVertices equivalent.candidatePreserves,
    dominates_of_preserves equivalent.sameVertices.symm equivalent.baselinePreserves⟩

end Comparison

private noncomputable def ancestryPairs (organization : Organization limits) :
    List (Term limits × Term limits) := by
  classical
  exact (organization.vertices.flatMap fun earlier =>
    organization.vertices.map fun later => (earlier, later)).filter
    (fun pair => decide (organization.before pair.1 pair.2))

private theorem mem_ancestryPairs (organization : Organization limits) (earlier later : Term limits) :
    (earlier, later) ∈ ancestryPairs organization ↔ organization.before earlier later := by
  classical
  simp only [ancestryPairs, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro known
    obtain ⟨first, second⟩ := organization.ends earlier later known
    exact ⟨List.mem_flatMap.mpr ⟨earlier, first, List.mem_map.mpr ⟨later, second, rfl⟩⟩, known⟩

private theorem normalizationStep_decreases (step : NormalizationStep baseline candidate) :
    (ancestryPairs candidate).length < (ancestryPairs baseline).length := by
  classical
  have sameVertices := step.1.weaker.sameVertices
  have sublist : List.Sublist (ancestryPairs candidate) (ancestryPairs baseline) := by
    unfold ancestryPairs
    rw [sameVertices]
    let pairs := baseline.vertices.flatMap fun earlier =>
      baseline.vertices.map fun later => (earlier, later)
    let old := fun pair : Term limits × Term limits => decide (baseline.before pair.1 pair.2)
    let new := fun pair : Term limits × Term limits => decide (candidate.before pair.1 pair.2)
    change List.Sublist (pairs.filter new) (pairs.filter old)
    have absorbed : (fun pair => new pair && old pair) = new := by
      funext pair
      by_cases kept : candidate.before pair.1 pair.2
      · simp [old, new, kept, step.1.weaker.included kept]
      · simp [new, kept]
    have filtered := List.filter_sublist (p := new) (l := pairs.filter old)
    rwa [List.filter_filter, absorbed] at filtered
  obtain ⟨earlier, later, before, removed⟩ := step.2
  apply Nat.lt_of_not_ge
  intro atLeast
  have same := sublist.eq_of_length_le atLeast
  exact removed ((mem_ancestryPairs candidate earlier later).mp
    (same.symm ▸ (mem_ancestryPairs baseline earlier later).mpr before))

/-- Successive justified removals can reach an inclusion-minimal equivalent
weakening. -/
theorem exists_normalization (organization : Organization limits) :
    ∃ normalized, Order.ReachFrom NormalizationStep organization normalized ∧
      ∀ weaker, ¬ NormalizationStep normalized weaker := by
  classical
  generalize bound_eq : (ancestryPairs organization).length = bound
  induction bound using Nat.strongRecOn generalizing organization with
  | ind bound smaller =>
    by_cases next : ∃ weaker, NormalizationStep organization weaker
    · obtain ⟨weaker, step⟩ := next
      have decreases := normalizationStep_decreases step
      rw [bound_eq] at decreases
      obtain ⟨normalized, path, minimal⟩ := smaller _ decreases weaker rfl
      refine ⟨normalized, ?_, minimal⟩
      clear minimal
      induction path with
      | start => exact .step .start step
      | step _ later path => exact .step path later
    · exact ⟨organization, .start, fun weaker step => next ⟨weaker, step⟩⟩

end Ink.Control.DAG
