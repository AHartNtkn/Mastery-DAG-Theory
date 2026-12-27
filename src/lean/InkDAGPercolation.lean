import InkDAGNormalization

/-! Local normalization by deleting single pairs from strict ancestry. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel

variable {limits : Limits} {candidate baseline : Organization limits}
  {first second : Term limits}

/-- Remove just one cover pair, retaining all other strict prerequisites. -/
def deleteCover (baseline : Organization limits) (first second : Term limits)
    (cover : Cover baseline.dag first second) : Organization limits where
  entry := baseline.entry
  dag :=
    { vertices := baseline.dag.vertices
      nodup := baseline.dag.nodup
      before := fun earlier later =>
        baseline.dag.before earlier later ∧ ¬ (earlier = first ∧ later = second)
      ends := fun earlier later known => baseline.dag.ends earlier later known.1
      irrefl := fun term known => baseline.dag.irrefl term known.1
      trans := by
        intro earlier intermediate later left right
        refine ⟨baseline.dag.trans earlier intermediate later left.1 right.1, ?_⟩
        rintro ⟨rfl, rfl⟩
        exact cover.2 ⟨intermediate, left.1, right.1⟩ }

theorem deleteCover_weaker (cover : Cover baseline.dag first second) :
    OrderWeakening (deleteCover baseline first second cover) baseline :=
  ⟨rfl, fun {_ _} known => known.1⟩

theorem deleteCover_step (cover : Cover baseline.dag first second)
    (preserves : PreservesPreparation (deleteCover baseline first second cover) baseline) :
    NormalizationStep baseline (deleteCover baseline first second cover) :=
  ⟨⟨deleteCover_weaker cover, preserves⟩, first, second, cover.1, fun known => known.2 ⟨rfl, rfl⟩⟩

private theorem exists_missing_cover
    (removed : ∃ earlier later, baseline.dag.before earlier later ∧
      ¬ candidate.dag.before earlier later) :
    ∃ earlier later, Cover baseline.dag earlier later ∧ ¬ candidate.dag.before earlier later := by
  classical
  apply Classical.byContradiction
  intro missing
  have retain : ∀ earlier later, Cover baseline.dag earlier later → candidate.dag.before earlier later := by
    intro earlier later cover
    apply Classical.byContradiction
    intro absent
    exact missing ⟨earlier, later, cover, absent⟩
  have retainPath {earlier later : Term limits} (path : CoverPath baseline.dag earlier later) :
      candidate.dag.before earlier later := by
    induction path with
    | single cover => exact retain _ _ cover
    | extend _ cover prefixRetained =>
      exact candidate.dag.trans _ _ _ prefixRetained (retain _ _ cover)
  obtain ⟨earlier, later, known, absent⟩ := removed
  exact absent (retainPath ((coverPath_iff_before baseline.dag).mpr known))

/-- A strict equivalent weakening always omits a cover that can be deleted
while retaining equivalence and still containing the target ancestry. -/
theorem NormalizationStep.exists_safe_cover (step : NormalizationStep baseline candidate) :
    ∃ first second, ∃ cover : Cover baseline.dag first second,
      NormalizationStep baseline (deleteCover baseline first second cover) ∧
      EquivalentWeakening candidate (deleteCover baseline first second cover) := by
  obtain ⟨first, second, cover, absent⟩ := exists_missing_cover step.2
  have toward : OrderWeakening candidate (deleteCover baseline first second cover) := by
    refine ⟨step.1.weaker.sameMemory, ?_⟩
    intro earlier later known
    refine ⟨step.1.weaker.included known, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact absent known
  refine ⟨first, second, cover, deleteCover_step cover ?_, ?_⟩
  · intro prices capacity preparation prepared
    obtain ⟨replacement, replacementPrepared, replacementLe⟩ :=
      step.1.preserves prices capacity preparation prepared
    exact ⟨replacement, replacementPrepared.of_stronger_order toward.sameMemory toward.included,
      replacementLe⟩
  · exact ⟨toward, fun prices capacity preparation prepared =>
      step.1.preserves prices capacity preparation
        (prepared.of_stronger_order rfl (deleteCover_weaker cover).included)⟩

/-- Checking single cover deletions suffices to recognize inclusion-minimality
among equivalent weakenings. -/
theorem no_safe_cover_iff_minimal (baseline : Organization limits) :
    (∀ first second, ∀ cover : Cover baseline.dag first second,
      ¬ PreservesPreparation (deleteCover baseline first second cover) baseline) ↔
    ∀ candidate, ¬ NormalizationStep baseline candidate := by
  constructor
  · intro noSafe candidate step
    obtain ⟨first, second, cover, safe, _⟩ := step.exists_safe_cover
    exact noSafe first second cover safe.1.preserves
  · intro minimal first second cover preserves
    exact minimal _ (deleteCover_step cover preserves)

end Ink.Control.DAG
