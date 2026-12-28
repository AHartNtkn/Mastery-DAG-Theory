import InkDAGNormalization
import InkInvestmentBound

/-! Local normalization by deleting single pairs from strict ancestry. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel Study

variable {limits : Limits} {candidate baseline : Organization limits}
  {first second : Term limits}

/-- Remove just one cover pair, retaining all other strict prerequisites. -/
def deleteCover (baseline : Organization limits) (first second : Term limits)
    (cover : Cover baseline first second) : Organization limits where
  vertices := baseline.vertices
  nodup := baseline.nodup
  before := fun earlier later =>
    baseline.before earlier later ∧ ¬ (earlier = first ∧ later = second)
  ends := fun earlier later known => baseline.ends earlier later known.1
  irrefl := fun term known => baseline.irrefl term known.1
  trans := by
    intro earlier intermediate later left right
    refine ⟨baseline.trans earlier intermediate later left.1 right.1, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact cover.2 ⟨intermediate, left.1, right.1⟩

theorem deleteCover_weaker (cover : Cover baseline first second) :
    OrderWeakening (deleteCover baseline first second cover) baseline :=
  ⟨rfl, fun {_ _} known => known.1⟩

theorem deleteCover_step (cover : Cover baseline first second)
    (preserves : PreservesPreparation (deleteCover baseline first second cover) baseline) :
    NormalizationStep baseline (deleteCover baseline first second cover) :=
  ⟨⟨deleteCover_weaker cover, preserves⟩, first, second, cover.1, fun known => known.2 ⟨rfl, rfl⟩⟩

private theorem exists_missing_cover
    (removed : ∃ earlier later, baseline.before earlier later ∧
      ¬ candidate.before earlier later) :
    ∃ earlier later, Cover baseline earlier later ∧ ¬ candidate.before earlier later := by
  classical
  apply Classical.byContradiction
  intro missing
  have retain : ∀ earlier later, Cover baseline earlier later → candidate.before earlier later := by
    intro earlier later cover
    apply Classical.byContradiction
    intro absent
    exact missing ⟨earlier, later, cover, absent⟩
  have retainPath {earlier later : Term limits} (path : CoverPath baseline earlier later) :
      candidate.before earlier later := by
    induction path with
    | single cover => exact retain _ _ cover
    | extend _ cover prefixRetained =>
      exact candidate.trans _ _ _ prefixRetained (retain _ _ cover)
  obtain ⟨earlier, later, known, absent⟩ := removed
  exact absent (retainPath ((coverPath_iff_before baseline).mpr known))

/-- A strict equivalent weakening always omits a cover that can be deleted
while retaining equivalence and still containing the target ancestry. -/
theorem NormalizationStep.exists_safe_cover (step : NormalizationStep baseline candidate) :
    ∃ first second, ∃ cover : Cover baseline first second,
      NormalizationStep baseline (deleteCover baseline first second cover) ∧
      EquivalentWeakening candidate (deleteCover baseline first second cover) := by
  obtain ⟨first, second, cover, absent⟩ := exists_missing_cover step.2
  have toward : OrderWeakening candidate (deleteCover baseline first second cover) := by
    refine ⟨step.1.weaker.sameVertices, ?_⟩
    intro earlier later known
    refine ⟨step.1.weaker.included known, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact absent known
  refine ⟨first, second, cover, deleteCover_step cover ?_, ?_⟩
  · intro prices capacity preparation prepared
    obtain ⟨interim, interimPrepared, interimLe⟩ :=
      step.1.preserves prices capacity preparation prepared
    obtain ⟨replacement, replacementPrepared, replacementLe⟩ :=
      interimPrepared.of_stronger_order toward.sameVertices.symm toward.included
    exact ⟨replacement, replacementPrepared, SkillCost.orderedCost.le_trans replacementLe interimLe⟩
  · refine ⟨toward, fun prices capacity preparation prepared => ?_⟩
    obtain ⟨interim, interimPrepared, interimLe⟩ :=
      prepared.of_stronger_order (candidate := baseline) rfl (deleteCover_weaker cover).included
    obtain ⟨replacement, replacementPrepared, replacementLe⟩ :=
      step.1.preserves prices capacity interim interimPrepared
    exact ⟨replacement, replacementPrepared, SkillCost.orderedCost.le_trans replacementLe interimLe⟩

/-- Checking single cover deletions suffices to recognize inclusion-minimality
among equivalent weakenings. -/
theorem no_safe_cover_iff_minimal (baseline : Organization limits) :
    (∀ first second, ∀ cover : Cover baseline first second,
      ¬ PreservesPreparation (deleteCover baseline first second cover) baseline) ↔
    ∀ candidate, ¬ NormalizationStep baseline candidate := by
  constructor
  · intro noSafe candidate step
    obtain ⟨first, second, cover, safe, _⟩ := step.exists_safe_cover
    exact noSafe first second cover safe.1.preserves
  · intro minimal first second cover preserves
    exact minimal _ (deleteCover_step cover preserves)

/-- Deleting a cover takes the prerequisite away from its own target. -/
private theorem deleteCover_target_ancestors (cover : Cover baseline first second) (prior : Term limits) :
    prior ∈ ((deleteCover baseline first second cover).ancestors second).procedures ↔
      prior ∈ (baseline.otherAncestors first second).procedures := by
  rw [Organization.mem_ancestors, Organization.mem_otherAncestors]
  simp [deleteCover]

/-- Deleting a cover leaves the ancestors of every other skill alone. -/
private theorem deleteCover_other_ancestors (cover : Cover baseline first second) {term : Term limits}
    (different : term ≠ second) (prior : Term limits) :
    prior ∈ ((deleteCover baseline first second cover).ancestors term).procedures ↔
      prior ∈ (baseline.ancestors term).procedures := by
  rw [Organization.mem_ancestors, Organization.mem_ancestors]
  simp [deleteCover, different]

/-- The other ancestors together with the prerequisite are all the ancestors. -/
theorem install_otherAncestors (cover : Cover baseline first second) (prior : Term limits) :
    prior ∈ (install (baseline.otherAncestors first second) first).procedures ↔
      prior ∈ (baseline.ancestors second).procedures := by
  classical
  change prior ∈ first :: (baseline.otherAncestors first second).procedures ↔ _
  rw [List.mem_cons, Organization.mem_otherAncestors, Organization.mem_ancestors]
  constructor
  · rintro (rfl | known)
    · exact cover.1
    · exact known.1
  · intro known
    by_cases same : prior = first
    · exact .inl same
    · exact .inr ⟨known, same⟩

/-- A direct prerequisite that adds nothing to the other ancestors of its target can be dropped
at no cost to the organization. A prerequisite that is not beneficial is always such a one. -/
theorem deleteCover_preserves_of_not_eases (cover : Cover baseline first second)
    (pointless : ∀ prices, ¬ Eases prices (baseline.otherAncestors first second) first second) :
    PreservesPreparation (deleteCover baseline first second cover) baseline := by
  intro prices capacity preparation prepared
  refine prepared.of_efforts rfl fun term _ effort learns => ?_
  by_cases target : term = second
  · subst target
    obtain ⟨other, otherLearns, noMore⟩ :
        ∃ other, LearnsAt prices (baseline.otherAncestors first term) term other ∧ other ≤ effort :=
      Classical.byContradiction fun unmatched => pointless prices ⟨effort,
        learns.of_same_procedures fun prior => (install_otherAncestors cover prior).symm,
        fun other otherLearns => Nat.lt_of_not_le fun below => unmatched ⟨other, otherLearns, below⟩⟩
    exact ⟨other, otherLearns.of_same_procedures
      (fun prior => (deleteCover_target_ancestors cover prior).symm), noMore⟩
  · exact ⟨effort, learns.of_same_procedures
      (fun prior => (deleteCover_other_ancestors cover target prior).symm), Nat.le_refl _⟩

/-- Dropping a direct prerequisite that adds something to the other ancestors of its target raises
the total effort. Every preparation without it is beaten by one that keeps it. -/
theorem Eases.deletion_costs {prices : Weights} {capacity : Nat} {preparation : SkillCost}
    (eases : Eases prices (baseline.otherAncestors first second) first second) (cover : Cover baseline first second)
    (prepared : Prepares prices capacity (deleteCover baseline first second cover) preparation) :
    ∃ better, Prepares prices capacity baseline better ∧ SkillCost.le better preparation ∧
      better.investment < preparation.investment := by
  classical
  obtain ⟨effort, installed, cheaper⟩ := eases
  have learns := installed.of_same_procedures (install_otherAncestors cover)
  obtain ⟨fits, others, learned, rfl⟩ := prepared
  have known : second ∈ baseline.vertices := (baseline.ends _ _ cover.1).2
  let chosen (term : Term limits) : Nat := if term = second then effort else others term
  have target : effort < others second := cheaper _ ((learned second known).of_same_procedures
    (deleteCover_target_ancestors cover))
  have below : ∀ term ∈ baseline.vertices, chosen term ≤ others term := by
    intro term _
    by_cases same : term = second
    · subst same
      simpa [chosen] using Nat.le_of_lt target
    · simp [chosen, same]
  refine ⟨preparationCharge baseline chosen, ⟨fits, chosen, ?_, rfl⟩, preparationCharge_le below, ?_⟩
  · intro term member
    by_cases same : term = second
    · subst same
      simpa [chosen] using learns
    · simpa [chosen, same] using
        (learned term member).of_same_procedures (deleteCover_other_ancestors cover same)
  · rw [preparationCharge_investment, preparationCharge_investment]
    change (baseline.vertices.map chosen).sum < (baseline.vertices.map others).sum
    have strict : chosen second < others second := by simpa [chosen] using target
    clear learned fits
    revert below known
    induction baseline.vertices with
    | nil => simp
    | cons term terms ih =>
      intro known below
      have first := below term List.mem_cons_self
      have rest := fun later member => below later (List.mem_cons_of_mem _ member)
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp known with rfl | later
      · have remaining : (terms.map chosen).sum ≤ (terms.map others).sum := by
          clear ih known below
          induction terms with
          | nil => exact Nat.le_refl _
          | cons term terms ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (rest term List.mem_cons_self)
              (ih fun later member => rest later (List.mem_cons_of_mem _ member))
        omega
      · have := ih later rest
        omega

/-- Once no prerequisite can be dropped, every direct prerequisite that remains can help. -/
theorem justified_of_minimal (minimal : ∀ candidate, ¬ NormalizationStep baseline candidate)
    (prices : Weights) : Justified prices baseline := fun first second cover =>
  Classical.byContradiction fun pointless =>
    (no_safe_cover_iff_minimal baseline).mpr minimal first second cover
      (deleteCover_preserves_of_not_eases cover fun _ eases =>
        pointless ⟨_, eases.at_prices prices⟩)

end Ink.Control.DAG
