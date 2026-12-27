import InkControlStudy

/-! Comparison of finite prerequisite organizations for the Ink controller. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits}

/-- An organization is a finite strict prerequisite order and a standing entry. -/
structure Organization (limits : Limits) where
  dag : MasteryDAG (Term limits)
  entry : Term limits

/-- The assessment memory contains all vertices and the standing entry. -/
def Organization.memory (organization : Organization limits) : Memory limits :=
  ⟨organization.dag.vertices, some organization.entry⟩

open Classical in
/-- The study memory of a vertex contains its strict ancestors. -/
noncomputable def Organization.ancestors (organization : Organization limits) (term : Term limits) :
    Memory limits :=
  ⟨organization.dag.vertices.filter (fun prior => decide (organization.dag.before prior term)), none⟩

/-- A term belongs to a study memory precisely when it is a strict ancestor. -/
@[simp] theorem Organization.mem_ancestors (organization : Organization limits) (prior term : Term limits) :
    prior ∈ (organization.ancestors term).procedures ↔ organization.dag.before prior term := by
  classical
  simp only [Organization.ancestors, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun before => ⟨(organization.dag.ends prior term before).1, before⟩⟩

/-- Preparation pays physical study at every vertex, pooled decision installation, and the standing link. -/
noncomputable def preparationCharge (prices : Weights) (organization : Organization limits)
    (effort : Term limits → Effort) : SkillCost :=
  organization.dag.vertices.foldr (fun term total => (SkillCost.studyCharge (effort term)).add total)
    ((Study.linkCharge prices).add (Installation.charge prices organization.dag.vertices))

/-- A preparation has a fitting full memory and a study derivation for every vertex
using its strict ancestors. Every vertex and the standing link are paid for. -/
def Prepares (prices : Weights) (capacity : Nat) (organization : Organization limits)
    (preparation : SkillCost) : Prop :=
  organization.entry ∈ organization.dag.vertices ∧
  Fits capacity organization.memory ∧
  ∃ effort : Term limits → Effort,
    (∀ term ∈ organization.dag.vertices,
      let earlier := organization.ancestors term
      let resulting := Study.install earlier term
      Derives prices earlier resulting .study (Completed resulting term) term (effort term).work (effort term).live) ∧
    preparation = preparationCharge prices organization effort

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- One complete preparation and its full standing memory supply a feasible footprint. -/
def Feasible (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (organization : Organization limits) (footprint : Check Input → Prop) : Prop :=
  ∃ preparation,
    Prepares prices capacity organization preparation ∧
    Solves representations prices law organization.memory ∧
    footprint = checks representations prices law organization.memory preparation

/-- The organization passes when one feasible footprint meets the whole limit. -/
def Passes (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (organization : Organization limits) (limit : Check Input → Prop) : Prop :=
  Order.Passes (Feasible representations prices law capacity organization) limit

/-- Dominance covers every feasible baseline footprint at common prices, capacity and
semantic tasks. The representations may differ. An infeasible baseline makes it vacuous. -/
def DominatesAt
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : Organization limits) : Prop :=
  Order.FootprintDominates CheckLe
    (Feasible representations prices law capacity candidate)
    (Feasible baselineRepresentations prices law capacity baseline)

/-- At fixed prices, dominance is exactly preservation of passage for every downward limit. -/
theorem dominatesAt_iff_downward_limits
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : Organization limits) :
    DominatesAt representations baselineRepresentations prices law capacity candidate baseline ↔
      ∀ limit, Order.Lower CheckLe limit →
        Passes baselineRepresentations prices law capacity baseline limit →
        Passes representations prices law capacity candidate limit :=
  (Order.exactOrder CheckLe CheckLe.refl CheckLe.trans _ _).symm

/-- A strict comparison holds when the candidate dominates and reverse dominance fails. -/
def StrictlyDominatesAt
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : Organization limits) : Prop :=
  DominatesAt representations baselineRepresentations prices law capacity candidate baseline ∧
  ¬ DominatesAt baselineRepresentations representations prices law capacity baseline candidate

/-- A gain is witnessed by a downward limit passed only by the candidate. -/
theorem strictlyDominatesAt_iff_downward_limits
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (prices : Weights) (law : Overlap.Law) (capacity : Nat)
    (candidate baseline : Organization limits) :
    StrictlyDominatesAt representations baselineRepresentations prices law capacity candidate baseline ↔
      DominatesAt representations baselineRepresentations prices law capacity candidate baseline ∧
      ∃ limit, Order.Lower CheckLe limit ∧
        Passes representations prices law capacity candidate limit ∧
        ¬ Passes baselineRepresentations prices law capacity baseline limit := by
  classical
  rw [StrictlyDominatesAt, dominatesAt_iff_downward_limits baselineRepresentations representations]
  constructor
  · rintro ⟨preserves, notReverse⟩
    refine ⟨preserves, Classical.byContradiction fun noLimit => notReverse ?_⟩
    intro limit lower candidatePasses
    exact Classical.byContradiction fun baselineFails => noLimit ⟨limit, lower, candidatePasses, baselineFails⟩
  · rintro ⟨preserves, limit, lower, candidatePasses, baselineFails⟩
    exact ⟨preserves, fun reverses => baselineFails (reverses limit lower candidatePasses)⟩

/-- Robust dominance means dominance at every common price and recognition law. -/
def Dominates
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (capacity : Nat) (candidate baseline : Organization limits) : Prop :=
  ∀ prices law,
    DominatesAt representations baselineRepresentations prices law capacity candidate baseline

/-- Robust dominance is exactly preservation of passage at every common calibration. -/
theorem dominates_iff_downward_limits
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (capacity : Nat) (candidate baseline : Organization limits) :
    Dominates representations baselineRepresentations capacity candidate baseline ↔
      ∀ prices law limit, Order.Lower CheckLe limit →
        Passes baselineRepresentations prices law capacity baseline limit →
        Passes representations prices law capacity candidate limit := by
  constructor
  · intro dominates prices law
    exact (dominatesAt_iff_downward_limits representations baselineRepresentations
      prices law capacity candidate baseline).mp (dominates prices law)
  · intro preserves prices law
    exact (dominatesAt_iff_downward_limits representations baselineRepresentations
      prices law capacity candidate baseline).mpr (preserves prices law)

/-- Robust strict dominance requires robust coverage with a gain at some shared calibration. -/
def StrictlyDominates
    (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (capacity : Nat) (candidate baseline : Organization limits) : Prop :=
  Dominates representations baselineRepresentations capacity candidate baseline ∧
  ∃ prices law,
    StrictlyDominatesAt representations baselineRepresentations prices law capacity candidate baseline

end Family

end Ink.Control.DAG
