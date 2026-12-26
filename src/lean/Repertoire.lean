import IdealExtension

/-! Compare finite Ink program repertoires by charges along successful prescriptions. -/

set_option autoImplicit false

namespace Ink

open SkillModel Contracts Comparison Order

/-- A finite set of Ink programs, presented by a duplicate-free list. -/
structure Repertoire (limits : Limits) where
  vertices : List (Code limits)
  nodup : vertices.Nodup

namespace Repertoire

variable {limits : Limits}

/-- The discrete strict order on the repertoire. -/
def toMasteryDAG (repertoire : Repertoire limits) : MasteryDAG (Code limits) where
  vertices := repertoire.vertices
  nodup := repertoire.nodup
  before := fun _ _ => False
  ends := fun _ _ impossible => impossible.elim
  irrefl := fun _ impossible => impossible
  trans := fun _ _ _ impossible => impossible.elim

/-- The repertoire at the common open board cue. -/
def curriculum (repertoire : Repertoire limits) : Curriculum (Code limits) Unit :=
  openCurriculum repertoire.toMasteryDAG

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (weights : Weights) (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))

/-- The common-port repertoire candidate, with a single entrant starting empty. -/
noncomputable def candidate (repertoire : Repertoire limits) :=
  toPortCandidate (Entrant := Unit) (machine limits) weights repertoire.curriculum (fun _ => ()) ports

/-- The study and assessment operations of the repertoire. -/
noncomputable def ops (repertoire : Repertoire limits) :=
  compile (candidate weights ports repertoire)

variable {Continuation : Type}

/-- The repertoire passes a demand under a limit on actual cumulative charges. -/
def Passes (repertoire : Repertoire limits) (demand : Demand Tag Continuation)
    (limit : Limit SkillCost Input demand) : Prop :=
  Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops weights ports repertoire)
    (fun _ => True) demand limit none

/-- A feasible footprint records the checks on a successful prescription at a demand tree. -/
def Feasible (repertoire : Repertoire limits) (demand : Demand Tag Continuation)
    (footprint : At demand × List (Sigma Input) × SkillCost → Prop) : Prop :=
  FeasibleFootprints SkillCost.orderedCost SkillCost.peakBound (view := id)
    (ops weights ports repertoire) (fun _ => True) demand none footprint

/-- Weak dominance matches every feasible baseline footprint with a feasible
candidate footprint whose checks are bounded at the same positions and public input histories. -/
def Dominates (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  ∀ (demand : Demand Tag Continuation) baselineFootprint,
    Feasible weights ports baseline demand baselineFootprint →
    ∃ candidateFootprint, Feasible weights ports candidate demand candidateFootprint ∧
      Includes (Hull (CheckLe SkillCost.orderedCost) baselineFootprint) candidateFootprint

/-- A gain is a feasible candidate footprint whose downward hull contains no
feasible baseline footprint at the same demand tree. -/
def HasGain (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  ∃ demand : Demand Tag Continuation, ∃ candidateFootprint,
    Feasible weights ports candidate demand candidateFootprint ∧
    ¬ ∃ baselineFootprint, Feasible weights ports baseline demand baselineFootprint ∧
      Includes (Hull (CheckLe SkillCost.orderedCost) candidateFootprint) baselineFootprint

/-- Strict dominance is weak dominance with a gain. -/
def StrictlyDominates (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  Dominates weights ports Continuation candidate baseline ∧ HasGain weights ports Continuation candidate baseline

/-- Footprint dominance preserves every downward charge limit on every demand tree. -/
theorem dominates_iff_downward_limits {candidate baseline : Repertoire limits} :
    Dominates weights ports Continuation candidate baseline ↔
      ∀ (demand : Demand Tag Continuation) limit, Downward SkillCost.orderedCost limit →
        Passes weights ports baseline demand limit → Passes weights ports candidate demand limit := by
  constructor
  · intro dominates demand
    exact (dominates_downward_iff SkillCost.orderedCost SkillCost.peakBound).mpr (dominates demand)
  · intro preserves demand
    exact (dominates_downward_iff SkillCost.orderedCost SkillCost.peakBound).mp (preserves demand)

/-- A separating downward limit exists exactly when the candidate has a gain. -/
theorem hasGain_iff_separating_limit {candidate baseline : Repertoire limits} :
    HasGain weights ports Continuation candidate baseline ↔
      ∃ demand : Demand Tag Continuation, ∃ limit, Downward SkillCost.orderedCost limit ∧
        Passes weights ports candidate demand limit ∧ ¬ Passes weights ports baseline demand limit := by
  constructor
  · rintro ⟨demand, witness⟩
    exact ⟨demand, (strict_downward_iff SkillCost.orderedCost SkillCost.peakBound).mpr witness⟩
  · rintro ⟨demand, witness⟩
    exact ⟨demand, (strict_downward_iff SkillCost.orderedCost SkillCost.peakBound).mp witness⟩

/-- Repertoire inclusion preserves every successful prescription on the old programs. -/
theorem dominates_of_inclusion {candidate baseline : Repertoire limits}
    (includes : ∀ program ∈ baseline.vertices, program ∈ candidate.vertices) :
    Dominates weights ports Continuation candidate baseline := by
  apply (dominates_iff_downward_limits weights ports).mpr
  intro demand limit _ pass
  have extension : PortDominates SkillCost.orderedCost SkillCost.peakBound (view := @id Unit)
      (Repertoire.candidate weights ports candidate) (Repertoire.candidate weights ports baseline)
      (fun _ (_ : Demand Tag Continuation) _ _ => True) :=
    portDominates_of_idealExtension (old := baseline.curriculum) (new := candidate.curriculum) (machine limits) weights (fun _ => ()) ports
      (fun _ _ => False) includes (fun _ _ _ => Iff.rfl)
      (openCurriculum_inherits baseline.toMasteryDAG) (openCurriculum_inherits candidate.toMasteryDAG)
      (fun _ => ⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩)
  exact (extension ⟨fun _ => True, demand, limit, none⟩ ⟨trivial, pass⟩).2

/-- Presentations with the same members give the same operations. -/
theorem ops_eq_of_same_members {first second : Repertoire limits}
    (sameMembers : ∀ program, program ∈ first.vertices ↔ program ∈ second.vertices) :
    ops weights ports first = ops weights ports second :=
  compile_eq_of_shared_retrieval (machine limits) weights (openCurriculum_inherits first.toMasteryDAG)
    (openCurriculum_inherits second.toMasteryDAG) sameMembers (fun _ _ => Iff.rfl) (fun _ => ()) ports
    (fun (_ : Unit) _ => False)

/-- Equal membership precludes any separating gain. -/
theorem no_gain_of_same_members {candidate baseline : Repertoire limits}
    (sameMembers : ∀ program, program ∈ candidate.vertices ↔ program ∈ baseline.vertices) :
    ¬ HasGain weights ports Continuation candidate baseline := by
  rw [hasGain_iff_separating_limit]
  rintro ⟨demand, limit, _, pass, reject⟩
  apply reject
  unfold Passes at *
  rwa [ops_eq_of_same_members weights ports sameMembers] at pass

end Repertoire

end Ink
