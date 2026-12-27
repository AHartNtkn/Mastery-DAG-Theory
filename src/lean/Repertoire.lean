import SharedRetrieval
import InkPreparation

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

/-- A study step names one target and the exact charge of its preparation. -/
structure StudyStep (limits : Limits) where
  target : Code limits
  work : Nat
  peak : Nat

/-- A study step is ready when its fresh target belongs to the repertoire and
its preparation charge is attainable from the current mastery. -/
def StudyReady (weights : Weights) (repertoire : Repertoire limits)
    (mastered : MasteryState (Code limits)) (step : StudyStep limits) : Prop :=
  (∀ program, mastered program → program ∈ repertoire.vertices) ∧
    step.target ∈ repertoire.vertices ∧ ¬ mastered step.target ∧
    Preparation.Achievable weights mastered step.target step.work step.peak

/-- Assessment at the common open cue uses the same checked call as the
compiled open curriculum. -/
noncomputable def assessment (repertoire : Repertoire limits) :
    MasteryState (Code limits) → (tag : Tag) → Method (Code limits) → Input tag → Option SkillCost :=
  Contracts.call (toInterpreter (machine limits) weights repertoire.curriculum (fun _ => ()) ports)

open Classical in
/-- Comparison starts empty, learns the target of each feasible study step,
and assesses using the common task ports. -/
noncomputable def ops (repertoire : Repertoire limits) :
    Comparison.Ops SkillCost Unit (StudyStep limits) (MasteryState (Code limits))
      Input (fun _ => Method (Code limits)) where
  init := fun _ _ => False
  front := StudyReady weights repertoire
  learn mastered step :=
    if StudyReady weights repertoire mastered step then
      some (gain mastered step.target, SkillCost.studyCharge ⟨step.work, step.peak, 0⟩)
    else none
  learn_front mastered step next charge learned := by
    split at learned
    · assumption
    · cases learned
  call := assessment weights ports repertoire

/-- A successful preparation step has exactly its specified charge and adds its target. -/
theorem learn_eq_some_iff {repertoire : Repertoire limits}
    {mastered next : MasteryState (Code limits)} {step : StudyStep limits} {charge : SkillCost} :
    (ops weights ports repertoire).learn mastered step = some (next, charge) ↔
      StudyReady weights repertoire mastered step ∧ next = gain mastered step.target ∧
        charge = SkillCost.studyCharge ⟨step.work, step.peak, 0⟩ := by
  classical
  by_cases ready : StudyReady weights repertoire mastered step
  · simp [ops, ready, eq_comm]
  · simp [ops, ready]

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
  ∀ demand : Demand Tag Continuation,
    FootprintDominates (CheckLe SkillCost.orderedCost)
      (Feasible weights ports candidate demand)
      (Feasible weights ports baseline demand)

/-- A gain is a feasible candidate footprint whose downward hull contains no
feasible baseline footprint at the same demand tree. -/
def HasGain (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  ∃ demand : Demand Tag Continuation,
    FootprintHasGain (CheckLe SkillCost.orderedCost)
      (Feasible weights ports candidate demand)
      (Feasible weights ports baseline demand)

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

private theorem assessment_eq_on_supported {first second : Repertoire limits}
    {mastered : MasteryState (Code limits)}
    (firstSupported : ∀ program, mastered program → program ∈ first.vertices)
    (secondSupported : ∀ program, mastered program → program ∈ second.vertices)
    (tag : Tag) (method : Method (Code limits)) (input : Input tag) :
    assessment weights ports first mastered tag method input =
      assessment weights ports second mastered tag method input := by
  have firstIdeal : Ideal (openCurriculum first.toMasteryDAG).toMasteryDAG mastered := ⟨firstSupported, fun _ _ h => h.elim⟩
  have secondIdeal : Ideal (openCurriculum second.toMasteryDAG).toMasteryDAG mastered := ⟨secondSupported, fun _ _ h => h.elim⟩
  obtain ⟨available, _, charge⟩ := shared_retrieval_assessment (machine limits) weights
    (openCurriculum_inherits first.toMasteryDAG) (openCurriculum_inherits second.toMasteryDAG)
    firstSupported secondSupported ()
  apply Option.ext
  intro cost
  change (compile (toPortCandidate (Entrant := Unit) (machine limits) weights first.curriculum
      (fun _ => ()) ports)).call mastered tag method input = some cost ↔
    (compile (toPortCandidate (Entrant := Unit) (machine limits) weights second.curriculum
      (fun _ => ()) ports)).call mastered tag method input = some cost
  rw [exact_toPortCandidate_call, exact_toPortCandidate_call]
  simp only [curriculum, Licensed, firstIdeal, secondIdeal, true_and, available, charge]

private theorem study_inclusion {candidate baseline : Repertoire limits}
    (includes : ∀ program ∈ baseline.vertices, program ∈ candidate.vertices)
    {steps : List (StudyStep limits)} {mastered studied : MasteryState (Code limits)}
    {charge total : SkillCost}
    (supported : ∀ program, mastered program → program ∈ baseline.vertices)
    (studiedOld : Study SkillCost.orderedCost (ops weights ports baseline) steps mastered charge =
      some (studied, total)) :
    Study SkillCost.orderedCost (ops weights ports candidate) steps mastered charge =
      some (studied, total) ∧
      ∀ program, studied program → program ∈ baseline.vertices := by
  induction steps generalizing mastered charge with
  | nil =>
    cases studiedOld
    exact ⟨rfl, supported⟩
  | cons step rest ih =>
    rw [study_cons] at studiedOld ⊢
    cases learned : (ops weights ports baseline).learn mastered step with
    | none => simp [learned] at studiedOld
    | some result =>
      obtain ⟨next, cost⟩ := result
      rw [learned] at studiedOld
      obtain ⟨ready, rfl, rfl⟩ := (learn_eq_some_iff weights ports).mp learned
      obtain ⟨_, member, fresh, achievable⟩ := ready
      rw [(learn_eq_some_iff weights ports).mpr
        ⟨⟨fun p known => includes p (supported p known), includes _ member, fresh, achievable⟩, rfl, rfl⟩]
      exact ih (fun p known => known.elim (supported p) (fun eq => eq ▸ member)) studiedOld

private theorem passNode_inclusion {candidate baseline : Repertoire limits}
    (includes : ∀ program ∈ baseline.vertices, program ∈ candidate.vertices)
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan : Prescription (StudyStep limits) (fun _ => Method (Code limits)) demand}
    {mastered : MasteryState (Code limits)} {charge : SkillCost} {log : List (Sigma Input)}
    (supported : ∀ program, mastered program → program ∈ baseline.vertices)
    (pass : PassNode SkillCost.orderedCost (ops weights ports baseline) demand limit plan mastered charge log) :
    PassNode SkillCost.orderedCost (ops weights ports candidate) demand limit plan mastered charge log := by
  induction demand generalizing mastered charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, study, calls⟩ := pass
    obtain ⟨studiedNew, studiedSupported⟩ := study_inclusion weights ports includes supported study
    refine ⟨studied, total, studiedNew, fun task offered input => ?_⟩
    obtain ⟨stepCharge, called, check, children⟩ := calls task offered input
    refine ⟨stepCharge, ?_, check, fun branch available =>
      ih task offered branch available studiedSupported (children branch available)⟩
    change assessment weights ports candidate studied task _ input = some stepCharge
    rw [← assessment_eq_on_supported weights ports studiedSupported
      (fun program known => includes program (studiedSupported program known))]
    exact called

/-- Repertoire inclusion preserves every successful prescription on the old programs. -/
theorem dominates_of_inclusion {candidate baseline : Repertoire limits}
    (includes : ∀ program ∈ baseline.vertices, program ∈ candidate.vertices) :
    Dominates weights ports Continuation candidate baseline := by
  apply (dominates_iff_downward_limits weights ports).mpr
  intro demand limit _ pass observation occupied
  obtain ⟨plan, plays⟩ := pass observation occupied
  refine ⟨plan, fun entrant eq => ⟨?_, fun _ impossible => by cases impossible⟩⟩
  exact passNode_inclusion weights ports includes (fun _ known => known.elim) (plays entrant eq).1

/-- Presentations with the same members give the same operations. -/
theorem ops_eq_of_same_members {first second : Repertoire limits}
    (sameMembers : ∀ program, program ∈ first.vertices ↔ program ∈ second.vertices) :
    ops weights ports first = ops weights ports second := by
  classical
  have sameReady (mastered : MasteryState (Code limits)) (step : StudyStep limits) :
      StudyReady weights first mastered step ↔ StudyReady weights second mastered step := by
    simp only [StudyReady, sameMembers]
  have sameCall := congrArg (fun operations => operations.call)
    (compile_eq_of_shared_retrieval (machine limits) weights (openCurriculum_inherits first.toMasteryDAG)
      (openCurriculum_inherits second.toMasteryDAG) sameMembers (fun _ _ => Iff.rfl) (fun _ => ()) ports
      (fun (_ : Unit) (_ : Code limits) => False))
  simp only [ops, Ops.mk.injEq]
  exact ⟨trivial, funext fun mastered => funext fun step => propext (sameReady mastered step),
    funext fun mastered => funext fun step => by simp only [sameReady], sameCall⟩

/-- Equal membership precludes any separating gain. -/
theorem no_gain_of_same_members {candidate baseline : Repertoire limits}
    (sameMembers : ∀ program, program ∈ candidate.vertices ↔ program ∈ baseline.vertices) :
    ¬ HasGain weights ports Continuation candidate baseline := by
  rw [hasGain_iff_separating_limit]
  rintro ⟨demand, limit, _, pass, reject⟩
  apply reject
  unfold Passes at *
  rwa [ops_eq_of_same_members weights ports sameMembers] at pass

section Represented

private theorem assessment_eq_of_ports
    {OtherInput OtherOutput : Tag → Type}
    {otherTasks : ∀ tag, Task (OtherInput tag) (OtherOutput tag)}
    (otherPorts : ∀ tag, Port (otherTasks tag) (Board limits) (Board limits))
    (translate : ∀ tag, OtherInput tag → Input tag)
    (sameDisplay : ∀ tag input, (otherPorts tag).display input = (ports tag).display (translate tag input))
    (sameAcceptance : ∀ tag input submission,
      (otherTasks tag).accepts input ((otherPorts tag).readout submission) ↔
      (tasks tag).accepts (translate tag input) ((ports tag).readout submission))
    (repertoire : Repertoire limits) (state : MasteryState (Code limits))
    (tag : Tag) (method : Method (Code limits)) (input : OtherInput tag) :
    assessment weights otherPorts repertoire state tag method input =
      assessment weights ports repertoire state tag method (translate tag input) := by
  apply Option.ext
  intro charge
  simp only [assessment, exact_call, sameDisplay, sameAcceptance]
  rfl

variable
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- A repertoire passes a semantic demand when one prescription passes on all
valid boards for each offered task, under the limit on abstract histories. -/
def RepresentedPasses (repertoire : Repertoire limits) (demand : Demand Tag Continuation)
    (limit : Limit SkillCost Input demand) : Prop :=
  Pass SkillCost.orderedCost SkillCost.peakBound (view := id)
    (ops weights (fun tag => (representations tag).port) repertoire)
    (fun _ => True) demand (pullbackLimit (fun tag => (representations tag).abstractInput) limit) none

/-- A feasible represented footprint records one successful prescription's
charges on semantic histories, across all valid boards on which it is assessed. -/
def RepresentedFeasible (repertoire : Repertoire limits) (demand : Demand Tag Continuation)
    (footprint : At demand × List (Sigma Input) × SkillCost → Prop) : Prop :=
  ProjectedFootprints SkillCost.orderedCost SkillCost.peakBound (view := id)
    (fun tag => (representations tag).abstractInput)
    (ops weights (fun tag => (representations tag).port) repertoire)
    (fun _ => True) demand none footprint

/-- Passage means a feasible projected footprint lies within the semantic limit. -/
theorem representedPasses_iff_footprints {repertoire : Repertoire limits}
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand} :
    RepresentedPasses weights representations repertoire demand limit ↔
      Order.Passes (RepresentedFeasible weights representations repertoire demand)
        (fun check => limit check.1 check.2.1 check.2.2) :=
  pass_iff_projected_footprints SkillCost.orderedCost SkillCost.peakBound _ _

variable (baselineRepresentations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- A represented repertoire dominates another when every feasible baseline
footprint covers a feasible candidate footprint in its downward hull. -/
def RepresentedDominates (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  ∀ demand : Demand Tag Continuation,
    FootprintDominates (CheckLe SkillCost.orderedCost)
      (RepresentedFeasible weights representations candidate demand)
      (RepresentedFeasible weights baselineRepresentations baseline demand)

/-- A represented gain is a feasible candidate footprint whose downward hull
contains no feasible baseline footprint. -/
def RepresentedHasGain (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  ∃ demand : Demand Tag Continuation,
    FootprintHasGain (CheckLe SkillCost.orderedCost)
      (RepresentedFeasible weights representations candidate demand)
      (RepresentedFeasible weights baselineRepresentations baseline demand)

/-- Strict represented dominance is dominance with a gain. -/
def RepresentedStrictlyDominates (Continuation : Type) (candidate baseline : Repertoire limits) : Prop :=
  RepresentedDominates weights representations baselineRepresentations Continuation candidate baseline ∧
  RepresentedHasGain weights representations baselineRepresentations Continuation candidate baseline

/-- Represented footprint dominance is preservation of every downward semantic limit. -/
theorem representedDominates_iff_downward_limits {candidate baseline : Repertoire limits} :
    RepresentedDominates weights representations baselineRepresentations Continuation candidate baseline ↔
      ∀ (demand : Demand Tag Continuation) limit, Downward SkillCost.orderedCost limit →
        RepresentedPasses weights baselineRepresentations baseline demand limit →
        RepresentedPasses weights representations candidate demand limit := by
  unfold RepresentedDominates
  simp only [representedPasses_iff_footprints, footprint_dominance_iff]

/-- A represented gain exists exactly when a downward semantic limit separates the repertoires. -/
theorem representedHasGain_iff_separating_limit {candidate baseline : Repertoire limits} :
    RepresentedHasGain weights representations baselineRepresentations Continuation candidate baseline ↔
      ∃ demand : Demand Tag Continuation, ∃ limit, Downward SkillCost.orderedCost limit ∧
        RepresentedPasses weights representations candidate demand limit ∧
        ¬ RepresentedPasses weights baselineRepresentations baseline demand limit := by
  unfold RepresentedHasGain
  simp only [representedPasses_iff_footprints, footprint_gain_iff]

/-- Adding programs at a fixed representation preserves passage under every downward semantic limit. -/
theorem representedDominates_of_inclusion {candidate baseline : Repertoire limits}
    (includes : ∀ program ∈ baseline.vertices, program ∈ candidate.vertices) :
    RepresentedDominates weights representations representations Continuation candidate baseline := by
  apply (representedDominates_iff_downward_limits weights representations representations).mpr
  intro demand limit down
  have preserves := (dominates_iff_downward_limits (Continuation := Continuation) weights
    (fun tag => (representations tag).port)).mp
      (dominates_of_inclusion weights (fun tag => (representations tag).port) includes)
  exact preserves demand _ (fun position log {_ _} le => down position
    (abstractHistory (fun tag => (representations tag).abstractInput) log) le)

/-- Restricting the valid boards preserves semantic passage when their meanings
and the submission readout agree. -/
theorem representedPasses_of_restriction
    (includes : ∀ tag board, (representations tag).valid board → (baselineRepresentations tag).valid board)
    (sameInput : ∀ tag (board : (representations tag).ValidDisplay),
      (baselineRepresentations tag).abstractInput ⟨board.val, includes tag board.val board.property⟩ =
        (representations tag).abstractInput board)
    (sameReadout : ∀ tag board,
      (baselineRepresentations tag).abstractOutput board = (representations tag).abstractOutput board)
    {repertoire : Repertoire limits} {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    (passed : RepresentedPasses weights baselineRepresentations repertoire demand limit) :
    RepresentedPasses weights representations repertoire demand limit := by
  let embed tag (board : (representations tag).ValidDisplay) :
      (baselineRepresentations tag).ValidDisplay :=
    ⟨board.val, includes tag board.val board.property⟩
  have transported := pass_restrict_inputs SkillCost.orderedCost SkillCost.peakBound
    embed (ops weights (fun tag => (baselineRepresentations tag).port) repertoire)
    (ops weights (fun tag => (representations tag).port) repertoire) rfl
    (assessment_eq_of_ports weights (fun tag => (baselineRepresentations tag).port)
      (fun tag => (representations tag).port) embed (fun _ _ => rfl) (by
        intro tag input submission
        change (tasks tag).decoded.accepts ((representations tag).abstractInput input)
            ((representations tag).abstractOutput submission) ↔
          (tasks tag).decoded.accepts ((baselineRepresentations tag).abstractInput (embed tag input))
            ((baselineRepresentations tag).abstractOutput submission)
        rw [sameReadout, sameInput]) repertoire) passed
  rw [pullbackLimit_comp] at transported
  simpa only [RepresentedPasses, embed, sameInput] using transported

/-- A fixed port is equivalent to its valid-display representation when the
display is injective and both interfaces agree on acceptance. -/
theorem representedPasses_iff_fixed
    {SemanticOutput : Tag → Type} (semanticTasks : ∀ tag, Task (Input tag) (SemanticOutput tag))
    (injective : ∀ tag {first second}, (ports tag).display first = (ports tag).display second → first = second)
    (readout : ∀ tag, Board limits → Option (SemanticOutput tag))
    (sameAcceptance : ∀ tag input submission,
      (semanticTasks tag).decoded.accepts input (readout tag submission) ↔
        (tasks tag).accepts input ((ports tag).readout submission))
    {repertoire : Repertoire limits} {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand} :
    RepresentedPasses weights
      (fun tag => Representation.ofDisplay (semanticTasks tag) (ports tag).display (injective tag) (readout tag))
      repertoire demand limit ↔ Passes weights ports repertoire demand limit := by
  let canonical tag := Representation.ofDisplay (semanticTasks tag) (ports tag).display (injective tag) (readout tag)
  let encode tag (input : Input tag) : (canonical tag).ValidDisplay := Representation.encode input
  let decode tag (board : (canonical tag).ValidDisplay) : Input tag := (canonical tag).abstractInput board
  have decodeEncode (tag : Tag) (input : Input tag) : decode tag (encode tag input) = input :=
    Representation.abstractInput_encode input
  have encodeDecode (tag : Tag) (board : (canonical tag).ValidDisplay) : encode tag (decode tag board) = board :=
    Representation.encode_abstractInput board
  have calls := assessment_eq_of_ports weights ports (fun tag => (canonical tag).port) decode
    (fun tag board => (congrArg Subtype.val (encodeDecode tag board)).symm)
    (fun tag board submission => sameAcceptance tag (decode tag board) submission) repertoire
  constructor
  · intro passed
    have transported := pass_restrict_inputs SkillCost.orderedCost SkillCost.peakBound encode
      (ops weights (fun tag => (canonical tag).port) repertoire) (ops weights ports repertoire) rfl
      (fun state tag method input => by
        have call := calls state tag method (encode tag input)
        rw [decodeEncode] at call
        exact call.symm) passed
    have identity : (fun tag input => (canonical tag).abstractInput (encode tag input)) =
        (fun (_ : Tag) input => input) := by
      funext tag input
      exact decodeEncode tag input
    rw [pullbackLimit_comp, identity, pullbackLimit_id] at transported
    exact transported
  · intro passed
    exact pass_restrict_inputs SkillCost.orderedCost SkillCost.peakBound decode
      (ops weights ports repertoire) (ops weights (fun tag => (canonical tag).port) repertoire) rfl calls passed

/-- Agreement on passage for all demands and limits preserves the strict verdict. -/
theorem representedStrictlyDominates_iff_fixed {candidate baseline : Repertoire limits}
    (candidatePass : ∀ (demand : Demand Tag Continuation) limit,
      RepresentedPasses weights representations candidate demand limit ↔
        Passes weights ports candidate demand limit)
    (baselinePass : ∀ (demand : Demand Tag Continuation) limit,
      RepresentedPasses weights baselineRepresentations baseline demand limit ↔
        Passes weights ports baseline demand limit) :
    RepresentedStrictlyDominates weights representations baselineRepresentations Continuation candidate baseline ↔
      StrictlyDominates weights ports Continuation candidate baseline := by
  simp only [RepresentedStrictlyDominates, StrictlyDominates, representedDominates_iff_downward_limits,
    dominates_iff_downward_limits, representedHasGain_iff_separating_limit, hasGain_iff_separating_limit,
    candidatePass, baselinePass]

end Represented

end Repertoire

end Ink
