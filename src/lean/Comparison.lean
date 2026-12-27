import Order

/-! Compare observable offers on common demands and cost limits. -/

open Order

namespace Comparison

variable {Entrant Observation Tag Continuation Lesson State Charge Bound : Type} {Input Method : Tag → Type}

/-- An inductive test tree with offered tasks and continuations at each node. -/
inductive Demand (Tag Continuation : Type) where
  | node (tags : Tag → Prop)
      (live : ∃ task, tags task) (next : (task : Tag) → tags task → Continuation → Prop)
      (child : (task : Tag) → (taskOffered : tags task) → (branch : Continuation) → next task taskOffered branch → Demand Tag Continuation)

/-- A single task with no continuation. -/
def Demand.terminal (task : Tag) : Demand Tag Continuation :=
  .node (· = task) ⟨task, rfl⟩
    (fun _ _ _ => False)
    (fun _ _ _ impossible => impossible.elim)

/-- A terminal demand over an empty continuation type. -/
def Demand.leaf (task : Tag) : Demand Tag Empty := Demand.terminal task

/-- An intrinsic position in a demand tree. -/
inductive At : Demand Tag Continuation → Type where
  | root {demand : Demand Tag Continuation} : At demand
  | descend {tags live next child}
      (task : Tag) (taskOffered : tags task) (branch : Continuation) (branchOffered : next task taskOffered branch)
      (position : At (child task taskOffered branch branchOffered)) : At (.node tags live next child)

/-- Lessons, methods for offered tasks, and prescriptions for continuations. -/
def Prescription (Lesson : Type) (Method : Tag → Type) : Demand Tag Continuation → Type
  | .node tags _ next child =>
    List Lesson × ((task : Tag) → tags task → Method task) ×
      ((task : Tag) → (taskOffered : tags task) → (branch : Continuation) → (branchOffered : next task taskOffered branch) →
        Prescription Lesson Method (child task taskOffered branch branchOffered))

/-- A test predicate on a demand position, public input history, and cumulative charge. -/
abbrev Limit (Charge : Type) (Input : Tag → Type) (demand : Demand Tag Continuation) := At demand → List (Sigma Input) → Charge → Prop

/-- Smaller charges pass wherever a larger charge passes at the same position and log. -/
def Downward (cost : OrderedCost Charge) {demand : Demand Tag Continuation} (limit : Limit Charge Input demand) :=
  ∀ position log {charge smaller}, cost.le smaller charge →
    limit position log charge → limit position log smaller

/-- An admitted test has a populated cohort and a downward closed limit. -/
def Admitted (cost : OrderedCost Charge) (cohort : Entrant → Prop) (demand : Demand Tag Continuation)
    (limit : Limit Charge Input demand) : Prop :=
  (∃ entry, cohort entry) ∧ Downward cost limit

/-- Initialization, lesson transitions, and assessment calls with unchanged mastery. -/
structure Ops (Charge Entrant : Type) (Lesson State : Type) (Input Method : Tag → Type) where
  init : Entrant → State
  /-- Lessons offered at the current mastery state. -/
  front : State → Lesson → Prop
  learn : State → Lesson → Option (State × Charge)
  learn_front : ∀ current lesson nextState charge, learn current lesson = some (nextState, charge) → front current lesson
  /-- The charge of a successful assessment, with the mastery state read only. -/
  call : State → (task : Tag) → Method task → Input task → Option Charge

variable (cost : OrderedCost Charge) (peak : PeakBound cost Bound)
variable {view : Entrant → Observation} (ops : Ops Charge Entrant Lesson State Input Method)

/-- Execute lessons in order, failing when a lesson cannot be completed. -/
def Study (lessons : List Lesson) (current : State) (charge : Charge) : Option (State × Charge) :=
  lessons.foldlM (fun (accumulator : State × Charge) lesson => (ops.learn accumulator.1 lesson).map
    fun result => (result.1, cost.add accumulator.2 result.2)) (current, charge)

/-- A lesson transition whose charge fits the peak limit. -/
def StepBound (peakLimit : Bound) (current nextState : State) : Prop :=
  ∃ lesson charge, peak.fits charge peakLimit ∧
    ops.front current lesson ∧ ops.learn current lesson = some (nextState, charge)

/-- States reachable by a finite sequence of peak-feasible lessons. -/
def Reach (entry : Entrant) (bound : Bound) : State → Prop :=
  ReachFrom (StepBound cost peak ops bound) (ops.init entry)

/-- A peak-bounded invariant is equivalent to goodness on all reachable states. -/
theorem safeFrom_iff_reach {entry : Entrant} {bound : Bound} {good : State → Prop} :
    SafeFrom (StepBound cost peak ops bound) good (ops.init entry) ↔
      ∀ state, Reach cost peak ops entry bound state → good state :=
  safeFrom_iff_reachFrom

/-- A prescription completes every required call and continuation within the limit.
Checks range over each offered tag’s input type. An empty input type generates no checks. -/
def PassNode :
    (demand : Demand Tag Continuation) → Limit Charge Input demand →
      Prescription Lesson Method demand → State → Charge → List (Sigma Input) → Prop
  | .node _ _ _ child, limit, (lessons, methods, continuations), current, charge, log =>
    ∃ studiedState studyCharge,
      Study cost ops lessons current charge = some (studiedState, studyCharge) ∧
      ∀ task taskOffered input, ∃ stepCharge,
        ops.call studiedState task (methods task taskOffered) input = some stepCharge ∧
        let nextLog := log ++ [⟨task, input⟩]
        let total := cost.add studyCharge stepCharge
        limit .root nextLog total ∧ ∀ branch branchOffered,
          PassNode (child task taskOffered branch branchOffered) (fun position => limit (.descend task taskOffered branch branchOffered position))
            (continuations task taskOffered branch branchOffered) studiedState total nextLog

/-- The prescription uses this lesson somewhere in the demand tree. -/
def Uses (lesson : Lesson) : (demand : Demand Tag Continuation) → Prescription Lesson Method demand → Prop
  | .node _ _ _ child, (lessons, _, continuations) =>
    lesson ∈ lessons ∨ ∃ task taskOffered branch branchOffered, Uses lesson (child task taskOffered branch branchOffered) (continuations task taskOffered branch branchOffered)

/-- Every prescribed lesson offered here can be learned within the peak limit. -/
def ReadyAt (peakLimit : Bound) (demand : Demand Tag Continuation) (prescription : Prescription Lesson Method demand) (current : State) : Prop :=
  ∀ lesson, Uses lesson demand prescription → ops.front current lesson →
    ∃ nextState charge, ops.learn current lesson = some (nextState, charge) ∧ peak.fits charge peakLimit

/-- Every prescribed lesson offered at a reachable state can be learned within the peak limit. -/
def Ready (entry : Entrant) (peakLimit : Bound) (demand : Demand Tag Continuation) (prescription : Prescription Lesson Method demand) :=
  ∀ lesson current, Uses lesson demand prescription →
    Reach cost peak ops entry peakLimit current → ops.front current lesson →
    ∃ nextState charge, ops.learn current lesson = some (nextState, charge) ∧ peak.fits charge peakLimit

/-- Readiness is safety of the local lesson obligation under peak-feasible transitions. -/
theorem ready_iff_safeFrom {demand : Demand Tag Continuation} {entry peakLimit prescription} :
    Ready cost peak ops entry peakLimit demand prescription ↔
      SafeFrom (StepBound cost peak ops peakLimit)
        (ReadyAt cost peak ops peakLimit demand prescription) (ops.init entry) :=
  ⟨fun ready => (safeFrom_iff_reach cost peak ops).mpr (fun current reach v used => ready v current used reach),
    fun safe v current used reach => (safeFrom_iff_reach cost peak ops).mp safe current reach v used⟩

/-- At each occupied observation, one prescription succeeds for every learner
in the corresponding observation fibre and ensures readiness when a peak limit applies. -/
def Pass (cohort : Entrant → Prop) (demand : Demand Tag Continuation) (limit : Limit Charge Input demand) (peakLimit : Option Bound) :=
  ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) → ∃ prescription,
    Menu (fun entry : {entry // cohort entry} => view entry.val) (fun entry prescription =>
      PassNode cost ops demand
        (fun position log charge => limit position log charge ∧
          ∀ bound, peakLimit = some bound → peak.fits charge bound)
        prescription (ops.init entry.val) cost.zero [] ∧
      (∀ bound, peakLimit = some bound → Ready cost peak ops entry.val bound demand prescription))
      observation prescription

/-- Pass without a peak limit. -/
def Deliver (cohort : Entrant → Prop) (demand : Demand Tag Continuation) (limit : Limit Charge Input demand) :=
  Pass cost ⟨fun _ (_ : Empty) => True, fun _ _ => trivial⟩ (view := view) ops cohort demand limit none

/-- Relaxing the test limit preserves a successful play. -/
theorem passNode_mono {demand : Demand Tag Continuation} {limit targetLimit : Limit Charge Input demand}
    (relax : ∀ position log charge, limit position log charge → targetLimit position log charge)
    {prescription current charge log} (pass : PassNode cost ops demand limit prescription current charge log) :
    PassNode cost ops demand targetLimit prescription current charge log := by
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨studiedState, studyCharge, fold, calls⟩ := pass
    exact ⟨studiedState, studyCharge, fold, fun task taskOffered input => by
      obtain ⟨stepCharge, call, check, children⟩ := calls task taskOffered input
      exact ⟨stepCharge, call, relax _ _ _ check, fun branch branchOffered =>
        ih task taskOffered branch branchOffered
          (fun position => relax (.descend task taskOffered branch branchOffered position))
          (children branch branchOffered)⟩⟩

/-- Relaxing the test limit preserves passage by the same offers. -/
theorem pass_mono {demand : Demand Tag Continuation} {cohort peakLimit} {limit targetLimit : Limit Charge Input demand}
    (relax : ∀ position log charge, limit position log charge → targetLimit position log charge)
    (pass : Pass cost peak (view := view) ops cohort demand limit peakLimit) : Pass cost peak (view := view) ops cohort demand targetLimit peakLimit := by
  intro observation occupied
  obtain ⟨prescription, plays⟩ := pass observation occupied
  refine ⟨prescription, fun entry hx => ?_⟩
  obtain ⟨node, ready⟩ := plays entry hx
  exact ⟨passNode_mono cost ops (fun position log charge check => ⟨relax position log charge check.1, check.2⟩) node, ready⟩

/-- Passage is equivalent to passage in every occupied observation fiber. -/
theorem pass_iff_view_fibers {demand : Demand Tag Continuation} {cohort limit peakLimit} :
    Pass cost peak (view := view) ops cohort demand limit peakLimit ↔
    ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
      Pass cost peak (view := view) ops (fun entry => cohort entry ∧ view entry = observation) demand limit peakLimit := by
  constructor
  · intro hs x _ y ⟨entry, inCohort, hy⟩
    obtain ⟨prescription, plays⟩ := hs y ⟨entry, inCohort.1, hy⟩
    exact ⟨prescription, fun i hx => plays ⟨i.val, i.property.1⟩ hx⟩
  · intro hs x occupied
    obtain ⟨entry, inCohort, hx⟩ := occupied
    obtain ⟨prescription, plays⟩ := hs x ⟨entry, inCohort, hx⟩ x ⟨entry, ⟨inCohort, hx⟩, hx⟩
    exact ⟨prescription, fun i hi => plays ⟨i.val, i.property, hi⟩ hi⟩

/-- Studying an empty sequence returns the initial state and charge. -/
theorem study_nil {current : State} {charge : Charge} :
    Study cost ops [] current charge = some (current, charge) := rfl

/-- Study the first lesson and accumulate its charge before studying the tail. -/
theorem study_cons {lesson : Lesson} {lessons : List Lesson} {current : State} {charge : Charge} :
    Study cost ops (lesson :: lessons) current charge = (ops.learn current lesson).bind
      (fun (nextState, stepCharge) => Study cost ops lessons nextState (cost.add charge stepCharge)) := by
  cases learnEq : ops.learn current lesson <;> simp [Study, learnEq, List.foldlM_cons, bind]

private theorem study_append (lessons bs : List Lesson) :
    Study cost ops (lessons ++ bs) current charge = (Study cost ops lessons current charge).bind (fun (r, z) => Study cost ops bs r z) := by
  induction lessons generalizing current charge with
  | nil => rfl
  | cons a lessons ih =>
    simp only [List.cons_append, study_cons]
    cases h : ops.learn current a with
    | none => rfl
    | some out => exact ih

/-- Accumulated charge cannot decrease through successful study. -/
theorem study_le {lessons current charge studiedState studyCharge}
    (study : Study cost ops lessons current charge = some (studiedState, studyCharge)) : cost.le charge studyCharge := by
  induction lessons generalizing current charge with
  | nil => cases study; exact cost.le_refl _
  | cons lesson lessons ih =>
    rw [study_cons] at study
    cases learnEq : ops.learn current lesson with
    | none => simp [learnEq] at study
    | some out =>
      obtain ⟨nextState, stepCharge⟩ := out
      rw [learnEq] at study
      exact cost.le_trans (cost.le_add_left _ _) (ih study)

private theorem study_invariant {P : State → Prop} {within : Charge → Prop}
    (down : ∀ {x y}, cost.le x y → within y → within x)
    (step : ∀ {current a r stepCharge}, ops.learn current a = some (r, stepCharge) → within stepCharge → P current → P r)
    {lessons current charge r z} (h : Study cost ops lessons current charge = some (r, z)) (hz : within z) (hs : P current) : P r := by
  induction lessons generalizing current charge with
  | nil => cases h; exact hs
  | cons a lessons ih =>
    rw [study_cons] at h
    cases learnEq : ops.learn current a with
    | none => simp [learnEq] at h
    | some out =>
      obtain ⟨nextState, stepCharge⟩ := out
      rw [learnEq] at h
      exact ih h (step learnEq (down (cost.le_trans (cost.le_add_right _ _) (study_le cost ops h)) hz) hs)

private theorem study_reach {entry peakLimit lessons current charge r z} (h : Study cost ops lessons current charge = some (r, z))
    (hz : peak.fits z peakLimit) (hs : Reach cost peak ops entry peakLimit current) : Reach cost peak ops entry peakLimit r :=
  study_invariant cost ops (within := fun stepCharge => peak.fits stepCharge peakLimit) (fun le bound => peak.fits_le le bound)
    (fun h fit reached => .step reached ⟨_, _, fit, ops.learn_front _ _ _ _ h, h⟩) h hz hs

/-- A bounded node play reaches each prefix of its prescribed lesson block. -/
theorem passNode_reach (inputs : ∀ task, Nonempty (Input task)) {entry peakLimit tags live next} {child : ∀ task taskOffered branch, next task taskOffered branch → Demand Tag Continuation}
    {limit : Limit Charge Input (.node tags live next child)}
    (bound : ∀ position log charge, limit position log charge → peak.fits charge peakLimit)
    {prescription : Prescription Lesson Method (.node tags live next child)} {current charge log}
    (pass : PassNode cost ops (.node tags live next child) limit prescription current charge log)
    (initial : Reach cost peak ops entry peakLimit current) :
    ∃ studiedState studyCharge,
      Study cost ops prescription.1 current charge = some (studiedState, studyCharge) ∧
      Reach cost peak ops entry peakLimit studiedState ∧
      ∀ lessonPrefix lessonSuffix prefixState prefixCharge, prescription.1 = lessonPrefix ++ lessonSuffix →
        Study cost ops lessonPrefix current charge = some (prefixState, prefixCharge) →
          Reach cost peak ops entry peakLimit prefixState := by
  obtain ⟨studiedState, studyCharge, fold, calls⟩ := pass
  obtain ⟨task, taskOffered⟩ := live
  obtain ⟨input⟩ := inputs task
  obtain ⟨stepCharge, _, check, _⟩ := calls task taskOffered input
  have fits := peak.fits_le (cost.le_add_left _ _) (bound _ _ _ check)
  refine ⟨studiedState, studyCharge, fold, study_reach cost peak ops fold fits initial, ?_⟩
  intro lessonPrefix lessonSuffix prefixState prefixCharge split prefixFold
  rw [split, study_append, prefixFold] at fold
  exact study_reach cost peak ops prefixFold (peak.fits_le (study_le cost ops fold) fits) initial

/-- A state attained after a prefix of the lessons along a partial play. -/
inductive PlayPrefix :
    (demand : Demand Tag Continuation) → Prescription Lesson Method demand → State → Charge → State → Prop where
  | study {tags live next child}
      {prescription : Prescription Lesson Method (.node tags live next child)}
      {current charge prefixState prefixCharge lessonPrefix lessonSuffix} :
      prescription.1 = lessonPrefix ++ lessonSuffix →
      Study cost ops lessonPrefix current charge = some (prefixState, prefixCharge) →
      PlayPrefix (.node tags live next child) prescription current charge prefixState
  | descend {tags live next child}
      {prescription : Prescription Lesson Method (.node tags live next child)}
      {current charge studiedState studyCharge stepCharge task taskOffered input branch branchOffered targetState} :
      Study cost ops prescription.1 current charge = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some stepCharge →
      PlayPrefix (child task taskOffered branch branchOffered)
        (prescription.2.2 task taskOffered branch branchOffered) studiedState (cost.add studyCharge stepCharge) targetState →
      PlayPrefix (.node tags live next child) prescription current charge targetState

/-- Every state on a passing bounded play is reachable through peak-feasible lessons. -/
theorem playPrefix_reach (inputs : ∀ task, Nonempty (Input task)) {demand : Demand Tag Continuation} {entry peakLimit prescription current charge log reachedState}
    {limit : Limit Charge Input demand}
    (bound : ∀ position log charge, limit position log charge → peak.fits charge peakLimit)
    (pass : PassNode cost ops demand limit prescription current charge log)
    (initial : Reach cost peak ops entry peakLimit current)
    (play : PlayPrefix cost ops demand prescription current charge reachedState) :
    Reach cost peak ops entry peakLimit reachedState := by
  induction play generalizing log with
  | study split prefixFold =>
    obtain ⟨_, _, _, _, prefixes⟩ := passNode_reach cost peak ops inputs bound pass initial
    exact prefixes _ _ _ _ split prefixFold
  | descend fold call _ ih =>
    obtain ⟨studiedState, studyCharge, computed, continuations⟩ := pass
    rw [fold] at computed
    cases computed
    obtain ⟨stepCharge, called, check, children⟩ := continuations _ _ _
    rw [call] at called
    cases called
    have fits := peak.fits_le (cost.le_add_left _ _) (bound _ _ _ check)
    exact ih (fun _ _ _ check => bound _ _ _ check) (children _ _)
      (study_reach cost peak ops fold fits initial)

/-- Passing a peak-bounded test supplies reachable prefixes for every covered learner. -/
theorem pass_playPrefix_reach (inputs : ∀ task, Nonempty (Input task)) {demand : Demand Tag Continuation} {cohort limit peakLimit}
    (pass : Pass cost peak (view := view) ops cohort demand limit (some peakLimit)) :
    ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
      ∃ prescription,
      ∀ entry, cohort entry → view entry = observation →
        PassNode cost ops demand (fun position log charge => limit position log charge ∧ peak.fits charge peakLimit)
          prescription (ops.init entry) cost.zero [] ∧ Ready cost peak ops entry peakLimit demand prescription ∧
        ∀ reachedState,
          PlayPrefix cost ops demand prescription (ops.init entry) cost.zero reachedState →
          Reach cost peak ops entry peakLimit reachedState := by
  intro x occupied
  obtain ⟨prescription, plays⟩ := pass x occupied
  refine ⟨prescription, fun entry inCohort hx => ?_⟩
  obtain ⟨node, ready⟩ := plays ⟨entry, inCohort⟩ hx
  have node' := passNode_mono cost ops (targetLimit := fun h l charge => limit h l charge ∧ peak.fits charge peakLimit)
    (fun _ _ _ h => ⟨h.1, h.2 peakLimit rfl⟩) node
  exact ⟨node', ready peakLimit rfl, fun _ play =>
    playPrefix_reach cost peak ops inputs (fun _ _ _ h => h.2) node' .start play⟩

/-- With no successful lessons, every partial play stays in the initial state. -/
theorem empty_dag_baseline (empty : ∀ current lesson, ops.learn current lesson = none)
    {demand : Demand Tag Continuation} {prescription current charge reachedState}
    (play : PlayPrefix cost ops demand prescription current charge reachedState) :
    reachedState = current := by
  have unchanged {lessons current charge studiedState studyCharge}
      (fold : Study cost ops lessons current charge = some (studiedState, studyCharge)) : studiedState = current := by
    cases lessons with
    | nil => cases fold; rfl
    | cons => simp [study_cons, empty] at fold
  induction play with
  | study _ fold => exact unchanged fold
  | descend fold _ _ ih => exact ih.trans (unchanged fold)

section Transport

variable {SourceLesson TargetLesson SourceState TargetState : Type}
variable {sourceOps : Ops Charge Entrant SourceLesson SourceState Input Method} {TargetMethod : Tag → Type}

/-- A cumulative charge at an actual demonstration on the offer. -/
inductive CheckAt :
    (demand : Demand Tag Continuation) → Prescription Lesson Method demand → State → Charge → List (Sigma Input) →
      At demand → List (Sigma Input) → Charge → Prop where
  | here {tags live next child}
      {prescription : Prescription Lesson Method (.node tags live next child)}
      {current charge log studiedState studyCharge stepCharge task taskOffered input} :
      Study cost ops prescription.1 current charge = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some stepCharge →
      CheckAt (.node tags live next child) prescription current charge log
        .root (log ++ [⟨task, input⟩]) (cost.add studyCharge stepCharge)
  | later {tags live next child}
      {prescription : Prescription Lesson Method (.node tags live next child)}
      {current charge log studiedState studyCharge stepCharge task taskOffered input
        branch branchOffered childPosition checkLog total} :
      Study cost ops prescription.1 current charge = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some stepCharge →
      CheckAt (child task taskOffered branch branchOffered)
        (prescription.2.2 task taskOffered branch branchOffered)
        studiedState (cost.add studyCharge stepCharge) (log ++ [⟨task, input⟩]) childPosition checkLog total →
      CheckAt (.node tags live next child) prescription current charge log
        (.descend task taskOffered branch branchOffered childPosition) checkLog total

/-- A node passes exactly when it completes and all its actual checks meet the limit. -/
theorem passNode_iff_checks {demand : Demand Tag Continuation} {prescription current charge log} {limit : Limit Charge Input demand} :
    PassNode cost ops demand limit prescription current charge log ↔
    PassNode cost ops demand (fun _ _ _ => True) prescription current charge log ∧
      ∀ position checkLog total,
        CheckAt cost ops demand prescription current charge log position checkLog total → limit position checkLog total := by
  constructor
  · intro pass
    refine ⟨passNode_mono cost ops (fun _ _ _ _ => trivial) pass, fun _ _ _ check => ?_⟩
    induction check with
    | here fold call =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, call', check, _⟩ := calls _ _ _
      rw [call] at call'
      cases call'
      exact check
    | later fold call _ ih =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, call', _, children⟩ := calls _ _ _
      rw [call] at call'
      cases call'
      exact ih (children _ _)
  · rintro ⟨runs, check⟩
    induction demand generalizing current charge log with
    | node tags live next child ih =>
      obtain ⟨r, z, fold, calls⟩ := runs
      refine ⟨r, z, fold, fun task taskOffered input => ?_⟩
      obtain ⟨stepCharge, call, _, children⟩ := calls task taskOffered input
      exact ⟨stepCharge, call, check _ _ _ (.here fold call),
        fun c hc => ih task taskOffered c hc (children c hc)
          (fun _ _ _ next => check _ _ _ (.later fold call next))⟩

/-- Compare charges only at the same demand position and public input log. -/
def CheckLe {Pos Log : Type} (firstCheck secondCheck : Pos × Log × Charge) : Prop :=
  firstCheck.1 = secondCheck.1 ∧ firstCheck.2.1 = secondCheck.2.1 ∧ cost.le firstCheck.2.2 secondCheck.2.2

private theorem checkLe_refl {Position History : Type} (x : Position × History × Charge) : CheckLe cost x x :=
  ⟨rfl, rfl, cost.le_refl _⟩

private theorem checkLe_trans {Position History : Type} {x y z : Position × History × Charge}
    (xy : CheckLe cost x y) (yz : CheckLe cost y z) : CheckLe cost x z :=
  ⟨xy.1.trans yz.1, xy.2.1.trans yz.2.1, cost.le_trans xy.2.2 yz.2.2⟩

/-- Collect actual checks from offers that complete and meet peak and readiness obligations. -/
def FeasibleFootprints (cohort : Entrant → Prop) (demand : Demand Tag Continuation) (peakLimit : Option Bound)
    (footprint : At demand × List (Sigma Input) × Charge → Prop) : Prop :=
  ∃ plan : (observation : Observation) → (∃ entry, cohort entry ∧ view entry = observation) → Prescription Lesson Method demand,
    (∀ (entry : Entrant) (inCohort : cohort entry),
      let prescription := plan (view entry) ⟨entry, inCohort, rfl⟩
      PassNode cost ops demand (fun _ _ charge => ∀ bound, peakLimit = some bound → peak.fits charge bound)
          prescription (ops.init entry) cost.zero [] ∧
      (∀ bound, peakLimit = some bound → Ready cost peak ops entry bound demand prescription)) ∧
    ∀ check, footprint check ↔ ∃ (entry : Entrant) (inCohort : cohort entry),
      let prescription := plan (view entry) ⟨entry, inCohort, rfl⟩
      CheckAt cost ops demand prescription (ops.init entry) cost.zero []
        check.1 check.2.1 check.2.2

/-- Passage is inclusion of a feasible footprint in the test limit. -/
theorem pass_iff_passes_footprints {demand : Demand Tag Continuation} {cohort limit peakLimit} :
    Pass cost peak (view := view) ops cohort demand limit peakLimit ↔
      Passes (FeasibleFootprints cost peak (view := view) ops cohort demand peakLimit) (fun check => limit check.1 check.2.1 check.2.2) := by
  classical
  constructor
  · intro pass
    let plan x occupied := Classical.choose (pass x occupied)
    have plays (entry : Entrant) (inCohort : cohort entry) :=
      (Classical.choose_spec (pass (view entry) ⟨entry, inCohort, rfl⟩)) ⟨entry, inCohort⟩ rfl
    refine ⟨_, ⟨plan,
      fun entry inCohort => ⟨passNode_mono cost ops (fun _ _ _ h => h.2) (plays entry inCohort).1, (plays entry inCohort).2⟩,
      fun _ => Iff.rfl⟩, ?_⟩
    intro z hz
    obtain ⟨entry, inCohort, check⟩ := hz
    exact (((passNode_iff_checks cost ops).mp (plays entry inCohort).1).2 _ _ _ check).1
  · rintro ⟨F, ⟨plan, feasible, footprint⟩, within⟩ x occupied
    refine ⟨plan x occupied, ?_⟩
    rintro ⟨entry, inCohort⟩ hx
    change view entry = x at hx
    subst x
    obtain ⟨runs, ready⟩ := feasible entry inCohort
    obtain ⟨complete, peak⟩ := (passNode_iff_checks cost ops).mp runs
    exact ⟨(passNode_iff_checks cost ops).mpr ⟨complete, fun a l charge check =>
      ⟨within (a, l, charge) ((footprint (a, l, charge)).mpr ⟨entry, inCohort, check⟩), peak _ _ _ check⟩⟩, ready⟩

section InputAbstraction

variable {Concrete : Tag → Type}
  (abstractInput : ∀ task, Concrete task → Input task)

/-- A concrete history determines its public semantic input history. -/
def abstractHistory (log : List (Sigma Concrete)) : List (Sigma Input) :=
  log.map (fun entry => ⟨entry.1, abstractInput entry.1 entry.2⟩)

/-- Apply a semantic limit to a concrete history after abstracting its inputs. -/
def pullbackLimit {demand : Demand Tag Continuation} (limit : Limit Charge Input demand) :
    Limit Charge Concrete demand :=
  fun position log charge => limit position (abstractHistory abstractInput log) charge

/-- Successive abstractions on histories compose pointwise. -/
theorem pullbackLimit_comp {Intermediate : Tag → Type} {demand : Demand Tag Continuation}
    (first : ∀ task, Concrete task → Intermediate task)
    (second : ∀ task, Intermediate task → Input task) (limit : Limit Charge Input demand) :
    pullbackLimit first (pullbackLimit second limit) =
      pullbackLimit (fun task input => second task (first task input)) limit := by
  funext position log charge
  simp only [pullbackLimit, abstractHistory, List.map_map, Function.comp_def]

/-- Abstracting each input by the identity leaves the limit unchanged. -/
theorem pullbackLimit_id {demand : Demand Tag Continuation} (limit : Limit Charge Input demand) :
    pullbackLimit (fun _ input => input) limit = limit := by
  funext position log charge
  have history : abstractHistory (Input := Input) (fun _ input => input) log = log := by
    induction log with
    | nil => rfl
    | cons entry log ih => simp only [abstractHistory, List.map_cons] at ih ⊢; rw [ih]
  simp only [pullbackLimit, history]

/-- A projected footprint contains all actual checks, with each history abstracted.
Different concrete histories over the same semantic inputs can contribute different charges. -/
def ProjectedFootprints (operations : Ops Charge Entrant Lesson State Concrete Method)
    (cohort : Entrant → Prop) (demand : Demand Tag Continuation) (peakLimit : Option Bound)
    (footprint : At demand × List (Sigma Input) × Charge → Prop) : Prop :=
  ∃ concrete, FeasibleFootprints cost peak (view := view) operations cohort demand peakLimit concrete ∧
    ∀ position log charge, footprint (position, log, charge) ↔
      ∃ history, concrete (position, history, charge) ∧ abstractHistory abstractInput history = log

/-- Passing the pulled-back limit is exactly inclusion of a projected footprint. -/
theorem pass_iff_projected_footprints (operations : Ops Charge Entrant Lesson State Concrete Method)
    {cohort : Entrant → Prop} {demand : Demand Tag Continuation} {peakLimit : Option Bound}
    {limit : Limit Charge Input demand} :
    Pass cost peak (view := view) operations cohort demand (pullbackLimit abstractInput limit) peakLimit ↔
      Passes (ProjectedFootprints cost peak (view := view) abstractInput operations cohort demand peakLimit)
        (fun check => limit check.1 check.2.1 check.2.2) := by
  rw [pass_iff_passes_footprints]
  constructor
  · rintro ⟨concrete, feasible, within⟩
    exact ⟨fun check => ∃ history, concrete (check.1, history, check.2.2) ∧
      abstractHistory abstractInput history = check.2.1, ⟨concrete, feasible, fun _ _ _ => Iff.rfl⟩,
      fun ⟨position, log, charge⟩ ⟨history, checked, eq⟩ => by
        change limit position log charge
        change abstractHistory abstractInput history = log at eq
        exact eq ▸ within (position, history, charge) checked⟩
  · rintro ⟨footprint, ⟨concrete, feasible, projected⟩, within⟩
    exact ⟨concrete, feasible, fun ⟨position, history, charge⟩ checked =>
      within (position, abstractHistory abstractInput history, charge) ((projected _ _ _).mpr ⟨history, checked, rfl⟩)⟩

/-- Change the inputs to assessment while retaining the study operations. -/
def Ops.withInputs (operations : Ops Charge Entrant Lesson State Input Method)
    (assess : State → (task : Tag) → Method task → Concrete task → Option Charge) :
    Ops Charge Entrant Lesson State Concrete Method :=
  ⟨operations.init, operations.front, operations.learn, operations.learn_front, assess⟩

/-- Restrict assessment along an input map, checking limits on the mapped histories. -/
theorem pass_restrict_inputs (operations : Ops Charge Entrant Lesson State Input Method)
    (restricted : Ops Charge Entrant Lesson State Concrete Method)
    (sameStudy : restricted = operations.withInputs restricted.call)
    (sameCalls : ∀ state task method input,
      restricted.call state task method input = operations.call state task method (abstractInput task input))
    {cohort : Entrant → Prop} {demand : Demand Tag Continuation} {peakLimit : Option Bound}
    {limit : Limit Charge Input demand}
    (pass : Pass cost peak (view := view) operations cohort demand limit peakLimit) :
    Pass cost peak (view := view) restricted cohort demand (pullbackLimit abstractInput limit) peakLimit := by
  have node {current charge} {log : List (Sigma Concrete)}
      {plan : Prescription Lesson Method demand} :
      ∀ (test : Limit Charge Input demand),
      PassNode cost operations demand test plan current charge (abstractHistory abstractInput log) →
      PassNode cost restricted demand (pullbackLimit abstractInput test) plan current charge log := by
    clear pass limit
    induction demand generalizing current charge log with
    | node tags live next child ih =>
      intro test passed
      obtain ⟨studied, total, study, calls⟩ := passed
      refine ⟨studied, total, ?_, fun task offered input => ?_⟩
      · rw [sameStudy]
        exact study
      · obtain ⟨stepCharge, call, check, continuations⟩ := calls task offered (abstractInput task input)
        refine ⟨stepCharge, (sameCalls _ _ _ _).trans call, ?_, fun branch available => ?_⟩
        · simpa only [pullbackLimit, abstractHistory, List.map_append, List.map_cons, List.map_nil] using check
        · apply ih task offered branch available
          simpa only [abstractHistory, List.map_append, List.map_cons, List.map_nil] using continuations branch available
  intro observation occupied
  obtain ⟨plan, plays⟩ := pass observation occupied
  refine ⟨plan, fun entrant viewed => ?_⟩
  obtain ⟨checks, ready⟩ := plays entrant viewed
  have sameInit : restricted.init = operations.init := by rw [sameStudy]; rfl
  rw [sameInit]
  exact ⟨node (log := []) _ checks, fun bound eq => by
    rw [sameStudy]
    exact ready bound eq⟩

end InputAbstraction

private theorem downward_lower {demand : Demand Tag Continuation} {limit : Limit Charge Input demand} :
    Downward cost limit ↔ Lower (CheckLe cost) (fun (z : At demand × List (Sigma Input) × Charge) => limit z.1 z.2.1 z.2.2) := by
  constructor
  · intro down
    rintro ⟨a, l, charge⟩ ⟨a', l', k'⟩ ⟨eq, eq', le⟩ checked
    cases eq
    cases eq'
    exact down _ _ le checked
  · intro lower a l charge k' le checked
    exact lower (a, l, k') (a, l, charge) ⟨rfl, rfl, le⟩ checked

/-- Inclusion on downward limits is equivalent to matching each baseline footprint inside its hull. -/
theorem footprint_dominance_iff {demand : Demand Tag Continuation}
    {baseline candidate : (At demand × List (Sigma Input) × Charge → Prop) → Prop} :
    (∀ limit : Limit Charge Input demand, Downward cost limit →
      Passes baseline (fun check => limit check.1 check.2.1 check.2.2) →
      Passes candidate (fun check => limit check.1 check.2.1 check.2.2)) ↔
    FootprintDominates (CheckLe cost) candidate baseline := by
  rw [← exactOrder (CheckLe cost) (checkLe_refl cost) (fun xy yz => checkLe_trans cost xy yz)]
  exact ⟨fun preserve limit lower => preserve (fun a l charge => limit (a, l, charge))
    ((downward_lower cost).mpr lower),
    fun preserve limit down => preserve _ ((downward_lower cost).mp down)⟩

/-- A downward limit separates the classes exactly when a candidate hull contains no baseline footprint. -/
theorem footprint_gain_iff {demand : Demand Tag Continuation}
    {baseline candidate : (At demand × List (Sigma Input) × Charge → Prop) → Prop} :
    (∃ limit : Limit Charge Input demand, Downward cost limit ∧
      Passes candidate (fun check => limit check.1 check.2.1 check.2.2) ∧
      ¬ Passes baseline (fun check => limit check.1 check.2.1 check.2.2)) ↔
    FootprintHasGain (CheckLe cost) candidate baseline := by
  rw [← strictOrder (CheckLe cost) (checkLe_refl cost) (fun xy yz => checkLe_trans cost xy yz)]
  exact ⟨fun ⟨limit, down, pass, rejects⟩ => ⟨fun check => limit check.1 check.2.1 check.2.2,
    (downward_lower cost).mp down, pass, rejects⟩,
    fun ⟨limit, lower, pass, rejects⟩ => ⟨fun a l charge => limit (a, l, charge),
      (downward_lower cost).mpr lower, pass, rejects⟩⟩

section FootprintOrder

variable {targetOps : Ops Charge Entrant TargetLesson TargetState Input TargetMethod}

/-- Downward inclusion is equivalent to matching every baseline footprint inside its hull. -/
theorem dominates_downward_iff {demand : Demand Tag Continuation} {cohort peakLimit} :
    (∀ limit, Downward cost limit → Pass cost peak (view := view) sourceOps cohort demand limit peakLimit → Pass cost peak (view := view) targetOps cohort demand limit peakLimit) ↔
      ∀ baselineFootprint, FeasibleFootprints cost peak (view := view) sourceOps cohort demand peakLimit baselineFootprint →
        ∃ candidateFootprint, FeasibleFootprints cost peak (view := view) targetOps cohort demand peakLimit candidateFootprint ∧ Includes (Hull (CheckLe cost) baselineFootprint) candidateFootprint := by
  simp only [pass_iff_passes_footprints]
  exact footprint_dominance_iff cost

/-- A separating downward limit exists exactly when a candidate hull covers no baseline footprint. -/
theorem strict_downward_iff {demand : Demand Tag Continuation} {cohort peakLimit} :
    (∃ limit, Downward cost limit ∧ Pass cost peak (view := view) targetOps cohort demand limit peakLimit ∧ ¬ Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) ↔
      ∃ candidateFootprint, FeasibleFootprints cost peak (view := view) targetOps cohort demand peakLimit candidateFootprint ∧
        ¬ ∃ baselineFootprint, FeasibleFootprints cost peak (view := view) sourceOps cohort demand peakLimit baselineFootprint ∧ Includes (Hull (CheckLe cost) candidateFootprint) baselineFootprint := by
  simp only [pass_iff_passes_footprints]
  exact footprint_gain_iff cost

end FootprintOrder

section Heterogeneous

variable {targetOps : Ops Charge Entrant TargetLesson TargetState Input TargetMethod}

private theorem pass_of_offers {demand : Demand Tag Continuation} {cohort limit peakLimit}
    (transport : ∀ x, (∃ entry, cohort entry ∧ view entry = x) →
      ∀ prescription,
      (∀ entry, cohort entry → view entry = x →
        PassNode cost sourceOps demand (fun h l charge => limit h l charge ∧ ∀ a, peakLimit = some a → peak.fits charge a)
          prescription (sourceOps.init entry) cost.zero [] ∧
        (∀ a, peakLimit = some a → Ready cost peak sourceOps entry a demand prescription)) →
      ∃ targetPlan, ∀ entry, cohort entry → view entry = x →
        PassNode cost targetOps demand (fun h l charge => limit h l charge ∧ ∀ a, peakLimit = some a → peak.fits charge a)
          targetPlan (targetOps.init entry) cost.zero [] ∧
        (∀ a, peakLimit = some a → Ready cost peak targetOps entry a demand targetPlan))
    (pass : Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) : Pass cost peak (view := view) targetOps cohort demand limit peakLimit := by
  intro x occupied
  obtain ⟨prescription, plays⟩ := pass x occupied
  obtain ⟨targetPlan, plays'⟩ := transport x occupied prescription (fun entry inCohort hx => plays ⟨entry, inCohort⟩ hx)
  exact ⟨targetPlan, fun entry hx => plays' entry.val entry.property hx⟩

/-- A transport matches checks at the same demand position and public input log. -/
def Transport (sourceOps : Ops Charge Entrant SourceLesson SourceState Input Method) (targetOps : Ops Charge Entrant TargetLesson TargetState Input TargetMethod)
    (cohort : Entrant → Prop) (demand : Demand Tag Continuation) (limit : Limit Charge Input demand) (peakLimit : Option Bound)
    (safety : Entrant → Bound → Prescription TargetLesson TargetMethod demand → Prop) : Prop :=
  ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
    ∀ sourcePlan,
      (∀ entry, cohort entry → view entry = observation →
        PassNode cost sourceOps demand
          (fun position log charge => limit position log charge ∧ ∀ bound, peakLimit = some bound → peak.fits charge bound)
          sourcePlan (sourceOps.init entry) cost.zero [] ∧
        (∀ bound, peakLimit = some bound → Ready cost peak sourceOps entry bound demand sourcePlan)) →
      ∃ targetPlan, ∀ entry, cohort entry → view entry = observation →
        PassNode cost targetOps demand (fun _ _ _ => True) targetPlan
          (targetOps.init entry) cost.zero [] ∧
        (∀ position log targetCharge,
          CheckAt cost targetOps demand
            targetPlan (targetOps.init entry) cost.zero [] position log targetCharge →
          ∃ sourceCharge, CheckAt cost sourceOps demand
            sourcePlan (sourceOps.init entry) cost.zero [] position log sourceCharge ∧ cost.le targetCharge sourceCharge) ∧
        (∀ bound, peakLimit = some bound → safety entry bound targetPlan)

/-- Matched checks and readiness transport passage to the target offers. -/
theorem pass_transport {demand : Demand Tag Continuation} {cohort peakLimit} {limit : Limit Charge Input demand}
    (down : Downward cost limit)
    (offers : Transport cost peak (view := view) sourceOps targetOps cohort demand limit peakLimit
      (fun entry bound prescription => Ready cost peak targetOps entry bound demand prescription))
    (pass : Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) : Pass cost peak (view := view) targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (view := view) (targetOps := targetOps) _ pass
  intro x occupied prescription plays
  obtain ⟨targetPlan, matched⟩ := offers x occupied prescription plays
  refine ⟨targetPlan, fun entry inCohort hx => ?_⟩
  obtain ⟨runs, charges, ready⟩ := matched entry inCohort hx
  have checks := ((passNode_iff_checks cost sourceOps).mp (plays entry inCohort hx).1).2
  refine ⟨(passNode_iff_checks cost targetOps).mpr ⟨runs, fun h l k' ck => ?_⟩, ready⟩
  obtain ⟨charge, ck', le⟩ := charges h l k' ck
  obtain ⟨limit, fits⟩ := checks h l charge ck'
  exact ⟨down h l le limit, fun a eq => peak.fits_le le (fits a eq)⟩

/-- An inductive safety invariant supplies target readiness for transport. -/
theorem pass_transport_safe {demand : Demand Tag Continuation} {cohort peakLimit} {limit : Limit Charge Input demand}
    (down : Downward cost limit)
    (offers : Transport cost peak (view := view) sourceOps targetOps cohort demand limit peakLimit (fun entry bound prescription =>
      SafeFrom (StepBound cost peak targetOps bound) (ReadyAt cost peak targetOps bound demand prescription) (targetOps.init entry)))
    (pass : Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) : Pass cost peak (view := view) targetOps cohort demand limit peakLimit := by
  apply pass_transport cost peak (view := view) down ?_ pass
  intro x occupied prescription plays
  obtain ⟨targetPlan, matched⟩ := offers x occupied prescription plays
  refine ⟨targetPlan, fun entry inCohort hx => ?_⟩
  obtain ⟨runs, checks, safe⟩ := matched entry inCohort hx
  exact ⟨runs, checks, fun a eq => (ready_iff_safeFrom cost peak targetOps).mpr (safe a eq)⟩

/-- Translate each lesson into a fixed block and each method into a target method. -/
def Prescription.map (lessonBlock : SourceLesson → List TargetLesson) (method : ∀ task, Method task → TargetMethod task) :
    (demand : Demand Tag Continuation) → Prescription SourceLesson Method demand → Prescription TargetLesson TargetMethod demand
  | .node _ _ _ child, (lessons, methods, next) =>
    (lessons.flatMap lessonBlock, fun task taskOffered => method task (methods task taskOffered),
      fun task taskOffered c hc => map lessonBlock method (child task taskOffered c hc) (next task taskOffered c hc))

/-- Translate lessons while retaining every chosen method. -/
abbrev Prescription.mapLessons (lessonBlock : SourceLesson → List TargetLesson) :=
  Prescription.map (Method := Method) (Continuation := Continuation) lessonBlock (fun _ => id)

/-- Replacing each lesson with its singleton sequence leaves the prescription unchanged. -/
theorem mapLessons_singleton (demand : Demand Tag Continuation) (prescription : Prescription Lesson Method demand) :
    Prescription.mapLessons (fun lesson => [lesson]) demand prescription = prescription := by
  induction demand with
  | node tags live next child ih =>
    obtain ⟨lessons, f, next⟩ := prescription
    simp [Prescription.mapLessons, Prescription.map, ih]; rfl

private theorem study_simulate {chargeRel : Charge → Charge → Prop} {within : Charge → Prop} {R : SourceState → TargetState → Prop} {f : SourceLesson → List TargetLesson}
    (down : ∀ {x y}, cost.le x y → within y → within x)
    (step : ∀ {current nextState a r stepCharge charge z}, R current nextState → sourceOps.learn current a = some (r, stepCharge) →
      within stepCharge → chargeRel z charge → ∃ r' z', Study cost targetOps (f a) nextState z = some (r', z') ∧
        R r r' ∧ chargeRel z' (cost.add charge stepCharge))
    {lessons current nextState charge z r stepCharge} (related : R current nextState) (relatedCharge : chargeRel z charge)
    (fold : Study cost sourceOps lessons current charge = some (r, stepCharge)) (bound : within stepCharge) :
    ∃ r' u', Study cost targetOps (lessons.flatMap f) nextState z = some (r', u') ∧ R r r' ∧ chargeRel u' stepCharge := by
  induction lessons generalizing current nextState charge z with
  | nil => cases fold; exact ⟨_, _, rfl, related, relatedCharge⟩
  | cons a lessons ih =>
    rw [study_cons] at fold
    cases learn : sourceOps.learn current a with
    | none => simp [learn] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [learn] at fold
      have fit := down (cost.le_trans (cost.le_add_right _ _) (study_le cost sourceOps fold)) bound
      obtain ⟨r₂, z₂, block, rel, le⟩ := step related learn fit relatedCharge
      obtain ⟨r', u', tail, rel', le'⟩ := ih rel le fold
      exact ⟨r', u', by rw [List.flatMap_cons, study_append, block]; exact tail, rel', le'⟩

/-- A lesson may be replaced by a fixed block. Calls preserve the public log
and examiner branches. Only source transitions within the check bound are needed. -/
private theorem passNode_simulate (inputs : ∀ task, Nonempty (Input task))
    {chargeRel : Charge → Charge → Prop} {within : Charge → Prop} {R : SourceState → TargetState → Prop} {f : SourceLesson → List TargetLesson}
    (methodMap : ∀ task, Method task → TargetMethod task)
    {demand : Demand Tag Continuation} {limit targetLimit : Limit Charge Input demand}
    (down : ∀ {x y}, cost.le x y → within y → within x)
    (checks : ∀ h l charge, limit h l charge → within charge)
    (limits : ∀ h l {charge k'}, chargeRel k' charge → limit h l charge → targetLimit h l k')
    (add : ∀ {x y z w}, chargeRel x y → chargeRel z w → chargeRel (cost.add x z) (cost.add y w))
    (learn : ∀ {current nextState a r stepCharge charge z}, R current nextState → sourceOps.learn current a = some (r, stepCharge) →
      within stepCharge → chargeRel z charge → ∃ r' z', Study cost targetOps (f a) nextState z = some (r', z') ∧
        R r r' ∧ chargeRel z' (cost.add charge stepCharge))
    (call : ∀ {current nextState task method i stepCharge}, R current nextState → sourceOps.call current task method i = some stepCharge →
      within stepCharge → ∃ targetCharge, targetOps.call nextState task (methodMap task method) i = some targetCharge ∧ chargeRel targetCharge stepCharge)
    {prescription current nextState charge k' log} (related : R current nextState) (relatedCharge : chargeRel k' charge)
    (pass : PassNode cost sourceOps demand limit prescription current charge log) :
    PassNode cost targetOps demand targetLimit (Prescription.map f methodMap demand prescription) nextState k' log := by
  induction demand generalizing current nextState charge k' log with
  | node tags live next child ih =>
    obtain ⟨r, z, fold, calls⟩ := pass
    obtain ⟨task, taskOffered⟩ := live
    obtain ⟨input⟩ := inputs task
    obtain ⟨stepCharge, _, check, _⟩ := calls task taskOffered input
    obtain ⟨r', z', fold', rel, le⟩ := study_simulate cost down learn related
      relatedCharge fold (down (cost.le_add_left z stepCharge) (checks _ _ _ check))
    refine ⟨r', z', fold', fun task taskOffered x => ?_⟩
    obtain ⟨u₁, run, check, children⟩ := calls task taskOffered x
    obtain ⟨u₂, run', le'⟩ :=
      call rel run (down (cost.le_add_right z u₁) (checks _ _ _ check))
    have total := add le le'
    exact ⟨u₂, run', limits _ _ total check, fun branch hb => ih task taskOffered branch hb (fun a => checks (.descend task taskOffered branch hb a))
      (fun a => limits (.descend task taskOffered branch hb a))
      rel total (children branch hb)⟩

/-- Replace lessons by fixed blocks and carry each public offer across.
Charge comparisons must preserve limits and the peak bound. -/
theorem pass_transport_blocks (inputs : ∀ task, Nonempty (Input task))
    (methodMap : ∀ task, Method task → TargetMethod task)
    {demand : Demand Tag Continuation} {cohort peakLimit} {limit : Limit Charge Input demand} {within : Charge → Prop} {chargeRel : Charge → Charge → Prop}
    {relatedStates : SourceState → TargetState → Prop} {lessonBlock : SourceLesson → List TargetLesson}
    (downward : ∀ {smaller larger}, cost.le smaller larger → within larger → within smaller)
    (checks : ∀ position log charge, limit position log charge → (∀ bound, peakLimit = some bound → peak.fits charge bound) → within charge)
    (limits : ∀ position log {charge smaller}, chargeRel smaller charge →
      (limit position log charge ∧ ∀ bound, peakLimit = some bound → peak.fits charge bound) →
      (limit position log smaller ∧ ∀ bound, peakLimit = some bound → peak.fits smaller bound))
    (add : ∀ {targetTotal sourceTotal targetStep sourceStep},
      chargeRel targetTotal sourceTotal → chargeRel targetStep sourceStep →
      chargeRel (cost.add targetTotal targetStep) (cost.add sourceTotal sourceStep))
    (learn : ∀ {sourceState targetState lesson sourceSuccessor stepCharge charge targetCharge}, relatedStates sourceState targetState →
      sourceOps.learn sourceState lesson = some (sourceSuccessor, stepCharge) →
      within stepCharge → chargeRel targetCharge charge →
      ∃ targetSuccessor targetTotal, Study cost targetOps (lessonBlock lesson) targetState targetCharge = some (targetSuccessor, targetTotal) ∧
        relatedStates sourceSuccessor targetSuccessor ∧ chargeRel targetTotal (cost.add charge stepCharge))
    (call : ∀ {sourceState targetState task method input stepCharge}, relatedStates sourceState targetState →
      sourceOps.call sourceState task method input = some stepCharge →
      within stepCharge →
      ∃ targetStepCharge, targetOps.call targetState task (methodMap task method) input = some targetStepCharge ∧
        chargeRel targetStepCharge stepCharge)
    (initial : ∀ entry, cohort entry → relatedStates (sourceOps.init entry) (targetOps.init entry))
    (zero : chargeRel cost.zero cost.zero)
    (offers : ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) → ∀ prescription,
      (∀ entry, cohort entry → view entry = observation →
        PassNode cost sourceOps demand (fun position log charge => limit position log charge ∧ ∀ bound, peakLimit = some bound → peak.fits charge bound)
          prescription (sourceOps.init entry) cost.zero [] ∧
        (∀ bound, peakLimit = some bound → Ready cost peak sourceOps entry bound demand prescription)) →
      ∀ entry, cohort entry → view entry = observation → ∀ bound, peakLimit = some bound →
        SafeFrom (StepBound cost peak targetOps bound)
          (ReadyAt cost peak targetOps bound demand (Prescription.map lessonBlock methodMap demand prescription))
          (targetOps.init entry))
    (pass : Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) : Pass cost peak (view := view) targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (view := view) (targetOps := targetOps) _ pass
  intro observation occupied prescription plays
  have ready := offers observation occupied prescription plays
  refine ⟨_, fun entry inCohort hx =>
    ⟨?_, fun peakCap eq => (ready_iff_safeFrom cost peak targetOps).mpr (ready entry inCohort hx peakCap eq)⟩⟩
  exact passNode_simulate cost inputs methodMap downward (fun position log charge accepted => checks position log charge accepted.1 accepted.2)
    limits add learn call (initial entry inCohort) zero (plays entry inCohort hx).1

end Heterogeneous

/-- A lesson bijection determines usage by inverse image. -/
theorem uses_map (lessonMap : SourceLesson → TargetLesson) (inverseLesson : TargetLesson → SourceLesson)
    (left : ∀ lesson, inverseLesson (lessonMap lesson) = lesson)
    (right : ∀ lesson, lessonMap (inverseLesson lesson) = lesson) (methodMap : ∀ task, Method task → TargetMethod task)
    (targetLesson : TargetLesson) (demand : Demand Tag Continuation) (prescription : Prescription SourceLesson Method demand) :
    Uses targetLesson demand (Prescription.map (fun lesson => [lessonMap lesson]) methodMap demand prescription) ↔
      Uses (inverseLesson targetLesson) demand prescription := by
  induction demand with
  | node tags live next child ih =>
    obtain ⟨lessons, methods, next⟩ := prescription
    have mem : targetLesson ∈ lessons.flatMap (fun lesson => [lessonMap lesson]) ↔ inverseLesson targetLesson ∈ lessons := by
      simp only [List.mem_flatMap, List.mem_singleton]
      exact ⟨fun ⟨lesson, member, eq⟩ => by rw [eq, left]; exact member,
        fun member => ⟨inverseLesson targetLesson, member, (right targetLesson).symm⟩⟩
    simp only [Prescription.map, Uses, mem, ih]

variable {targetOps : Ops Charge Entrant TargetLesson TargetState Input TargetMethod}

/-- Bijections on lessons, states, and methods preserve the complete offer semantics. -/
structure Renaming (sourceOps : Ops Charge Entrant SourceLesson SourceState Input Method) (targetOps : Ops Charge Entrant TargetLesson TargetState Input TargetMethod) where
  vertex : SourceLesson → TargetLesson
  unvertex : TargetLesson → SourceLesson
  vertex_left : ∀ lesson, unvertex (vertex lesson) = lesson
  vertex_right : ∀ lesson, vertex (unvertex lesson) = lesson
  state : SourceState → TargetState
  unstate : TargetState → SourceState
  state_left : ∀ current, unstate (state current) = current
  state_right : ∀ current, state (unstate current) = current
  method : ∀ task, Method task → TargetMethod task
  unmethod : ∀ task, TargetMethod task → Method task
  method_left : ∀ task chosen, unmethod task (method task chosen) = chosen
  method_right : ∀ task chosen, method task (unmethod task chosen) = chosen
  init : ∀ entry, targetOps.init entry = state (sourceOps.init entry)
  front : ∀ current lesson, targetOps.front (state current) (vertex lesson) ↔ sourceOps.front current lesson
  learn : ∀ current lesson, targetOps.learn (state current) (vertex lesson) =
    (sourceOps.learn current lesson).map (fun (nextState, charge) => (state nextState, charge))
  call : ∀ current task chosen input, targetOps.call (state current) task (method task chosen) input =
    sourceOps.call current task chosen input

private def Renaming.reverse (r : Renaming sourceOps targetOps) : Renaming targetOps sourceOps where
  vertex := r.unvertex
  unvertex := r.vertex
  vertex_left := r.vertex_right
  vertex_right := r.vertex_left
  state := r.unstate
  unstate := r.state
  state_left := r.state_right
  state_right := r.state_left
  method := r.unmethod
  unmethod := r.method
  method_left := r.method_right
  method_right := r.method_left
  init entry := by rw [r.init, r.state_left]
  front current a := by
    have h := (r.front (r.unstate current) (r.unvertex a)).symm
    simpa only [r.state_right, r.vertex_right] using h
  learn current a := by
    have h := r.learn (r.unstate current) (r.unvertex a)
    rw [r.state_right, r.vertex_right] at h
    rw [h]
    cases sourceOps.learn (r.unstate current) (r.unvertex a) <;> simp [r.state_left]
  call current task method input := by
    simpa only [r.state_right, r.method_right] using
      (r.call (r.unstate current) task (r.unmethod task method) input).symm

private theorem Renaming.reach (r : Renaming sourceOps targetOps) {entry peakLimit current} (h : Reach cost peak sourceOps entry peakLimit current) :
    Reach cost peak targetOps entry peakLimit (r.state current) := by
  induction h with
  | start => rw [← r.init]; exact .start
  | step _ transition ih =>
    obtain ⟨lesson, charge, fits, front, learned⟩ := transition
    exact .step ih ⟨r.vertex lesson, charge, fits, (r.front _ _).mpr front, by rw [r.learn, learned]; rfl⟩

private theorem Renaming.passNode (r : Renaming sourceOps targetOps) {demand : Demand Tag Continuation} {prescription current charge log} {limit : Limit Charge Input demand}
    (pass : PassNode cost sourceOps demand limit prescription current charge log) :
    PassNode cost targetOps demand limit (Prescription.map (fun a => [r.vertex a]) r.method demand prescription) (r.state current) charge log := by
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨s₁, z, fold, calls⟩ := pass
    have mapped {lessons current charge s₁ z} (fold : Study cost sourceOps lessons current charge = some (s₁, z)) :
        Study cost targetOps (lessons.flatMap (fun a => [r.vertex a])) (r.state current) charge = some (r.state s₁, z) := by
      induction lessons generalizing current charge with
      | nil => cases fold; rfl
      | cons a lessons ih =>
        rw [study_cons] at fold
        cases learned : sourceOps.learn current a with
        | none => simp [learned] at fold
        | some out =>
          rw [learned] at fold
          rw [List.flatMap_cons, List.singleton_append, study_cons, r.learn, learned]
          exact ih fold
    exact ⟨r.state s₁, z, mapped fold, fun task taskOffered input => by
      obtain ⟨stepCharge, run, check, children⟩ := calls task taskOffered input
      exact ⟨stepCharge, by
        change targetOps.call (r.state s₁) task (r.method task (prescription.2.1 task taskOffered)) input = _
        rw [r.call, run], check, fun branch hb => ih task taskOffered branch hb (children branch hb)⟩⟩

private theorem Renaming.pass (r : Renaming sourceOps targetOps) {demand : Demand Tag Continuation} {cohort limit peakLimit}
    (pass : Pass cost peak (view := view) sourceOps cohort demand limit peakLimit) : Pass cost peak (view := view) targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (view := view) (targetOps := targetOps) _ pass
  intro _ _ prescription run
  refine ⟨Prescription.map (fun lesson => [r.vertex lesson]) r.method demand prescription, fun entry inCohort hx => ?_⟩
  obtain ⟨node, ready⟩ := run entry inCohort hx
  constructor
  · rw [r.init]
    exact Renaming.passNode cost r node
  · intro bound hb a current used reach front
    have use := (uses_map r.vertex r.unvertex r.vertex_left r.vertex_right r.method a demand prescription).mp used
    have front' : sourceOps.front (r.unstate current) (r.unvertex a) := by
      apply (r.front _ _).mp
      rwa [r.state_right, r.vertex_right]
    obtain ⟨nextState, charge, learned, peak⟩ :=
      ready bound hb _ _ use (Renaming.reach cost peak r.reverse reach) front'
    refine ⟨r.state nextState, charge, ?_, peak⟩
    have eq := r.learn (r.unstate current) (r.unvertex a)
    change sourceOps.learn (r.unstate current) (r.unvertex a) = some (nextState, charge) at learned
    rw [r.state_right, r.vertex_right, learned] at eq
    exact eq

/-- A renaming preserves passage in both directions, including peak safety. -/
theorem pass_bijection_equiv (bijection : Renaming sourceOps targetOps) {demand : Demand Tag Continuation} {cohort limit peakLimit} :
    Pass cost peak (view := view) sourceOps cohort demand limit peakLimit ↔ Pass cost peak (view := view) targetOps cohort demand limit peakLimit :=
  ⟨Renaming.pass cost peak bijection, Renaming.pass cost peak bijection.reverse⟩

/-- A renaming gives mutual dominance over any family of tests. -/
theorem pass_bijection_tie {Test : Type} (bijection : Renaming sourceOps targetOps)
    (cohort : Test → Entrant → Prop) (demand : Test → Demand Tag Continuation)
    (limit : (query : Test) → Limit Charge Input (demand query)) (peakLimit : Test → Option Bound) :
    let sourcePass := fun query => Pass cost peak (view := view) sourceOps (cohort query) (demand query) (limit query) (peakLimit query)
    let targetPass := fun query => Pass cost peak (view := view) targetOps (cohort query) (demand query) (limit query) (peakLimit query)
    sourcePass ≽ targetPass ∧ targetPass ≽ sourcePass :=
  dominates_antisymm_iff.mpr (fun _ => pass_bijection_equiv cost peak bijection)

end Transport

end Comparison
