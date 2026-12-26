import Order

/-! Compare observable offers on common demands and cost limits. -/

open Order

namespace Comparison

variable {E X T C V S K B : Type} {I M : T → Type}

/-- An inductive test tree with finitely many tasks and continuations at each node. -/
inductive Demand (T C : Type) where
  | node (tags : T → Prop) (finTags : ∃ choices : List T, ∀ task, tags task ↔ task ∈ choices)
      (live : ∃ task, tags task) (next : (task : T) → tags task → C → Prop)
      (finNext : ∀ task taskOffered, ∃ choices : List C, ∀ branch, next task taskOffered branch ↔ branch ∈ choices)
      (child : (task : T) → (taskOffered : tags task) → (branch : C) → next task taskOffered branch → Demand T C)

/-- A single task with no continuation. -/
def Demand.terminal (task : T) : Demand T C :=
  .node (· = task) ⟨[task], fun _ => List.mem_singleton.symm⟩ ⟨task, rfl⟩
    (fun _ _ _ => False) (fun _ _ => ⟨[], fun _ => by simp⟩)
    (fun _ _ _ impossible => impossible.elim)

/-- A terminal demand over an empty continuation type. -/
def Demand.leaf (task : T) : Demand T Empty := Demand.terminal task

/-- An intrinsic position in a demand tree. -/
inductive At : Demand T C → Type where
  | root {demand} : At demand
  | descend {tags finTags live next finNext child}
      (task : T) (taskOffered : tags task) (branch : C) (branchOffered : next task taskOffered branch)
      (position : At (child task taskOffered branch branchOffered)) : At (.node tags finTags live next finNext child)

/-- Lessons, methods for offered tasks, and prescriptions for continuations. -/
def Prescription (V : Type) (M : T → Type) : Demand T C → Type
  | .node tags _ _ next _ child =>
    List V × ((task : T) → tags task → M task) ×
      ((task : T) → (taskOffered : tags task) → (branch : C) → (branchOffered : next task taskOffered branch) →
        Prescription V M (child task taskOffered branch branchOffered))

/-- A test predicate on a demand position, public input history, and cumulative charge. -/
abbrev Limit (K : Type) (I : T → Type) (demand : Demand T C) := At demand → List (Sigma I) → K → Prop

/-- Smaller charges pass wherever a larger charge passes at the same position and log. -/
def Downward (cost : OrderedCost K) {demand : Demand T C} (limit : Limit K I demand) :=
  ∀ position log {charge smaller}, cost.le smaller charge →
    limit position log charge → limit position log smaller

/-- An admitted test has a populated cohort and a downward closed limit. -/
def Admitted (cost : OrderedCost K) (cohort : E → Prop) (demand : Demand T C)
    (limit : Limit K I demand) (_bound : Option B) : Prop :=
  (∃ entry, cohort entry) ∧ Downward cost limit

/-- Initialization, lesson and task transitions, and public offers and fees. -/
structure Ops (K C : Type) (view : E → X) (V S : Type) (I M : T → Type) where
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × K)
  learn_front : ∀ current lesson nextState charge, learn current lesson = some (nextState, charge) → front current lesson
  call : S → (task : T) → M task → I task → Option (S × K)
  allowed : X → (demand : Demand T C) → Prescription V M demand → Prop
  fee : X → (demand : Demand T C) → Prescription V M demand → At demand → K
variable (cost : OrderedCost K) (peak : PeakBound cost B)
variable {view : E → X} (ops : Ops K C view V S I M)
/-- Execute lessons in order, failing when a lesson cannot be completed. -/
def Study (lessons : List V) (current : S) (charge : K) : Option (S × K) :=
  lessons.foldlM (fun (accumulator : S × K) lesson => (ops.learn accumulator.1 lesson).map
    fun result => (result.1, cost.add accumulator.2 result.2)) (current, charge)

/-- An enabled lesson or available call whose charge fits the peak limit. -/
def StepBound (peakLimit : B) (current nextState : S) : Prop :=
  ∃ charge : K, peak.fits charge peakLimit ∧
    ((∃ lesson, ops.front current lesson ∧ ops.learn current lesson = some (nextState, charge)) ∨
     (∃ task method input, ops.call current task method input = some (nextState, charge)))

/-- States reachable by a finite sequence of peak-feasible transitions. -/
def Reach (entry : E) (bound : B) : S → Prop :=
  ReachFrom (StepBound cost peak ops bound) (ops.init entry)

/-- A peak-bounded invariant is equivalent to goodness on all reachable states. -/
theorem safeFrom_iff_reach {entry : E} {bound : B} {good : S → Prop} :
    SafeFrom (StepBound cost peak ops bound) good (ops.init entry) ↔
      ∀ state, Reach cost peak ops entry bound state → good state :=
  safeFrom_iff_reachFrom

/-- A prescription completes every required call and continuation within the limit. -/
def PassNode :
    (demand : Demand T C) → Limit K I demand → (At demand → K) →
      Prescription V M demand → S → K → List (Sigma I) → Prop
  | .node _ _ _ _ _ child, limit, fee, (lessons, methods, continuations), current, charge, log =>
    ∃ studiedState studyCharge,
      Study cost ops lessons current (cost.add charge (fee .root)) = some (studiedState, studyCharge) ∧
      ∀ task taskOffered input, ∃ nextState stepCharge,
        ops.call studiedState task (methods task taskOffered) input = some (nextState, stepCharge) ∧
        let nextLog := log ++ [⟨task, input⟩]
        let total := cost.add studyCharge stepCharge
        limit .root nextLog total ∧ ∀ branch branchOffered,
          PassNode (child task taskOffered branch branchOffered) (fun position => limit (.descend task taskOffered branch branchOffered position))
            (fun position => fee (.descend task taskOffered branch branchOffered position))
            (continuations task taskOffered branch branchOffered) nextState total nextLog

/-- The prescription uses this lesson somewhere in the demand tree. -/
def Uses (lesson : V) : (demand : Demand T C) → Prescription V M demand → Prop
  | .node _ _ _ _ _ child, (lessons, _, continuations) =>
    lesson ∈ lessons ∨ ∃ task taskOffered branch branchOffered, Uses lesson (child task taskOffered branch branchOffered) (continuations task taskOffered branch branchOffered)

/-- Every prescribed lesson offered here can be learned within the peak limit. -/
def ReadyAt (peakLimit : B) (demand : Demand T C) (prescription : Prescription V M demand) (current : S) : Prop :=
  ∀ lesson, Uses lesson demand prescription → ops.front current lesson →
    ∃ nextState charge, ops.learn current lesson = some (nextState, charge) ∧ peak.fits charge peakLimit

/-- Every prescribed lesson offered at a reachable state can be learned within the peak limit. -/
def Ready (entry : E) (peakLimit : B) (demand : Demand T C) (prescription : Prescription V M demand) :=
  ∀ lesson current, Uses lesson demand prescription →
    Reach cost peak ops entry peakLimit current → ops.front current lesson →
    ∃ nextState charge, ops.learn current lesson = some (nextState,charge) ∧ peak.fits charge peakLimit

/-- Readiness is safety of the local lesson obligation under peak-feasible transitions. -/
theorem ready_iff_safeFrom {entry peakLimit demand prescription} :
    Ready cost peak ops entry peakLimit demand prescription ↔
      SafeFrom (StepBound cost peak ops peakLimit)
        (ReadyAt cost peak ops peakLimit demand prescription) (ops.init entry) :=
  ⟨fun ready => (safeFrom_iff_reach cost peak ops).mpr (fun current reach v used => ready v current used reach),
    fun safe v current used reach => (safeFrom_iff_reach cost peak ops).mp safe current reach v used⟩

/-- Each occupied observation admits a common passing prescription safe for the supplied protection policy. -/
def PassProtected
    (protect : X → (demand : Demand T C) → Prescription V M demand → S → V → Prop)
    (cohort : E → Prop) (demand : Demand T C) (limit : Limit K I demand) (peakLimit : Option B) :=
  ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) → ∃ prescription, ops.allowed observation demand prescription ∧
    Menu (fun entry : {entry // cohort entry} => view entry.val) (fun entry prescription =>
      PassNode cost ops demand
        (fun position log charge => limit position log charge ∧
          ∀ bound, peakLimit = some bound → peak.fits charge bound)
        (ops.fee observation demand prescription) prescription (ops.init entry.val) cost.zero [] ∧
      (∀ bound, peakLimit = some bound → ∀ lesson current,
        protect observation demand prescription current lesson →
        Reach cost peak ops entry.val bound current → ops.front current lesson →
        ∃ nextState charge, ops.learn current lesson = some (nextState, charge) ∧
          peak.fits charge bound)) observation prescription

/-- Pass with every lesson used by the prescription protected. -/
def Pass (cohort : E → Prop) (demand : Demand T C) (limit : Limit K I demand) (peakLimit : Option B) :=
  PassProtected cost peak ops (fun _ demand prescription _ lesson => Uses lesson demand prescription) cohort demand limit peakLimit

/-- Pass without a peak limit. -/
def Deliver (cohort : E → Prop) (demand : Demand T C) (limit : Limit K I demand) :=
  Pass cost ⟨fun _ (_ : Empty) => True, fun _ _ => trivial⟩ ops cohort demand limit none
/-- Advice is evaluated on the public observation for the current offer. -/
def Exposed {AdviceObservation : Type} (obs : S → AdviceObservation)
    (showAdvice : X → (demand : Demand T C) → Prescription V M demand → AdviceObservation → V → Prop)
    (cohort : E → Prop) (demand : Demand T C) (limit : Limit K I demand) (peakLimit : Option B) :=
  PassProtected cost peak ops (fun observation demand prescription current lesson => Uses lesson demand prescription ∨ showAdvice observation demand prescription (obs current) lesson) cohort demand limit peakLimit
/-- A loss predicate separates two classes exactly when their observations are disjoint. -/
theorem sharp_limit {Inst Obs : Type} (obs : Inst → Obs) (safe lossCase : Inst → Prop) :
    (∃ loss : Obs → Prop, (∀ safeInput, safe safeInput → ¬ loss (obs safeInput)) ∧ (∀ lossInput, lossCase lossInput → loss (obs lossInput))) ↔
    ∀ safeInput lossInput, safe safeInput → lossCase lossInput → obs safeInput ≠ obs lossInput := by
  constructor
  · rintro ⟨loss, avoid, detect⟩ safeInput lossInput isSafe isLoss same
    exact avoid safeInput isSafe (same.symm ▸ detect lossInput isLoss)
  · intro disjoint
    exact ⟨fun observation => ∃ lossInput, lossCase lossInput ∧ obs lossInput = observation,
      fun safeInput isSafe ⟨lossInput, isLoss, same⟩ => disjoint safeInput lossInput isSafe isLoss same.symm,
      fun lossInput isLoss => ⟨lossInput, isLoss, rfl⟩⟩

/-- Relaxing the test limit preserves a successful play. -/
theorem passNode_mono {demand : Demand T C} {limit targetLimit : Limit K I demand}
    (relax : ∀ position log charge, limit position log charge → targetLimit position log charge)
    {fee prescription current charge log} (pass : PassNode cost ops demand limit fee prescription current charge log) :
    PassNode cost ops demand targetLimit fee prescription current charge log := by
  induction demand generalizing current charge log with
  | node tags finTags live next finNext child ih =>
    obtain ⟨studiedState, studyCharge, fold, calls⟩ := pass
    exact ⟨studiedState, studyCharge, fold, fun task taskOffered input => by
      obtain ⟨nextState, stepCharge, call, check, children⟩ := calls task taskOffered input
      exact ⟨nextState, stepCharge, call, relax _ _ _ check, fun branch branchOffered =>
        ih task taskOffered branch branchOffered
          (fun position => relax (.descend task taskOffered branch branchOffered position))
          (children branch branchOffered)⟩⟩

/-- Relaxing the test limit preserves passage by the same offers. -/
theorem pass_mono {cohort demand peakLimit} {limit targetLimit : Limit K I demand}
    (relax : ∀ position log charge, limit position log charge → targetLimit position log charge)
    (pass : Pass cost peak ops cohort demand limit peakLimit) : Pass cost peak ops cohort demand targetLimit peakLimit := by
  intro observation occupied
  obtain ⟨prescription, allowed, plays⟩ := pass observation occupied
  refine ⟨prescription, allowed, fun entry hx => ?_⟩
  obtain ⟨node, ready⟩ := plays entry hx
  exact ⟨passNode_mono cost ops (fun position log charge check => ⟨relax position log charge check.1, check.2⟩) node, ready⟩

/-- Protecting fewer lessons preserves passage under the supplied policy. -/
theorem passProtected_mono {protect targetProtect : X → (demand : Demand T C) → Prescription V M demand → S → V → Prop}
    (weaken : ∀ observation demand prescription current lesson,
      targetProtect observation demand prescription current lesson → protect observation demand prescription current lesson)
    {cohort demand limit peakLimit}
    (pass : PassProtected cost peak ops protect cohort demand limit peakLimit) :
    PassProtected cost peak ops targetProtect cohort demand limit peakLimit := by
  intro x occupied
  obtain ⟨prescription, allowed, plays⟩ := pass x occupied
  refine ⟨prescription, allowed, fun entry hx => ?_⟩
  obtain ⟨node, ready⟩ := plays entry hx
  exact ⟨node, fun bound eq lesson current covered => ready bound eq lesson current (weaken _ _ _ _ _ covered)⟩

/-- Passing while protecting exposed advice implies ordinary passage. -/
theorem exposed_implies_pass {AdviceObservation : Type} {obs : S → AdviceObservation}
    {showAdvice : X → (demand : Demand T C) → Prescription V M demand → AdviceObservation → V → Prop}
    {cohort demand limit peakLimit}
    (exposed : Exposed cost peak ops obs showAdvice cohort demand limit peakLimit) : Pass cost peak ops cohort demand limit peakLimit :=
  passProtected_mono cost peak ops (fun _ _ _ _ _ => Or.inl) exposed

/-- Exposing exactly the prescribed lessons gives ordinary passage. -/
theorem exposed_selected {AdviceObservation : Type} (obs : S → AdviceObservation) {cohort demand limit peakLimit} :
    Exposed cost peak ops obs (fun _ demand prescription _ lesson => Uses lesson demand prescription) cohort demand limit peakLimit ↔
      Pass cost peak ops cohort demand limit peakLimit :=
  ⟨exposed_implies_pass cost peak ops, passProtected_mono cost peak ops (fun _ _ _ _ _ h => h.elim id id)⟩

/-- Passage is equivalent to passage in every occupied observation fiber. -/
theorem pass_iff_view_fibers {cohort demand limit peakLimit} :
    Pass cost peak ops cohort demand limit peakLimit ↔
    ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
      Pass cost peak ops (fun entry => cohort entry ∧ view entry = observation) demand limit peakLimit := by
  constructor
  · intro hs x _ y ⟨entry, inCohort, hy⟩
    obtain ⟨prescription, allowed, plays⟩ := hs y ⟨entry, inCohort.1, hy⟩
    exact ⟨prescription, allowed, fun i hx => plays ⟨i.val, i.property.1⟩ hx⟩
  · intro hs x occupied
    obtain ⟨entry, inCohort, hx⟩ := occupied
    obtain ⟨prescription, allowed, plays⟩ := hs x ⟨entry, inCohort, hx⟩ x ⟨entry, ⟨inCohort, hx⟩, hx⟩
    exact ⟨prescription, allowed, fun i hi => plays ⟨i.val, i.property, hi⟩ hi⟩

/-- Studying an empty sequence returns the initial state and charge. -/
theorem study_nil : Study cost ops [] current charge = some (current, charge) := rfl

/-- Study the first lesson and accumulate its charge before studying the tail. -/
theorem study_cons :
    Study cost ops (lesson :: lessons) current charge = (ops.learn current lesson).bind
      (fun (nextState, stepCharge) => Study cost ops lessons nextState (cost.add charge stepCharge)) := by
  cases learnEq : ops.learn current lesson <;> simp [Study, learnEq, List.foldlM_cons, bind]

private theorem study_append (lessons bs : List V) :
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

private theorem study_invariant {P : S → Prop} {within : K → Prop}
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
    (fun h fit reached => .step reached ⟨_, fit, .inl ⟨_, ops.learn_front _ _ _ _ h, h⟩⟩) h hz hs

/-- A bounded node play reaches every lesson prefix and successful call successor. -/
theorem passNode_reach (inputs : ∀ task, Nonempty (I task)) {entry peakLimit tags finTags live next finNext child}
    {limit : Limit K I (.node tags finTags live next finNext child)}
    {fee : At (.node tags finTags live next finNext child) → K}
    (bound : ∀ position log charge, limit position log charge → peak.fits charge peakLimit)
    {prescription : Prescription V M (.node tags finTags live next finNext child)} {current charge log}
    (pass : PassNode cost ops (.node tags finTags live next finNext child) limit fee prescription current charge log)
    (initial : Reach cost peak ops entry peakLimit current) :
    ∃ studiedState studyCharge,
      Study cost ops prescription.1 current (cost.add charge (fee .root)) = some (studiedState, studyCharge) ∧
      Reach cost peak ops entry peakLimit studiedState ∧
      (∀ lessonPrefix lessonSuffix prefixState prefixCharge, prescription.1 = lessonPrefix ++ lessonSuffix →
        Study cost ops lessonPrefix current (cost.add charge (fee .root)) = some (prefixState, prefixCharge) →
          Reach cost peak ops entry peakLimit prefixState) ∧
      ∀ task taskOffered input nextState stepCharge,
        ops.call studiedState task (prescription.2.1 task taskOffered) input = some (nextState, stepCharge) →
        Reach cost peak ops entry peakLimit nextState ∧ peak.fits (cost.add studyCharge stepCharge) peakLimit := by
  obtain ⟨r, z, fold, calls⟩ := pass
  have checked : ∀ task taskOffered input r' stepCharge, ops.call r task (prescription.2.1 task taskOffered) input = some (r', stepCharge) →
      peak.fits (cost.add z stepCharge) peakLimit := by
    intro task taskOffered input r' stepCharge eq
    obtain ⟨r'', u', call, check, _⟩ := calls task taskOffered input
    rw [eq] at call
    cases call
    exact bound _ _ _ check
  obtain ⟨task, taskOffered⟩ := live
  obtain ⟨input⟩ := inputs task
  obtain ⟨r', stepCharge, call, _, _⟩ := calls task taskOffered input
  have hz := peak.fits_le (cost.le_add_left z stepCharge) (checked task taskOffered input r' stepCharge call)
  have reached := study_reach cost peak ops fold hz initial
  refine ⟨r, z, fold, reached, ?_, ?_⟩
  · intro pre rest r' z' eq prefixFold
    rw [eq, study_append, prefixFold] at fold
    exact study_reach cost peak ops prefixFold (peak.fits_le (study_le cost ops fold) hz) initial
  · intro task taskOffered input r' stepCharge eq
    have total := checked task taskOffered input r' stepCharge eq
    exact ⟨.step reached ⟨stepCharge, peak.fits_le (cost.le_add_right z stepCharge) total,
      .inr ⟨_, _, _, eq⟩⟩, total⟩

/-- A state on any successful partial play, including each lesson prefix and
the state immediately after a call, before the examiner chooses a child. -/
inductive PlayPrefix :
    (demand : Demand T C) → (At demand → K) → Prescription V M demand → S → K → S → Prop where
  | study {tags finTags live next finNext child}
      {prescription : Prescription V M (.node tags finTags live next finNext child)}
      {fee current charge prefixState prefixCharge lessonPrefix lessonSuffix} :
      prescription.1 = lessonPrefix ++ lessonSuffix →
      Study cost ops lessonPrefix current (cost.add charge (fee .root)) = some (prefixState, prefixCharge) →
      PlayPrefix (.node tags finTags live next finNext child) fee prescription current charge prefixState
  | call {tags finTags live next finNext child}
      {prescription : Prescription V M (.node tags finTags live next finNext child)}
      {fee current charge studiedState studyCharge nextState stepCharge task taskOffered input} :
      Study cost ops prescription.1 current (cost.add charge (fee .root)) = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some (nextState, stepCharge) →
      PlayPrefix (.node tags finTags live next finNext child) fee prescription current charge nextState
  | descend {tags finTags live next finNext child}
      {prescription : Prescription V M (.node tags finTags live next finNext child)}
      {fee current charge studiedState studyCharge nextState stepCharge task taskOffered input branch branchOffered targetState} :
      Study cost ops prescription.1 current (cost.add charge (fee .root)) = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some (nextState, stepCharge) →
      PlayPrefix (child task taskOffered branch branchOffered)
        (fun position => fee (.descend task taskOffered branch branchOffered position))
        (prescription.2.2 task taskOffered branch branchOffered) nextState (cost.add studyCharge stepCharge) targetState →
      PlayPrefix (.node tags finTags live next finNext child) fee prescription current charge targetState

/-- Every state along a bounded successful play is peak-reachable. -/
theorem playPrefix_reach (inputs : ∀ task, Nonempty (I task)) {entry peakLimit demand prescription current charge log reachedState}
    {limit : Limit K I demand} {fee : At demand → K}
    (bound : ∀ position log charge, limit position log charge → peak.fits charge peakLimit)
    (pass : PassNode cost ops demand limit fee prescription current charge log)
    (initial : Reach cost peak ops entry peakLimit current)
    (play : PlayPrefix cost ops demand fee prescription current charge reachedState) :
    Reach cost peak ops entry peakLimit reachedState := by
  induction play generalizing log with
  | study eq fold =>
    obtain ⟨_, _, _, _, prefixes, _⟩ := passNode_reach cost peak ops inputs bound pass initial
    exact prefixes _ _ _ _ eq fold
  | call fold call =>
    obtain ⟨_, _, computed, _, _, calls⟩ := passNode_reach cost peak ops inputs bound pass initial
    rw [fold] at computed
    cases computed
    exact (calls _ _ _ _ _ call).1
  | descend fold call _ ih =>
    obtain ⟨_, _, computed, _, _, calls⟩ := passNode_reach cost peak ops inputs bound pass initial
    rw [fold] at computed
    cases computed
    have reachable := (calls _ _ _ _ _ call).1
    obtain ⟨_, _, computed, continuations⟩ := pass
    rw [fold] at computed
    cases computed
    obtain ⟨_, _, called, _, children⟩ := continuations _ _ _
    rw [call] at called
    cases called
    exact ih (fun _ _ _ check => bound _ _ _ check) (children _ _) reachable

/-- Passing a peak-bounded test supplies reachable prefixes for every covered learner. -/
theorem pass_playPrefix_reach (inputs : ∀ task, Nonempty (I task)) {cohort demand limit peakLimit}
    (pass : Pass cost peak ops cohort demand limit (some peakLimit)) :
    ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
      ∃ prescription, ops.allowed observation demand prescription ∧
      ∀ entry, cohort entry → view entry = observation →
        PassNode cost ops demand (fun position log charge => limit position log charge ∧ peak.fits charge peakLimit)
          (ops.fee observation demand prescription)
          prescription (ops.init entry) cost.zero [] ∧ Ready cost peak ops entry peakLimit demand prescription ∧
        ∀ reachedState,
          PlayPrefix cost ops demand (ops.fee observation demand prescription) prescription (ops.init entry) cost.zero reachedState →
          Reach cost peak ops entry peakLimit reachedState := by
  intro x occupied
  obtain ⟨prescription, allowed, plays⟩ := pass x occupied
  refine ⟨prescription, allowed, fun entry inCohort hx => ?_⟩
  obtain ⟨node, ready⟩ := plays ⟨entry, inCohort⟩ hx
  have node' := passNode_mono cost ops (targetLimit := fun h l charge => limit h l charge ∧ peak.fits charge peakLimit)
    (fun _ _ _ h => ⟨h.1, h.2 peakLimit rfl⟩) node
  exact ⟨node', ready peakLimit rfl, fun _ play =>
    playPrefix_reach cost peak ops inputs (fun _ _ _ h => h.2) node' .start play⟩

/-- With no lessons, a resource preserved backwards by calls must hold at entry. -/
theorem reach_empty_only_calls (empty : ∀ current lesson, ops.learn current lesson = none)
    {Resource : Type} (res : S → Resource → Prop) (base : E → Resource → Prop)
    (atEntry : ∀ entry resource, res (ops.init entry) resource → base entry resource)
    (call : ∀ current task method input nextState charge resource,
      ops.call current task method input = some (nextState, charge) → res nextState resource → res current resource)
    {entry peakLimit current} (reach : Reach cost peak ops entry peakLimit current) :
    ∀ resource, res current resource → base entry resource := by
  induction reach with
  | start => exact atEntry entry
  | step _ transition ih =>
    obtain ⟨_, _, action⟩ := transition
    rcases action with ⟨a, _, learn⟩ | ⟨task, f, i, run⟩
    · simp [empty] at learn
    · exact fun r hr => ih r (call _ task f i _ _ r run hr)

/-- Without lessons, every resource preserved backwards by calls comes from entry. -/
theorem empty_dag_baseline (empty : ∀ current lesson, ops.learn current lesson = none)
    {Resource : Type} (res : S → Resource → Prop) (base : E → Resource → Prop)
    (atEntry : ∀ entry resource, res (ops.init entry) resource → base entry resource)
    (call : ∀ current task method input nextState charge resource,
      ops.call current task method input = some (nextState, charge) → res nextState resource → res current resource)
    {entry demand prescription reachedState} {fee : At demand → K}
    (play : PlayPrefix cost ops demand fee prescription (ops.init entry) cost.zero reachedState) :
    ∀ resource, res reachedState resource → base entry resource := by
  have unchanged {lessons current charge r z} (fold : Study cost ops lessons current charge = some (r, z)) : current = r := by
    cases lessons with
    | nil => cases fold; rfl
    | cons => simp [study_cons, empty] at fold
  generalize cost.zero = charge at play
  generalize hs : ops.init entry = current at play
  have inv : ∀ z, res current z → base entry z := hs ▸ atEntry entry
  clear hs
  induction play with
  | study _ fold => exact unchanged fold ▸ inv
  | call fold run => exact fun z hz => (unchanged fold ▸ inv) z (call _ _ _ _ _ _ z run hz)
  | descend fold run _ ih =>
    exact ih (fun z hz => (unchanged fold ▸ inv) z (call _ _ _ _ _ _ z run hz))

section Transport

variable {V₁ V₂ S₁ S₂ : Type}
variable {sourceOps : Ops K C view V₁ S₁ I M} {M₂ : T → Type}

/-- A cumulative charge at an actual demonstration on the offer. -/
inductive CheckAt :
    (demand : Demand T C) → (At demand → K) → Prescription V M demand → S → K → List (Sigma I) →
      At demand → List (Sigma I) → K → Prop where
  | here {tags finTags live next finNext child}
      {prescription : Prescription V M (.node tags finTags live next finNext child)}
      {fee current charge log studiedState studyCharge nextState stepCharge task taskOffered input} :
      Study cost ops prescription.1 current (cost.add charge (fee .root)) = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some (nextState, stepCharge) →
      CheckAt (.node tags finTags live next finNext child) fee prescription current charge log
        .root (log ++ [⟨task,input⟩]) (cost.add studyCharge stepCharge)
  | later {tags finTags live next finNext child}
      {prescription : Prescription V M (.node tags finTags live next finNext child)}
      {fee current charge log studiedState studyCharge nextState stepCharge task taskOffered input
        branch branchOffered childPosition checkLog total} :
      Study cost ops prescription.1 current (cost.add charge (fee .root)) = some (studiedState, studyCharge) →
      ops.call studiedState task (prescription.2.1 task taskOffered) input = some (nextState, stepCharge) →
      CheckAt (child task taskOffered branch branchOffered)
        (fun position => fee (.descend task taskOffered branch branchOffered position))
        (prescription.2.2 task taskOffered branch branchOffered)
        nextState (cost.add studyCharge stepCharge) (log ++ [⟨task,input⟩]) childPosition checkLog total →
      CheckAt (.node tags finTags live next finNext child) fee prescription current charge log
        (.descend task taskOffered branch branchOffered childPosition) checkLog total

/-- A node passes exactly when it completes and all its actual checks meet the limit. -/
theorem passNode_iff_checks {demand prescription current charge log} {limit : Limit K I demand} {fee : At demand → K} :
    PassNode cost ops demand limit fee prescription current charge log ↔
    PassNode cost ops demand (fun _ _ _ => True) fee prescription current charge log ∧
      ∀ position checkLog total,
        CheckAt cost ops demand fee prescription current charge log position checkLog total → limit position checkLog total := by
  constructor
  · intro pass
    refine ⟨passNode_mono cost ops (fun _ _ _ _ => trivial) pass, fun _ _ _ check => ?_⟩
    induction check with
    | here fold call =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, _, call', check, _⟩ := calls _ _ _
      rw [call] at call'
      cases call'
      exact check
    | later fold call _ ih =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, _, call', _, children⟩ := calls _ _ _
      rw [call] at call'
      cases call'
      exact ih (children _ _)
  · rintro ⟨runs, check⟩
    induction demand generalizing current charge log with
    | node tags finTags live next finNext child ih =>
      obtain ⟨r, z, fold, calls⟩ := runs
      refine ⟨r, z, fold, fun task taskOffered input => ?_⟩
      obtain ⟨r', stepCharge, call, _, children⟩ := calls task taskOffered input
      exact ⟨r', stepCharge, call, check _ _ _ (.here fold call),
        fun c hc => ih task taskOffered c hc (children c hc)
          (fun _ _ _ next => check _ _ _ (.later fold call next))⟩

/-- Compare charges only at the same demand position and public input log. -/
def CheckLe {Pos Log : Type} (firstCheck secondCheck : Pos × Log × K) : Prop :=
  firstCheck.1 = secondCheck.1 ∧ firstCheck.2.1 = secondCheck.2.1 ∧ cost.le firstCheck.2.2 secondCheck.2.2

private theorem checkLe_refl {A B : Type} (x : A × B × K) : CheckLe cost x x :=
  ⟨rfl, rfl, cost.le_refl _⟩

private theorem checkLe_trans {A B : Type} {x y z : A × B × K}
    (xy : CheckLe cost x y) (yz : CheckLe cost y z) : CheckLe cost x z :=
  ⟨xy.1.trans yz.1, xy.2.1.trans yz.2.1, cost.le_trans xy.2.2 yz.2.2⟩

/-- Collect actual checks from offers that complete and meet peak and readiness obligations. -/
def FeasibleFootprints (cohort : E → Prop) (demand : Demand T C) (peakLimit : Option B)
    (footprint : At demand × List (Sigma I) × K → Prop) : Prop :=
  ∃ plan : (observation : X) → (∃ entry, cohort entry ∧ view entry = observation) → Prescription V M demand,
    (∀ observation occupied, ops.allowed observation demand (plan observation occupied)) ∧
    (∀ (entry : E) (inCohort : cohort entry),
      let prescription := plan (view entry) ⟨entry, inCohort, rfl⟩
      PassNode cost ops demand (fun _ _ charge => ∀ bound, peakLimit = some bound → peak.fits charge bound)
        (ops.fee (view entry) demand prescription) prescription (ops.init entry) cost.zero [] ∧
      (∀ bound, peakLimit = some bound → Ready cost peak ops entry bound demand prescription)) ∧
    ∀ check, footprint check ↔ ∃ (entry : E) (inCohort : cohort entry),
      let prescription := plan (view entry) ⟨entry, inCohort, rfl⟩
      CheckAt cost ops demand (ops.fee (view entry) demand prescription) prescription (ops.init entry) cost.zero []
        check.1 check.2.1 check.2.2

/-- Passage is inclusion of a feasible footprint in the test limit. -/
theorem pass_iff_passes_footprints {cohort demand limit peakLimit} :
    Pass cost peak ops cohort demand limit peakLimit ↔
      Passes (FeasibleFootprints cost peak ops cohort demand peakLimit) (fun check => limit check.1 check.2.1 check.2.2) := by
  classical
  constructor
  · intro pass
    let plan x occupied := Classical.choose (pass x occupied)
    have plays (entry : E) (inCohort : cohort entry) :=
      (Classical.choose_spec (pass (view entry) ⟨entry, inCohort, rfl⟩)).2 ⟨entry, inCohort⟩ rfl
    refine ⟨_, ⟨plan, fun x occupied => (Classical.choose_spec (pass x occupied)).1,
      fun entry inCohort => ⟨passNode_mono cost ops (fun _ _ _ h => h.2) (plays entry inCohort).1, (plays entry inCohort).2⟩,
      fun _ => Iff.rfl⟩, ?_⟩
    intro z hz
    obtain ⟨entry, inCohort, check⟩ := hz
    exact (((passNode_iff_checks cost ops).mp (plays entry inCohort).1).2 _ _ _ check).1
  · rintro ⟨F, ⟨plan, allowed, feasible, footprint⟩, within⟩ x occupied
    refine ⟨plan x occupied, allowed x occupied, ?_⟩
    rintro ⟨entry, inCohort⟩ hx
    change view entry = x at hx
    subst x
    obtain ⟨runs, ready⟩ := feasible entry inCohort
    obtain ⟨complete, peak⟩ := (passNode_iff_checks cost ops).mp runs
    exact ⟨(passNode_iff_checks cost ops).mpr ⟨complete, fun a l charge check =>
      ⟨within (a,l,charge) ((footprint (a,l,charge)).mpr ⟨entry, inCohort, check⟩), peak _ _ _ check⟩⟩, ready⟩

private theorem downward_lower {demand : Demand T C} {limit : Limit K I demand} :
    Downward cost limit ↔ Lower (CheckLe cost) (fun (z : At demand × List (Sigma I) × K) => limit z.1 z.2.1 z.2.2) := by
  constructor
  · intro down
    rintro ⟨a,l,charge⟩ ⟨a',l',k'⟩ ⟨eq, eq', le⟩ checked
    cases eq
    cases eq'
    exact down _ _ le checked
  · intro lower a l charge k' le checked
    exact lower (a,l,k') (a,l,charge) ⟨rfl,rfl,le⟩ checked

section FootprintOrder

variable {targetOps : Ops K C view V₂ S₂ I M₂}

/-- Downward inclusion is equivalent to matching every baseline footprint inside its hull. -/
theorem dominates_downward_iff {cohort demand peakLimit} :
    (∀ limit, Downward cost limit → Pass cost peak sourceOps cohort demand limit peakLimit → Pass cost peak targetOps cohort demand limit peakLimit) ↔
      ∀ baselineFootprint, FeasibleFootprints cost peak sourceOps cohort demand peakLimit baselineFootprint →
        ∃ candidateFootprint, FeasibleFootprints cost peak targetOps cohort demand peakLimit candidateFootprint ∧ Includes (Hull (CheckLe cost) baselineFootprint) candidateFootprint := by
  rw [← exactOrder (CheckLe cost) (checkLe_refl cost) (fun xy yz => checkLe_trans cost xy yz)]
  constructor
  · intro implies lowerLimit lower pass
    let limit : Limit K I demand := fun a l charge => lowerLimit (a,l,charge)
    have lower' : Lower (CheckLe cost) (fun (z : At demand × List (Sigma I) × K) => limit z.1 z.2.1 z.2.2) :=
      fun x y le checked => lower x y le checked
    exact (pass_iff_passes_footprints cost peak targetOps).mp
      (implies limit ((downward_lower cost).mpr lower') ((pass_iff_passes_footprints cost peak sourceOps).mpr pass))
  · intro implies limit down pass
    exact (pass_iff_passes_footprints cost peak targetOps).mpr
      (implies _ ((downward_lower cost).mp down) ((pass_iff_passes_footprints cost peak sourceOps).mp pass))

/-- A separating downward limit exists exactly when a candidate hull covers no baseline footprint. -/
theorem strict_downward_iff {cohort demand peakLimit} :
    (∃ limit, Downward cost limit ∧ Pass cost peak targetOps cohort demand limit peakLimit ∧ ¬ Pass cost peak sourceOps cohort demand limit peakLimit) ↔
      ∃ candidateFootprint, FeasibleFootprints cost peak targetOps cohort demand peakLimit candidateFootprint ∧
        ¬ ∃ baselineFootprint, FeasibleFootprints cost peak sourceOps cohort demand peakLimit baselineFootprint ∧ Includes (Hull (CheckLe cost) candidateFootprint) baselineFootprint := by
  change _ ↔ ∃ footprint, FeasibleFootprints cost peak targetOps cohort demand peakLimit footprint ∧
    ¬ Passes (FeasibleFootprints cost peak sourceOps cohort demand peakLimit) (Hull (CheckLe cost) footprint)
  rw [← strictOrder (CheckLe cost) (checkLe_refl cost)
    (fun first second => checkLe_trans cost first second)]
  constructor
  · rintro ⟨limit, down, pass, rejects⟩
    exact ⟨fun check => limit check.1 check.2.1 check.2.2, (downward_lower cost).mp down,
      (pass_iff_passes_footprints cost peak targetOps).mp pass,
      fun feasible => rejects ((pass_iff_passes_footprints cost peak sourceOps).mpr feasible)⟩
  · rintro ⟨lowerLimit, lower, feasible, rejects⟩
    exact ⟨fun position log charge => lowerLimit (position, log, charge),
      (downward_lower cost).mpr lower, (pass_iff_passes_footprints cost peak targetOps).mpr feasible,
      fun pass => rejects ((pass_iff_passes_footprints cost peak sourceOps).mp pass)⟩

end FootprintOrder

section Heterogeneous

variable {targetOps : Ops K C view V₂ S₂ I M₂}

private theorem pass_of_offers {cohort demand limit peakLimit}
    (transport : ∀ x, (∃ entry, cohort entry ∧ view entry = x) →
      ∀ prescription, sourceOps.allowed x demand prescription →
      (∀ entry, cohort entry → view entry = x →
        PassNode cost sourceOps demand (fun h l charge => limit h l charge ∧ ∀ a, peakLimit = some a → peak.fits charge a)
          (sourceOps.fee x demand prescription) prescription (sourceOps.init entry) cost.zero [] ∧
        (∀ a, peakLimit = some a → Ready cost peak sourceOps entry a demand prescription)) →
      ∃ targetPlan, targetOps.allowed x demand targetPlan ∧ ∀ entry, cohort entry → view entry = x →
        PassNode cost targetOps demand (fun h l charge => limit h l charge ∧ ∀ a, peakLimit = some a → peak.fits charge a)
          (targetOps.fee x demand targetPlan) targetPlan (targetOps.init entry) cost.zero [] ∧
        (∀ a, peakLimit = some a → Ready cost peak targetOps entry a demand targetPlan))
    (pass : Pass cost peak sourceOps cohort demand limit peakLimit) : Pass cost peak targetOps cohort demand limit peakLimit := by
  intro x occupied
  obtain ⟨prescription, allowed, plays⟩ := pass x occupied
  obtain ⟨targetPlan, allowed', plays'⟩ := transport x occupied prescription allowed (fun entry inCohort hx => plays ⟨entry, inCohort⟩ hx)
  exact ⟨targetPlan, allowed', fun entry hx => plays' entry.val entry.property hx⟩

/-- A transport matches checks at the same demand position and public input log. -/
def Transport (sourceOps : Ops K C view V₁ S₁ I M) (targetOps : Ops K C view V₂ S₂ I M₂)
    (cohort : E → Prop) (demand : Demand T C) (limit : Limit K I demand) (peakLimit : Option B)
    (safety : E → B → Prescription V₂ M₂ demand → Prop) : Prop :=
  ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) →
    ∀ sourcePlan, sourceOps.allowed observation demand sourcePlan →
      (∀ entry, cohort entry → view entry = observation →
        PassNode cost sourceOps demand
          (fun position log charge => limit position log charge ∧ ∀ bound, peakLimit = some bound → peak.fits charge bound)
          (sourceOps.fee observation demand sourcePlan) sourcePlan (sourceOps.init entry) cost.zero [] ∧
        (∀ bound, peakLimit = some bound → Ready cost peak sourceOps entry bound demand sourcePlan)) →
      ∃ targetPlan, targetOps.allowed observation demand targetPlan ∧ ∀ entry, cohort entry → view entry = observation →
        PassNode cost targetOps demand (fun _ _ _ => True) (targetOps.fee observation demand targetPlan) targetPlan
          (targetOps.init entry) cost.zero [] ∧
        (∀ position log targetCharge,
          CheckAt cost targetOps demand (targetOps.fee observation demand targetPlan)
            targetPlan (targetOps.init entry) cost.zero [] position log targetCharge →
          ∃ sourceCharge, CheckAt cost sourceOps demand (sourceOps.fee observation demand sourcePlan)
            sourcePlan (sourceOps.init entry) cost.zero [] position log sourceCharge ∧ cost.le targetCharge sourceCharge) ∧
        (∀ bound, peakLimit = some bound → safety entry bound targetPlan)

/-- Matched checks and readiness transport passage to the target offers. -/
theorem pass_transport {cohort demand peakLimit} {limit : Limit K I demand}
    (down : Downward cost limit)
    (offers : Transport cost peak sourceOps targetOps cohort demand limit peakLimit
      (fun entry bound prescription => Ready cost peak targetOps entry bound demand prescription))
    (pass : Pass cost peak sourceOps cohort demand limit peakLimit) : Pass cost peak targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (targetOps := targetOps) _ pass
  intro x occupied prescription allowed plays
  obtain ⟨targetPlan, allowed', matched⟩ := offers x occupied prescription allowed plays
  refine ⟨targetPlan, allowed', fun entry inCohort hx => ?_⟩
  obtain ⟨runs, charges, ready⟩ := matched entry inCohort hx
  have checks := ((passNode_iff_checks cost sourceOps).mp (plays entry inCohort hx).1).2
  refine ⟨(passNode_iff_checks cost targetOps).mpr ⟨runs, fun h l k' ck => ?_⟩, ready⟩
  obtain ⟨charge, ck', le⟩ := charges h l k' ck
  obtain ⟨limit, fits⟩ := checks h l charge ck'
  exact ⟨down h l le limit, fun a eq => peak.fits_le le (fits a eq)⟩

/-- An inductive safety invariant supplies target readiness for transport. -/
theorem pass_transport_safe {cohort demand peakLimit} {limit : Limit K I demand}
    (down : Downward cost limit)
    (offers : Transport cost peak sourceOps targetOps cohort demand limit peakLimit (fun entry bound prescription =>
      SafeFrom (StepBound cost peak targetOps bound) (ReadyAt cost peak targetOps bound demand prescription) (targetOps.init entry)))
    (pass : Pass cost peak sourceOps cohort demand limit peakLimit) : Pass cost peak targetOps cohort demand limit peakLimit := by
  apply pass_transport cost peak down ?_ pass
  intro x occupied prescription allowed plays
  obtain ⟨targetPlan, allowed', matched⟩ := offers x occupied prescription allowed plays
  refine ⟨targetPlan, allowed', fun entry inCohort hx => ?_⟩
  obtain ⟨runs, checks, safe⟩ := matched entry inCohort hx
  exact ⟨runs, checks, fun a eq => (ready_iff_safeFrom cost peak targetOps).mpr (safe a eq)⟩

/-- Translate each lesson into a fixed block and each method into a target method. -/
def Prescription.map (lessonBlock : V₁ → List V₂) (method : ∀ task, M task → M₂ task) :
    (demand : Demand T C) → Prescription V₁ M demand → Prescription V₂ M₂ demand
  | .node _ _ _ _ _ child, (lessons, methods, next) =>
    (lessons.flatMap lessonBlock, fun task taskOffered => method task (methods task taskOffered),
      fun task taskOffered c hc => map lessonBlock method (child task taskOffered c hc) (next task taskOffered c hc))

/-- Translate lessons while retaining every chosen method. -/
abbrev Prescription.mapLessons (lessonBlock : V₁ → List V₂) :=
  Prescription.map (M := M) (C := C) lessonBlock (fun _ => id)

/-- Replacing each lesson with its singleton sequence leaves the prescription unchanged. -/
theorem mapLessons_singleton (demand : Demand T C) (prescription : Prescription V M demand) :
    Prescription.mapLessons (fun lesson => [lesson]) demand prescription = prescription := by
  induction demand with
  | node tags finTags live next finNext child ih =>
    obtain ⟨lessons, f, next⟩ := prescription
    simp [Prescription.mapLessons, Prescription.map, ih]; rfl

private theorem study_simulate {chargeRel : K → K → Prop} {within : K → Prop} {R : S₁ → S₂ → Prop} {f : V₁ → List V₂}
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
private theorem passNode_simulate (inputs : ∀ task, Nonempty (I task))
    {chargeRel : K → K → Prop} {within : K → Prop} {R : S₁ → S₂ → Prop} {f : V₁ → List V₂}
    (methodMap : ∀ task, M task → M₂ task)
    {demand : Demand T C} {limit targetLimit : Limit K I demand} {c c' : At demand → K}
    (down : ∀ {x y}, cost.le x y → within y → within x)
    (checks : ∀ h l charge, limit h l charge → within charge)
    (limits : ∀ h l {charge k'}, chargeRel k' charge → limit h l charge → targetLimit h l k')
    (add : ∀ {x y z w}, chargeRel x y → chargeRel z w → chargeRel (cost.add x z) (cost.add y w))
    (fees : ∀ h, chargeRel (c' h) (c h))
    (learn : ∀ {current nextState a r stepCharge charge z}, R current nextState → sourceOps.learn current a = some (r, stepCharge) →
      within stepCharge → chargeRel z charge → ∃ r' z', Study cost targetOps (f a) nextState z = some (r', z') ∧
        R r r' ∧ chargeRel z' (cost.add charge stepCharge))
    (call : ∀ {current nextState task method i r stepCharge}, R current nextState → sourceOps.call current task method i = some (r, stepCharge) →
      within stepCharge → ∃ r' u', targetOps.call nextState task (methodMap task method) i = some (r', u') ∧ R r r' ∧ chargeRel u' stepCharge)
    {prescription current nextState charge k' log} (related : R current nextState) (relatedCharge : chargeRel k' charge)
    (pass : PassNode cost sourceOps demand limit c prescription current charge log) :
    PassNode cost targetOps demand targetLimit c' (Prescription.map f methodMap demand prescription) nextState k' log := by
  induction demand generalizing current nextState charge k' log with
  | node tags finTags live next finNext child ih =>
    obtain ⟨r, z, fold, calls⟩ := pass
    obtain ⟨task, taskOffered⟩ := live
    obtain ⟨input⟩ := inputs task
    obtain ⟨_, stepCharge, _, check, _⟩ := calls task taskOffered input
    obtain ⟨r', z', fold', rel, le⟩ := study_simulate cost down learn related
      (add relatedCharge (fees .root)) fold (down (cost.le_add_left z stepCharge) (checks _ _ _ check))
    refine ⟨r', z', fold', fun task taskOffered x => ?_⟩
    obtain ⟨s₁, u₁, run, check, children⟩ := calls task taskOffered x
    obtain ⟨s₂, u₂, run', rel', le'⟩ :=
      call rel run (down (cost.le_add_right z u₁) (checks _ _ _ check))
    have total := add le le'
    exact ⟨s₂, u₂, run', limits _ _ total check, fun branch hb => ih task taskOffered branch hb (fun a => checks (.descend task taskOffered branch hb a))
      (fun a => limits (.descend task taskOffered branch hb a))
      (fun a => fees (.descend task taskOffered branch hb a)) rel' total (children branch hb)⟩

/-- Replace lessons by fixed blocks and carry each public offer across.
Charge comparisons must preserve limits and the peak bound. -/
theorem pass_transport_blocks (inputs : ∀ task, Nonempty (I task))
    (methodMap : ∀ task, M task → M₂ task)
    {cohort demand peakLimit} {limit : Limit K I demand} {within : K → Prop} {chargeRel : K → K → Prop}
    {relatedStates : S₁ → S₂ → Prop} {lessonBlock : V₁ → List V₂}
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
    (call : ∀ {sourceState targetState task method input sourceSuccessor stepCharge}, relatedStates sourceState targetState →
      sourceOps.call sourceState task method input = some (sourceSuccessor, stepCharge) →
      within stepCharge →
      ∃ targetSuccessor targetStepCharge, targetOps.call targetState task (methodMap task method) input = some (targetSuccessor, targetStepCharge) ∧
        relatedStates sourceSuccessor targetSuccessor ∧ chargeRel targetStepCharge stepCharge)
    (initial : ∀ entry, cohort entry → relatedStates (sourceOps.init entry) (targetOps.init entry))
    (zero : chargeRel cost.zero cost.zero)
    (offers : ∀ observation, (∃ entry, cohort entry ∧ view entry = observation) → ∀ prescription, sourceOps.allowed observation demand prescription →
      (∀ entry, cohort entry → view entry = observation →
        PassNode cost sourceOps demand (fun position log charge => limit position log charge ∧ ∀ bound, peakLimit = some bound → peak.fits charge bound)
          (sourceOps.fee observation demand prescription) prescription (sourceOps.init entry) cost.zero [] ∧
        (∀ bound, peakLimit = some bound → Ready cost peak sourceOps entry bound demand prescription)) →
      let targetPlan := Prescription.map lessonBlock methodMap demand prescription
      targetOps.allowed observation demand targetPlan ∧ (∀ position, chargeRel (targetOps.fee observation demand targetPlan position) (sourceOps.fee observation demand prescription position)) ∧
        ∀ entry, cohort entry → view entry = observation → ∀ bound, peakLimit = some bound →
          SafeFrom (StepBound cost peak targetOps bound) (ReadyAt cost peak targetOps bound demand targetPlan) (targetOps.init entry))
    (pass : Pass cost peak sourceOps cohort demand limit peakLimit) : Pass cost peak targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (targetOps := targetOps) _ pass
  intro observation occupied prescription allowed plays
  obtain ⟨allowed', fees, ready⟩ := offers observation occupied prescription allowed plays
  refine ⟨_, allowed', fun entry inCohort hx =>
    ⟨?_, fun peakCap eq => (ready_iff_safeFrom cost peak targetOps).mpr (ready entry inCohort hx peakCap eq)⟩⟩
  exact passNode_simulate cost inputs methodMap downward (fun position log charge accepted => checks position log charge accepted.1 accepted.2)
    limits add fees learn call (initial entry inCohort) zero (plays entry inCohort hx).1

end Heterogeneous

/-- A lesson bijection determines usage by inverse image. -/
theorem uses_map (lessonMap : V₁ → V₂) (inverseLesson : V₂ → V₁)
    (left : ∀ lesson, inverseLesson (lessonMap lesson) = lesson)
    (right : ∀ lesson, lessonMap (inverseLesson lesson) = lesson) (methodMap : ∀ task, M task → M₂ task)
    (targetLesson : V₂) (demand : Demand T C) (prescription : Prescription V₁ M demand) :
    Uses targetLesson demand (Prescription.map (fun lesson => [lessonMap lesson]) methodMap demand prescription) ↔
      Uses (inverseLesson targetLesson) demand prescription := by
  induction demand with
  | node tags finTags live next finNext child ih =>
    obtain ⟨lessons, methods, next⟩ := prescription
    have mem : targetLesson ∈ lessons.flatMap (fun lesson => [lessonMap lesson]) ↔ inverseLesson targetLesson ∈ lessons := by
      simp only [List.mem_flatMap, List.mem_singleton]
      exact ⟨fun ⟨lesson, member, eq⟩ => by rw [eq, left]; exact member,
        fun member => ⟨inverseLesson targetLesson, member, (right targetLesson).symm⟩⟩
    simp only [Prescription.map, Uses, mem, ih]

private theorem map_inverse (vertex : V₁ → V₂) (unvertex : V₂ → V₁)
    (vertex_left : ∀ lesson, unvertex (vertex lesson) = lesson)
    (method : ∀ task, M task → M₂ task) (unmethod : ∀ task, M₂ task → M task)
    (method_left : ∀ task chosen, unmethod task (method task chosen) = chosen)
    (demand : Demand T C) (plan : Prescription V₁ M demand) :
    Prescription.map (fun lesson => [unvertex lesson]) unmethod demand
      (Prescription.map (fun lesson => [vertex lesson]) method demand plan) = plan := by
  induction demand with
  | node tags finTags live next finNext child ih =>
    obtain ⟨lessons, methods, continuations⟩ := plan
    simp [Prescription.map, List.flatMap_assoc, vertex_left, method_left, ih]; rfl

variable {targetOps : Ops K C view V₂ S₂ I M₂}

/-- Bijections on lessons, states, and methods preserve the complete offer semantics. -/
structure Renaming (sourceOps : Ops K C view V₁ S₁ I M) (targetOps : Ops K C view V₂ S₂ I M₂) where
  vertex : V₁ → V₂
  unvertex : V₂ → V₁
  vertex_left : ∀ lesson, unvertex (vertex lesson) = lesson
  vertex_right : ∀ lesson, vertex (unvertex lesson) = lesson
  state : S₁ → S₂
  unstate : S₂ → S₁
  state_left : ∀ current, unstate (state current) = current
  state_right : ∀ current, state (unstate current) = current
  method : ∀ task, M task → M₂ task
  unmethod : ∀ task, M₂ task → M task
  method_left : ∀ task chosen, unmethod task (method task chosen) = chosen
  method_right : ∀ task chosen, method task (unmethod task chosen) = chosen
  init : ∀ entry, targetOps.init entry = state (sourceOps.init entry)
  front : ∀ current lesson, targetOps.front (state current) (vertex lesson) ↔ sourceOps.front current lesson
  learn : ∀ current lesson, targetOps.learn (state current) (vertex lesson) =
    (sourceOps.learn current lesson).map (fun (nextState, charge) => (state nextState, charge))
  call : ∀ current task chosen input, targetOps.call (state current) task (method task chosen) input =
    (sourceOps.call current task chosen input).map (fun (nextState, charge) => (state nextState, charge))
  allowed : ∀ observation demand prescription,
    targetOps.allowed observation demand (Prescription.map (fun lesson => [vertex lesson]) method demand prescription) ↔
      sourceOps.allowed observation demand prescription
  fee : ∀ observation demand prescription position,
    targetOps.fee observation demand (Prescription.map (fun lesson => [vertex lesson]) method demand prescription) position =
      sourceOps.fee observation demand prescription position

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
  call current task f i := by
    have h := r.call (r.unstate current) task (r.unmethod task f) i
    rw [r.state_right, r.method_right] at h
    rw [h]
    cases sourceOps.call (r.unstate current) task (r.unmethod task f) i <;> simp [r.state_left]
  allowed x demand prescription := by
    have h := (r.allowed x demand (Prescription.map (fun a => [r.unvertex a]) r.unmethod demand prescription)).symm
    rwa [map_inverse _ _ r.vertex_right _ _ r.method_right] at h
  fee x demand prescription h := by
    have eq := (r.fee x demand (Prescription.map (fun a => [r.unvertex a]) r.unmethod demand prescription) h).symm
    rwa [map_inverse _ _ r.vertex_right _ _ r.method_right] at eq

private theorem Renaming.reach (r : Renaming sourceOps targetOps) {entry peakLimit current} (h : Reach cost peak sourceOps entry peakLimit current) :
    Reach cost peak targetOps entry peakLimit (r.state current) := by
  induction h with
  | start => rw [← r.init]; exact .start
  | step _ transition ih =>
    obtain ⟨charge, fits, action⟩ := transition
    refine .step ih ⟨charge, fits, ?_⟩
    rcases action with ⟨a, front, learn⟩ | ⟨task, f, i, call⟩
    · exact .inl ⟨r.vertex a, (r.front _ _).mpr front, by rw [r.learn, learn]; rfl⟩
    · exact .inr ⟨task, r.method task f, i, by rw [r.call, call]; rfl⟩

private theorem Renaming.passNode (r : Renaming sourceOps targetOps) {demand prescription current charge log} {limit : Limit K I demand} {c : At demand → K}
    (pass : PassNode cost sourceOps demand limit c prescription current charge log) :
    PassNode cost targetOps demand limit c (Prescription.map (fun a => [r.vertex a]) r.method demand prescription) (r.state current) charge log := by
  induction demand generalizing current charge log with
  | node tags finTags live next finNext child ih =>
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
      obtain ⟨s₂, stepCharge, run, check, children⟩ := calls task taskOffered input
      exact ⟨r.state s₂, stepCharge, by
        change targetOps.call (r.state s₁) task (r.method task (prescription.2.1 task taskOffered)) input = _
        rw [r.call, run]
        rfl, check, fun branch hb => ih task taskOffered branch hb (children branch hb)⟩⟩

private theorem Renaming.pass (r : Renaming sourceOps targetOps) {cohort demand limit peakLimit}
    (pass : Pass cost peak sourceOps cohort demand limit peakLimit) : Pass cost peak targetOps cohort demand limit peakLimit := by
  apply pass_of_offers cost peak (targetOps := targetOps) _ pass
  intro x _ prescription allowed run
  refine ⟨_, (r.allowed x demand prescription).mpr allowed, fun entry inCohort hx => ?_⟩
  obtain ⟨node, ready⟩ := run entry inCohort hx
  constructor
  · rw [funext (r.fee x demand prescription), r.init]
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
theorem pass_bijection_equiv (bijection : Renaming sourceOps targetOps) {cohort demand limit peakLimit} :
    Pass cost peak sourceOps cohort demand limit peakLimit ↔ Pass cost peak targetOps cohort demand limit peakLimit :=
  ⟨Renaming.pass cost peak bijection, Renaming.pass cost peak bijection.reverse⟩

/-- A renaming gives mutual dominance over any family of tests. -/
theorem pass_bijection_tie (bijection : Renaming sourceOps targetOps) (cohort : Q → E → Prop) (demand : Q → Demand T C)
    (limit : (query : Q) → Limit K I (demand query)) (peakLimit : Q → Option B) :
    let sourcePass := fun query => Pass cost peak sourceOps (cohort query) (demand query) (limit query) (peakLimit query)
    let targetPass := fun query => Pass cost peak targetOps (cohort query) (demand query) (limit query) (peakLimit query)
    sourcePass ≽ targetPass ∧ targetPass ≽ sourcePass :=
  dominates_antisymm_iff.mpr (fun _ => pass_bijection_equiv cost peak bijection)

end Transport

end Comparison
