import SkillModel

/-! A prerequisite relaxation certificate for curricula starting from empty mastery. -/

set_option autoImplicit false

namespace SkillModel

open Order Comparison Contracts

variable {Display Program Key Cue : Type}
  {computation : Computation Display Program Key} {weights : Weights}
  {old new : Curriculum Program Cue}

/-- A pure order relaxation preserves readiness if the new predecessor state
suffices at every cap at which the old prerequisite cone was learnable. -/
structure OrderRelaxation (computation : Computation Display Program Key) (weights : Weights)
    (old new : Curriculum Program Cue) : Prop where
  sameVertices : ∀ program, program ∈ old.vertices ↔ program ∈ new.vertices
  sameIndex : ∀ cue program, old.indexed cue program ↔ new.indexed cue program
  before_subset : ∀ prior program, new.before prior program → old.before prior program
  prior_fits : ∀ program ∈ old.vertices, ∀ cap,
    (∀ lesson, lesson = program ∨ old.before lesson program →
      Fits computation weights (fun prior => old.before prior lesson) lesson cap) →
    Fits computation weights (fun prior => new.before prior program) program cap

/-- Deleting just a cover pair passes the relaxation certificate exactly when
that cover is not peak-enabling. The edit is on the strict order itself. -/
theorem orderRelaxation_iff_not_enablesPeak_of_delete_cover {prereq target : Program}
    (cover : Cover old.toMasteryDAG prereq target)
    (sameVertices : ∀ program, program ∈ old.vertices ↔ program ∈ new.vertices)
    (sameIndex : ∀ cue program, old.indexed cue program ↔ new.indexed cue program)
    (deleted : ∀ prior program, new.before prior program ↔
      old.before prior program ∧ ¬ (prior = prereq ∧ program = target)) :
    OrderRelaxation computation weights old new ↔
      ¬ EnablesPeak computation weights old.toMasteryDAG prereq target := by
  have targetPrior : (fun prior => new.before prior target) =
      (fun prior => old.before prior target ∧ prior ≠ prereq) := by
    funext prior
    exact propext (by simp [deleted])
  constructor
  · intro relax enabled
    obtain ⟨_, cap, fits, fails, ancestorsFit⟩ := enabled
    apply fails
    rw [← targetPrior]
    apply relax.prior_fits target (old.ends _ _ cover.1).2 cap
    rintro lesson (rfl | before)
    · exact fits
    · exact ancestorsFit lesson before
  · intro notEnabled
    refine ⟨sameVertices, sameIndex, fun prior program before => ((deleted prior program).mp before).1, ?_⟩
    intro program _ cap coneFits
    by_cases isTarget : program = target
    · subst program
      rw [targetPrior]
      apply Classical.byContradiction
      intro fails
      exact notEnabled ⟨cover, cap, coneFits target (.inl rfl), fails,
        fun lesson before => coneFits lesson (.inr before)⟩
    · have samePrior : (fun prior => new.before prior program) = (fun prior => old.before prior program) := by
        funext prior
        exact propext (by simp [deleted, isTarget])
      rw [samePrior]
      exact coneFits program (.inl rfl)

variable {Entrant Tag Continuation : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display)

local notation "ops " curriculum => compile (toPortCandidate (Entrant := Entrant)
  computation weights curriculum cueOf ports)

local notation "courseOps " curriculum " from " init => compile (toPortCandidate (Entrant := Entrant)
  computation weights curriculum cueOf ports init)

private theorem emptyIdeal (curriculum : Curriculum Program Cue) :
    Ideal curriculum.toMasteryDAG (fun _ => False) :=
  ⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩

private theorem priorIdeal (curriculum : Curriculum Program Cue) (program : Program) :
    Ideal curriculum.toMasteryDAG (fun prior => curriculum.before prior program) :=
  ⟨fun _ prior => (curriculum.ends _ _ prior).1, fun _ _ before prior => curriculum.trans _ _ _ before prior⟩

theorem ideal_of_included_vertices
    (includes : ∀ program, program ∈ old.vertices → program ∈ new.vertices)
    (predecessors : ∀ program ∈ old.vertices, ∀ prior,
      new.before prior program → old.before prior program)
    {mastered : MasteryState Program} (ideal : Ideal old.toMasteryDAG mastered) :
    Ideal new.toMasteryDAG mastered :=
  ⟨fun program known => includes program (ideal.1 program known),
    fun prior program before known => ideal.2 prior program (predecessors program (ideal.1 program known) prior before) known⟩


/-- Preserve a passing prescription and its charges when new prerequisites
do not enter the old vertices and retrieval agrees on those vertices. -/
theorem passNode_of_included_vertices
    (includes : ∀ program, program ∈ old.vertices → program ∈ new.vertices)
    (noNewPredecessors : ∀ program ∈ old.vertices, ∀ prior,
      new.before prior program → old.before prior program)
    (sameIndex : ∀ cue program, program ∈ old.vertices →
      (old.indexed cue program ↔ new.indexed cue program))
    {init : Entrant → MasteryState Program}
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan current charge log}
    (h : PassNode SkillCost.orderedCost (courseOps old from init) demand limit plan current charge log) :
    PassNode SkillCost.orderedCost (courseOps new from init) demand limit plan current charge log := by
  have transportIdeal {state} (ideal : Ideal old.toMasteryDAG state) :=
    ideal_of_included_vertices includes noNewPredecessors ideal
  have learn
      {mastered nextState : MasteryState Program} {lesson : Program} {charge : SkillCost}
      (learned : (courseOps old from init).learn mastered lesson = some (nextState, charge)) :
      (courseOps new from init).learn mastered lesson = some (nextState, charge) := by
    obtain ⟨effort, ⟨ideal, ⟨member, fresh, predecessors⟩, sameState, sameEffort⟩, sameCharge⟩ :=
      (exact_toPortCandidate_learn computation weights old cueOf ports init).mp learned
    exact (exact_toPortCandidate_learn computation weights new cueOf ports init).mpr
      ⟨effort, ⟨transportIdeal ideal, ⟨includes lesson member, fresh,
        fun prior before => predecessors prior (noNewPredecessors lesson member prior before)⟩, sameState, sameEffort⟩, sameCharge⟩
  have call
      {mastered : MasteryState Program} {tag : Tag} {method : Method Program}
      {input : Input tag} {charge : SkillCost}
      (called : (courseOps old from init).call mastered tag method input = some charge) :
      (courseOps new from init).call mastered tag method input = some charge := by
    obtain ⟨licensed, output, trace, visits, played, accepted, priced⟩ :=
      (exact_toPortCandidate_call computation weights old cueOf ports init).mp called
    have access (cue : Cue) (program : Program) :
        (mastered program ∧ old.indexed cue program) ↔ (mastered program ∧ new.indexed cue program) :=
      and_congr_right (fun known => sameIndex cue program (licensed.1.1 program known))
    have invariant := state_invariance computation weights cueOf ports
      licensed.1 (transportIdeal licensed.1) (fun _ => Iff.rfl) access
    apply (exact_toPortCandidate_call computation weights new cueOf ports init).mpr
    refine ⟨?_, output, trace, visits, played, accepted, priced.trans (invariant.2.2.2.2.2.1 _ _ _)⟩
    refine ⟨transportIdeal licensed.1, licensed.2.1, ?_⟩
    intro queue member
    obtain ⟨nonempty, indexed⟩ := licensed.2.2 queue member
    exact ⟨nonempty, fun program inQueue => (access _ _).mp (indexed program inQueue)⟩
  have study
      {lessons : List Program} {current studied : MasteryState Program} {charge total : SkillCost}
      (h : Study SkillCost.orderedCost (courseOps old from init) lessons current charge = some (studied, total)) :
      Study SkillCost.orderedCost (courseOps new from init) lessons current charge = some (studied, total) := by
    induction lessons generalizing current charge with
    | nil => exact h
    | cons lesson tail ih =>
      rw [study_cons] at h ⊢
      cases learned : (courseOps old from init).learn current lesson with
      | none => simp [learned] at h
      | some result =>
        obtain ⟨nextState, lessonCharge⟩ := result
        rw [learned] at h
        rw [learn learned]
        exact ih h
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, fold, calls⟩ := h
    refine ⟨studied, total, study fold, ?_⟩
    intro task offered input
    obtain ⟨callCharge, called, check, children⟩ := calls task offered input
    exact ⟨callCharge, call called, check,
      fun branch available => ih task offered branch available (children branch available)⟩

private theorem study_ideal_and_members {init : Entrant → MasteryState Program} {lessons : List Program} {current studied : MasteryState Program}
    {charge total : SkillCost}
    (h : Study SkillCost.orderedCost (courseOps old from init) lessons current charge = some (studied, total))
    (ideal : Ideal old.toMasteryDAG current) :
    Ideal old.toMasteryDAG studied ∧
      ∀ program, studied program ↔ current program ∨ program ∈ lessons := by
  induction lessons generalizing current charge with
  | nil =>
    cases h
    exact ⟨ideal, fun program => by simp⟩
  | cons lesson tail ih =>
    rw [study_cons] at h
    cases learned : (courseOps old from init).learn current lesson with
    | none => simp [learned] at h
    | some result =>
      obtain ⟨nextState, lessonCharge⟩ := result
      rw [learned] at h
      obtain ⟨_, ⟨_, front, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn computation weights old cueOf ports _).mp learned
      have nextIdeal := (attain_front_iff_ideal _).mp (.step ((attain_front_iff_ideal _).mpr ideal) front)
      obtain ⟨studiedIdeal, known⟩ := ih h nextIdeal
      exact ⟨studiedIdeal, fun program => (known program).trans (by simp [gain, or_assoc])⟩

/-- The initial mastery and lessons used by a successful play form an ideal. -/
theorem passNode_uses_ideal
    {init : Entrant → MasteryState Program} {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan current charge log}
    (h : PassNode SkillCost.orderedCost (courseOps old from init) demand limit plan current charge log)
    (ideal : Ideal old.toMasteryDAG current) :
    Ideal old.toMasteryDAG (fun program => current program ∨ Uses program demand plan) := by
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, fold, calls⟩ := h
    obtain ⟨studiedIdeal, known⟩ := study_ideal_and_members cueOf ports fold ideal
    obtain ⟨lessons, methods, plans⟩ := plan
    have nextIdeal task offered branch available :
        Ideal old.toMasteryDAG (fun program => studied program ∨
          Uses program (child task offered branch available) (plans task offered branch available)) := by
      obtain ⟨input⟩ := (tasks task).inhabited
      obtain ⟨_, _, _, children⟩ := calls task offered input
      exact ih task offered branch available (children branch available) studiedIdeal
    have used program :
        (current program ∨ Uses program (.node tags live next child) (lessons, methods, plans)) ↔
          studied program ∨ ∃ task offered branch available,
            Uses program (child task offered branch available) (plans task offered branch available) := by
      simp only [Uses, known, or_assoc]
    constructor
    · intro program h
      rcases (used program).mp h with mastered | ⟨task, offered, branch, available, usedChild⟩
      · exact studiedIdeal.1 program mastered
      · exact (nextIdeal task offered branch available).1 program (.inr usedChild)
    · intro prior program before h
      apply (used prior).mpr
      rcases (used program).mp h with mastered | ⟨task, offered, branch, available, usedChild⟩
      · exact .inl (studiedIdeal.2 prior program before mastered)
      · rcases (nextIdeal task offered branch available).2 prior program before (.inr usedChild) with knownPrior | usedPrior
        · exact .inl knownPrior
        · exact .inr ⟨task, offered, branch, available, usedPrior⟩

private theorem union_ideal {first second : MasteryState Program}
    (firstIdeal : Ideal old.toMasteryDAG first) (secondIdeal : Ideal old.toMasteryDAG second) :
    Ideal old.toMasteryDAG (fun program => first program ∨ second program) :=
  ⟨fun program known => known.elim (firstIdeal.1 program) (secondIdeal.1 program),
    fun prior program before known =>
      known.imp (firstIdeal.2 prior program before) (secondIdeal.2 prior program before)⟩

private theorem reach_union {init : Entrant → MasteryState Program} {entry : Entrant} {cap : Nat}
    (initialIdeal : Ideal old.toMasteryDAG (init entry)) {goal : MasteryState Program}
    (ideal : Ideal old.toMasteryDAG goal)
    (fits : ∀ program, goal program → ¬ init entry program →
      Fits computation weights (fun prior => init entry prior ∨ old.before prior program) program cap) :
    Reach SkillCost.orderedCost SkillCost.peakBound (courseOps old from init) entry cap
      (fun program => init entry program ∨ goal program) := by
  have attained := (attain_front_iff_ideal _).mpr ideal
  clear ideal
  induction attained with
  | start =>
    rw [show (fun program => init entry program ∨ False) = init entry from
      funext fun program => or_false _]
    exact .start
  | @step state lesson attained front ih =>
    let current : MasteryState Program := fun program => init entry program ∨ state program
    have reached := ih (fun lesson known => fits lesson (.inl known))
    by_cases already : init entry lesson
    · have unchanged : (fun program => init entry program ∨ gain state lesson program) = current := by
        funext program
        apply propext
        exact ⟨fun h => h.elim Or.inl (fun gained =>
          gained.elim Or.inr (fun same => Or.inl (same ▸ already))),
          fun h => h.imp id Or.inl⟩
      rw [unchanged]
      exact reached
    · have frontier : Front old.toMasteryDAG current lesson :=
        ⟨front.1, fun h => h.elim already front.2.1,
          fun prior before => .inr (front.2.2 prior before)⟩
      have fitsCurrent : Fits computation weights current lesson cap :=
        Nat.le_trans (measure_antitone computation weights
          (fun program h => h.imp id (front.2.2 program)) _).2 (fits lesson (.inr rfl) already)
      have nextState : (fun program => init entry program ∨ gain state lesson program) = gain current lesson := by
        funext program
        exact propext or_assoc.symm
      rw [nextState]
      exact .step reached ⟨lesson, SkillCost.studyCharge (study computation weights current lesson),
        fitsCurrent, frontier, (exact_toPortCandidate_learn computation weights old cueOf ports init).mpr
          ⟨_, ⟨union_ideal initialIdeal ((attain_front_iff_ideal _).mp attained), frontier, rfl, rfl⟩, rfl⟩⟩

/-- For a plan whose used lessons form an ideal together with initial mastery,
readiness is exactly fit at the initial mastery plus each lesson's strict predecessors. -/
theorem ready_iff_initial_and_prior_fits {init : Entrant → MasteryState Program} {entry : Entrant}
    {cap : Nat} {demand : Demand Tag Continuation} {plan}
    (initialIdeal : Ideal old.toMasteryDAG (init entry))
    (usedIdeal : Ideal old.toMasteryDAG (fun program => init entry program ∨ Uses program demand plan)) :
    Ready SkillCost.orderedCost SkillCost.peakBound (courseOps old from init) entry cap demand plan ↔
      ∀ program, Uses program demand plan → ¬ init entry program →
        Fits computation weights (fun prior => init entry prior ∨ old.before prior program) program cap := by
  have frontFits := ready_iff_front_fits computation weights old cueOf ports init entry initialIdeal cap demand plan
  dsimp only at frontFits
  rw [frontFits]
  constructor
  · intro ready
    have inductionStep {state : MasteryState Program} (attained : Attain (Front old.toMasteryDAG) state) :
        (∀ program, state program → init entry program ∨ Uses program demand plan) →
        ∀ program, state program → ¬ init entry program →
          Fits computation weights (fun prior => init entry prior ∨ old.before prior program) program cap := by
      induction attained with
      | start => exact fun _ _ h => h.elim
      | @step state lesson _ front ih =>
        intro allUsed program learned fresh
        have earlierFits := ih (fun earlier known => allUsed earlier (.inl known))
        rcases learned with known | rfl
        · exact earlierFits program known fresh
        have reached := reach_union cueOf ports initialIdeal (priorIdeal old program)
          (fun prior before => earlierFits prior (front.2.2 prior before))
        have used := (allUsed program (.inr rfl)).resolve_left fresh
        exact ready program _ used reached
          ⟨front.1, fun h => h.elim fresh (old.irrefl program), fun _ before => .inr before⟩
    exact fun program used fresh =>
      inductionStep ((attain_front_iff_ideal _).mpr usedIdeal) (fun _ h => h) program (.inr used) fresh
  · intro fits program mastered used reached front
    have includesInitial : ∀ item, init entry item → mastered item := by
      clear front
      induction reached with
      | start => exact fun _ h => h
      | step _ transition ih =>
        obtain ⟨lesson, charge, _, _, learned⟩ := transition
        obtain ⟨_, ⟨_, _, rfl, _⟩, _⟩ :=
          (exact_toPortCandidate_learn computation weights old cueOf ports init).mp learned
        exact fun item known => .inl (ih item known)
    exact Nat.le_trans (measure_antitone computation weights
      (fun prior h => h.elim (includesInitial prior) (front.2.2 prior)) _).2
      (fits program used (fun known => front.2.1 (includesInitial program known)))

/-- A successful play supplies the ideal hypothesis for the exact readiness test. -/
theorem ready_iff_initial_and_prior_fits_of_passNode
    {init : Entrant → MasteryState Program} {entry : Entrant} {cap : Nat}
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand} {plan charge log}
    (initialIdeal : Ideal old.toMasteryDAG (init entry))
    (played : PassNode SkillCost.orderedCost (courseOps old from init) demand limit plan (init entry) charge log) :
    Ready SkillCost.orderedCost SkillCost.peakBound (courseOps old from init) entry cap demand plan ↔
      ∀ program, Uses program demand plan → ¬ init entry program →
        Fits computation weights (fun prior => init entry prior ∨ old.before prior program) program cap :=
  ready_iff_initial_and_prior_fits cueOf ports initialIdeal
    (passNode_uses_ideal cueOf ports played initialIdeal)

/-- Relaxing the order under the certificate preserves every passing shared-port
test, including all continuations and readiness at off-path reachable states. -/
theorem OrderRelaxation.portDominates (relax : OrderRelaxation computation weights old new)
    {Observation : Type} {view : Entrant → Observation}
    {tests : (Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit SkillCost Input demand → Option Nat → Prop} :
    PortDominates SkillCost.orderedCost SkillCost.peakBound (view := view)
      (toPortCandidate computation weights new cueOf ports)
      (toPortCandidate computation weights old cueOf ports) tests := by
  rintro ⟨cohort, demand, limit, cap⟩ ⟨admitted, pass⟩
  refine ⟨admitted, ?_⟩
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops old) cohort demand limit cap at pass
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops new) cohort demand limit cap
  intro observation occupied
  obtain ⟨plan, offers⟩ := pass observation occupied
  refine ⟨plan, fun entry observed => ?_⟩
  obtain ⟨played, ready⟩ := offers entry observed
  refine ⟨passNode_of_included_vertices cueOf ports
    (fun program => (relax.sameVertices program).mp)
    (fun program _ prior => relax.before_subset prior program)
    (fun cue program _ => relax.sameIndex cue program) played, ?_⟩
  intro bound eq
  have unionIdeal := passNode_uses_ideal cueOf ports played (emptyIdeal old)
  have ideal : Ideal old.toMasteryDAG (fun program => Uses program demand plan) := by
    change Ideal old.toMasteryDAG (fun program => False ∨ Uses program demand plan) at unionIdeal
    simpa only [false_or] using unionIdeal
  have oldFits program (used : Uses program demand plan) :
      Fits computation weights (fun prior => old.before prior program) program bound := by
    have fits := (ready_iff_initial_and_prior_fits cueOf ports (emptyIdeal old) unionIdeal).mp
      (ready bound eq) program used (fun h => h)
    change Fits computation weights (fun prior => False ∨ old.before prior program) program bound at fits
    simpa only [false_or] using fits
  apply (ready_iff_front_fits computation weights new cueOf ports _ entry.val (emptyIdeal new) bound demand plan).mpr
  intro lesson mastered used _ front
  apply front_fits_of_prior_fits computation weights new.toMasteryDAG front
  apply relax.prior_fits lesson (ideal.1 lesson used) bound
  rintro prior (rfl | before)
  · exact oldFits _ used
  · exact oldFits prior (ideal.2 prior lesson before used)

end SkillModel
