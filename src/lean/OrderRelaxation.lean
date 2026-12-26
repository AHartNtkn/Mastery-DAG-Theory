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
  (cueOf : Tag → Cue) (final : Tag → Bool) (ports : ∀ tag, Port (tasks tag) Display Display)

local notation "ops " curriculum => compile (toPortCandidate (Entrant := Entrant)
  computation weights curriculum cueOf final ports)

private theorem emptyIdeal (curriculum : Curriculum Program Cue) :
    Ideal curriculum.toMasteryDAG (fun _ => False) :=
  ⟨fun _ h => h.elim, fun _ _ _ h => h.elim⟩

private theorem priorIdeal (curriculum : Curriculum Program Cue) (program : Program) :
    Ideal curriculum.toMasteryDAG (fun prior => curriculum.before prior program) :=
  ⟨fun _ prior => (curriculum.ends _ _ prior).1, fun _ _ before prior => curriculum.trans _ _ _ before prior⟩

private theorem OrderRelaxation.ideal (relax : OrderRelaxation computation weights old new)
    {mastered : MasteryState Program} (ideal : Ideal old.toMasteryDAG mastered) :
    Ideal new.toMasteryDAG mastered :=
  ⟨fun program known => (relax.sameVertices program).mp (ideal.1 program known),
    fun prior program before known => ideal.2 prior program (relax.before_subset prior program before) known⟩

private theorem OrderRelaxation.learn (relax : OrderRelaxation computation weights old new)
    {mastered nextState : MasteryState Program} {lesson : Program} {charge : SkillCost}
    (learned : (ops old).learn mastered lesson = some (nextState, charge)) :
    (ops new).learn mastered lesson = some (nextState, charge) := by
  obtain ⟨effort, ⟨ideal, ⟨member, fresh, predecessors⟩, sameState, sameEffort⟩, sameCharge⟩ :=
    (exact_toPortCandidate_learn computation weights old cueOf final ports _).mp learned
  exact (exact_toPortCandidate_learn computation weights new cueOf final ports _).mpr
    ⟨effort, ⟨relax.ideal ideal, ⟨(relax.sameVertices lesson).mp member, fresh,
      fun prior before => predecessors prior (relax.before_subset prior lesson before)⟩, sameState, sameEffort⟩, sameCharge⟩

private theorem OrderRelaxation.call (relax : OrderRelaxation computation weights old new)
    {mastered : MasteryState Program} {tag : Tag} {method : Method Program}
    {input : Input tag} {charge : SkillCost}
    (called : (ops old).call mastered tag method input = some charge) :
    (ops new).call mastered tag method input = some charge := by
  obtain ⟨licensed, output, trace, visits, played, accepted, priced⟩ :=
    (exact_toPortCandidate_call computation weights old cueOf final ports _).mp called
  have access (cue : Cue) (program : Program) :
      (mastered program ∧ old.indexed cue program) ↔ (mastered program ∧ new.indexed cue program) :=
    and_congr_right (fun _ => relax.sameIndex cue program)
  have sameFull : full old.toMasteryDAG = full new.toMasteryDAG :=
    funext fun program => propext (relax.sameVertices program)
  have invariant := state_invariance computation weights cueOf final ports
    licensed.1 (relax.ideal licensed.1) (fun _ => Iff.rfl) access
  apply (exact_toPortCandidate_call computation weights new cueOf final ports _).mpr
  refine ⟨?_, output, trace, visits, played, accepted, priced.trans (invariant.2.2.2.2.2.1 _ _ _)⟩
  refine ⟨relax.ideal licensed.1, fun h => (licensed.2.1 h).trans sameFull, licensed.2.2.1, ?_⟩
  intro queue member
  obtain ⟨nonempty, indexed⟩ := licensed.2.2.2 queue member
  exact ⟨nonempty, fun program inQueue => (access _ _).mp (indexed program inQueue)⟩

private theorem OrderRelaxation.study (relax : OrderRelaxation computation weights old new)
    {lessons : List Program} {current studied : MasteryState Program} {charge total : SkillCost}
    (h : Study SkillCost.orderedCost (ops old) lessons current charge = some (studied, total)) :
    Study SkillCost.orderedCost (ops new) lessons current charge = some (studied, total) := by
  induction lessons generalizing current charge with
  | nil => exact h
  | cons lesson tail ih =>
    rw [study_cons] at h ⊢
    cases learned : (ops old).learn current lesson with
    | none => simp [learned] at h
    | some result =>
      obtain ⟨nextState, lessonCharge⟩ := result
      rw [learned] at h
      rw [relax.learn cueOf final ports learned]
      exact ih h

private theorem OrderRelaxation.passNode (relax : OrderRelaxation computation weights old new)
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan current charge log}
    (h : PassNode SkillCost.orderedCost (ops old) demand limit plan current charge log) :
    PassNode SkillCost.orderedCost (ops new) demand limit plan current charge log := by
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, fold, calls⟩ := h
    refine ⟨studied, total, relax.study cueOf final ports fold, ?_⟩
    intro task offered input
    obtain ⟨callCharge, called, check, children⟩ := calls task offered input
    exact ⟨callCharge, relax.call cueOf final ports called, check,
      fun branch available => ih task offered branch available (children branch available)⟩

private theorem study_ideal_and_members {lessons : List Program} {current studied : MasteryState Program}
    {charge total : SkillCost}
    (h : Study SkillCost.orderedCost (ops old) lessons current charge = some (studied, total))
    (ideal : Ideal old.toMasteryDAG current) :
    Ideal old.toMasteryDAG studied ∧
      ∀ program, studied program ↔ current program ∨ program ∈ lessons := by
  induction lessons generalizing current charge with
  | nil =>
    cases h
    exact ⟨ideal, fun program => by simp⟩
  | cons lesson tail ih =>
    rw [study_cons] at h
    cases learned : (ops old).learn current lesson with
    | none => simp [learned] at h
    | some result =>
      obtain ⟨nextState, lessonCharge⟩ := result
      rw [learned] at h
      obtain ⟨_, ⟨_, front, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn computation weights old cueOf final ports _).mp learned
      have nextIdeal := (attain_front_iff_ideal _).mp (.step ((attain_front_iff_ideal _).mpr ideal) front)
      obtain ⟨studiedIdeal, known⟩ := ih h nextIdeal
      exact ⟨studiedIdeal, fun program => (known program).trans (by simp [gain, or_assoc])⟩

-- A passing subtree adds a union of ideals, one for each possible continuation.
private theorem passNode_uses_ideal
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan current charge log}
    (h : PassNode SkillCost.orderedCost (ops old) demand limit plan current charge log)
    (ideal : Ideal old.toMasteryDAG current) :
    Ideal old.toMasteryDAG (fun program => current program ∨ Uses program demand plan) := by
  induction demand generalizing current charge log with
  | node tags live next child ih =>
    obtain ⟨studied, total, fold, calls⟩ := h
    obtain ⟨studiedIdeal, known⟩ := study_ideal_and_members cueOf final ports fold ideal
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

private theorem attain_reach (curriculum : Curriculum Program Cue) (entry : Entrant) (cap : Nat)
    {mastered : MasteryState Program}
    (attained : Attain (fun state lesson => Front curriculum.toMasteryDAG state lesson ∧
      Fits computation weights state lesson cap) mastered) :
    Reach SkillCost.orderedCost SkillCost.peakBound (ops curriculum) entry cap mastered := by
  have auxiliary : Ideal curriculum.toMasteryDAG mastered ∧
      Reach SkillCost.orderedCost SkillCost.peakBound (ops curriculum) entry cap mastered := by
    induction attained with
    | start => exact ⟨emptyIdeal curriculum, .start⟩
    | @step state lesson _ feasible ih =>
      refine ⟨(attain_front_iff_ideal _).mp (.step ((attain_front_iff_ideal _).mpr ih.1) feasible.1), ?_⟩
      exact .step ih.2 ⟨lesson, SkillCost.studyCharge (study computation weights state lesson), feasible.2, feasible.1,
        (exact_toPortCandidate_learn computation weights curriculum cueOf final ports _).mpr
          ⟨_, ⟨ih.1, feasible.1, rfl, rfl⟩, rfl⟩⟩
  exact auxiliary.2

-- Readiness can test a used lesson with just its predecessors, once those
-- predecessors have themselves passed the same test in prerequisite order.
private theorem used_prior_fits {demand : Demand Tag Continuation} {plan entry cap}
    (ideal : Ideal old.toMasteryDAG (fun program => Uses program demand plan))
    (ready : Ready SkillCost.orderedCost SkillCost.peakBound (ops old) entry cap demand plan) :
    ∀ program, Uses program demand plan →
      Fits computation weights (fun prior => old.before prior program) program cap := by
  have inductionStep {state : MasteryState Program} (attained : Attain (Front old.toMasteryDAG) state) :
      (∀ program, state program → Uses program demand plan) →
      ∀ program, state program → Fits computation weights (fun prior => old.before prior program) program cap := by
    induction attained with
    | start => exact fun _ _ h => h.elim
    | @step state lesson _ front ih =>
      intro allUsed program learned
      have earlierFits := ih (fun earlier known => allUsed earlier (.inl known))
      rcases learned with known | rfl
      · exact earlierFits program known
      have reached := attain_reach cueOf final ports old entry cap
        (attain_fits_of_cone_fits computation weights old.toMasteryDAG (priorIdeal old program)
          (fun prior before => earlierFits prior (front.2.2 prior before)))
      exact (ready_iff_front_fits computation weights old cueOf final ports _ entry (emptyIdeal old) cap demand plan).mp
        ready program _ (allUsed program (.inr rfl)) reached
        ⟨front.1, old.irrefl program, fun _ before => before⟩
  exact inductionStep ((attain_front_iff_ideal _).mpr ideal) (fun _ h => h)

/-- Relaxing the order under the certificate preserves every passing shared-port
test, including all continuations and readiness at off-path reachable states. -/
theorem OrderRelaxation.portDominates (relax : OrderRelaxation computation weights old new)
    {Observation : Type} {view : Entrant → Observation}
    {tests : (Entrant → Prop) → (demand : Demand Tag Continuation) →
      Limit SkillCost Input demand → Option Nat → Prop} :
    PortDominates SkillCost.orderedCost SkillCost.peakBound (view := view)
      (toPortCandidate computation weights new cueOf final ports)
      (toPortCandidate computation weights old cueOf final ports) tests := by
  rintro ⟨cohort, demand, limit, cap⟩ ⟨admitted, pass⟩
  refine ⟨admitted, ?_⟩
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops old) cohort demand limit cap at pass
  change Pass SkillCost.orderedCost SkillCost.peakBound (view := view) (ops new) cohort demand limit cap
  intro observation occupied
  obtain ⟨plan, offers⟩ := pass observation occupied
  refine ⟨plan, fun entry observed => ?_⟩
  obtain ⟨played, ready⟩ := offers entry observed
  refine ⟨relax.passNode cueOf final ports played, ?_⟩
  intro bound eq
  change PassNode SkillCost.orderedCost (ops old) demand _ plan (fun _ => False) _ _ at played
  have ideal : Ideal old.toMasteryDAG (fun program => Uses program demand plan) := by
    simpa only [false_or] using passNode_uses_ideal cueOf final ports played (emptyIdeal old)
  have oldFits := used_prior_fits cueOf final ports ideal (ready bound eq)
  apply (ready_iff_front_fits computation weights new cueOf final ports _ entry.val (emptyIdeal new) bound demand plan).mpr
  intro lesson mastered used _ front
  apply front_fits_of_prior_fits computation weights new.toMasteryDAG front
  apply relax.prior_fits lesson (ideal.1 lesson used) bound
  rintro prior (rfl | before)
  · exact oldFits _ used
  · exact oldFits prior (ideal.2 prior lesson before used)

end SkillModel
