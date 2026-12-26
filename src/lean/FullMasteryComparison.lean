import SkillModel

/-! When every task solution uses a fully mastered state, terminal tests
suffice for weak comparison on all admitted demand trees.

A successful root prescription solves its offered tasks across their input domains,
so all study occurs at the root.
A terminal limit bounds the exact baseline cost at each input. Study and
assessment charge disjoint coordinates, so a passing terminal probe yields
a study block and a method that are each no more expensive, pointwise for assessments.
The study block may come from any root task, since every translated method
runs at the same full mastery state. -/

set_option autoImplicit false

namespace SkillModel

open Comparison Contracts

variable {Display Program Key Cue Entrant Observation Tag Continuation : Type}
  {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (computation : Computation Display Program Key) (weights : Weights)
  (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display)

local notation "cost" => SkillCost.orderedCost
local notation "peak" => SkillCost.peakBound
local notation "initial" => (fun (_ : Entrant) (_ : Program) => False)

private noncomputable def assessmentOps (curriculum : Curriculum Program Cue) :=
  compile (toPortCandidate computation weights curriculum cueOf ports initial)

local notation "ops(" c ")" => assessmentOps (Entrant := Entrant) computation weights cueOf ports c

variable {source target : Curriculum Program Cue}

/-- Every licensed solution of a task uses the full curriculum. -/
def SolutionsUseFullMastery (curriculum : Curriculum Program Cue) : Prop :=
  ∀ state tag method, Licensed curriculum (cueOf tag) state method →
    Solves computation (tasks tag) (ports tag) method → state = full curriculum.toMasteryDAG

/-- A repertoire with one vertex is fully mastered whenever a method can be used. -/
theorem singleton_solutionsUseFullMastery {curriculum : Curriculum Program Cue} {program : Program}
    (singleton : curriculum.vertices = [program]) :
    SolutionsUseFullMastery computation cueOf ports curriculum := by
  intro state tag method license _
  obtain ⟨queue, queued⟩ := List.exists_mem_of_ne_nil method license.2.1
  obtain ⟨nonempty, available⟩ := license.2.2 queue queued
  obtain ⟨entry, listed⟩ := List.exists_mem_of_ne_nil queue nonempty
  have known := (available entry listed).1
  have member := license.1.1 entry known
  rw [singleton, List.mem_singleton] at member
  subst entry
  funext item
  apply propext
  refine ⟨license.1.1 item, fun itemMember => ?_⟩
  change item ∈ curriculum.vertices at itemMember
  rw [singleton, List.mem_singleton] at itemMember
  simpa [itemMember] using known

private theorem full_of_totalCalls {curriculum : Curriculum Program Cue}
    (solutions : SolutionsUseFullMastery computation cueOf ports curriculum)
    {state : MasteryState Program} {tag : Tag} {method : Method Program}
    (calls : ∀ input, ∃ charge, (ops(curriculum)).call state tag method input = some charge) :
    state = full curriculum.toMasteryDAG := by
  let interpreter := toInterpreter computation weights curriculum cueOf ports
  have evidence input : ∃ charge, call interpreter state tag method input = some charge :=
    calls input
  obtain ⟨input⟩ := (tasks tag).inhabited
  obtain ⟨_, called⟩ := evidence input
  have license := ((exact_call interpreter).mp called).1
  have total : TotalAt interpreter state tag method := by
    refine ⟨license, fun input => ?_⟩
    obtain ⟨charge, called⟩ := evidence input
    obtain ⟨submission, ran, accepted⟩ := ((exact_call interpreter).mp called).2
    exact ⟨submission, charge, ran, accepted⟩
  obtain ⟨license, solves⟩ := (totalAt_iff_solves computation weights curriculum cueOf ports).mp total
  exact solutions state tag method license solves

private theorem callStudyCoordinates {curriculum : Curriculum Program Cue}
    {state : MasteryState Program} {tag : Tag} {method : Method Program}
    {input : Input tag} {charge : SkillCost}
    (called : (ops(curriculum)).call state tag method input = some charge) :
    charge.investment = 0 ∧ charge.peak = 0 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ :=
    (exact_toPortCandidate_call computation weights curriculum cueOf ports initial).mp called
  exact ⟨rfl, rfl⟩

private theorem fullStudy {curriculum : Curriculum Program Cue}
    {lessons : List Program} {charge total : SkillCost} {state : MasteryState Program}
    (studied : Study cost (ops(curriculum)) lessons (full curriculum.toMasteryDAG) charge =
      some (state, total)) : lessons = [] ∧ state = full curriculum.toMasteryDAG ∧ total = charge := by
  cases lessons with
  | nil =>
    rw [study_nil] at studied
    cases studied
    exact ⟨rfl, rfl, rfl⟩
  | cons lesson rest =>
    rw [study_cons] at studied
    cases learned : (ops(curriculum)).learn (full curriculum.toMasteryDAG) lesson with
    | none => simp [learned] at studied
    | some result =>
      obtain ⟨effort, ⟨_, frontier, _, _⟩, _⟩ :=
        (exact_toPortCandidate_learn computation weights curriculum cueOf ports initial).mp learned
      exact (frontier.2.1 frontier.1).elim

private def StudyOnly (charge : SkillCost) : Prop :=
  charge.time = 0 ∧ charge.live = 0 ∧ charge.marks = 0

private theorem studyOnly {curriculum : Curriculum Program Cue}
    {lessons : List Program} {current studied : MasteryState Program} {charge total : SkillCost}
    (fold : Study cost (ops(curriculum)) lessons current charge = some (studied, total))
    (only : StudyOnly charge) : StudyOnly total := by
  induction lessons generalizing current charge with
  | nil =>
    rw [study_nil] at fold
    cases fold
    exact only
  | cons lesson rest ih =>
    rw [study_cons] at fold
    cases learned : (ops(curriculum)).learn current lesson with
    | none => simp [learned] at fold
    | some result =>
      obtain ⟨next, step⟩ := result
      obtain ⟨effort, _, rfl⟩ :=
        (exact_toPortCandidate_learn computation weights curriculum cueOf ports initial).mp learned
      rw [learned] at fold
      apply ih fold
      rcases only with ⟨work, load, ink⟩
      simp [StudyOnly, SkillCost.orderedCost, SkillCost.add, SkillCost.studyCharge, work, load, ink]

private theorem splitCharges {study sourceCall targetStudy targetCall : SkillCost}
    (sourceOnly : StudyOnly study) (targetOnly : StudyOnly targetStudy)
    (sourceCallWork : sourceCall.investment = 0) (sourceCallPeak : sourceCall.peak = 0)
    (targetCallWork : targetCall.investment = 0) (targetCallPeak : targetCall.peak = 0)
    (cheaper : SkillCost.le (SkillCost.add targetStudy targetCall) (SkillCost.add study sourceCall)) :
    SkillCost.le targetStudy study ∧ SkillCost.le targetCall sourceCall := by
  rcases sourceOnly with ⟨st, sl, sm⟩
  rcases targetOnly with ⟨tt, tl, tm⟩
  simp [SkillCost.le, SkillCost.add, st, sl, sm, tt, tl, tm,
    sourceCallWork, sourceCallPeak, targetCallWork, targetCallPeak] at cheaper ⊢
  exact ⟨⟨cheaper.1, cheaper.2.1⟩, cheaper.2.2⟩

private def terminalBudget (tag : Tag) (budget : Input tag → SkillCost) :
    Limit SkillCost Input (Demand.terminal (Continuation := Continuation) tag) :=
  fun _ log charge => ∃ input : Input tag, log = [⟨tag, input⟩] ∧ SkillCost.le charge (budget input)

private theorem terminalBudgetDown (tag : Tag) (budget : Input tag → SkillCost) :
    Downward cost (terminalBudget (Continuation := Continuation) tag budget) := by
  rintro _ _ _ _ cheaper ⟨input, log, within⟩
  exact ⟨input, log, SkillCost.orderedCost.le_trans cheaper within⟩

private theorem terminalBudgetExact {tag : Tag} {budget : Input tag → SkillCost}
    {input : Input tag} {charge : SkillCost}
    (within : terminalBudget (Continuation := Continuation) tag budget .root [⟨tag, input⟩] charge) :
    SkillCost.le charge (budget input) := by
  obtain ⟨other, same, bounded⟩ := within
  cases List.cons.inj same |>.1
  exact bounded

variable {view : Entrant → Observation}

/-- An admitted test whose demand consists of a single tag and no continuations. -/
def AdmittedTerminal (cohort : Entrant → Prop) (demand : Demand Tag Continuation)
    (limit : Limit SkillCost Input demand) (_cap : Option Nat) : Prop :=
  Admitted cost cohort demand limit ∧ ∃ tag, demand = Demand.terminal tag

private def terminalPlan (tag : Tag) (lessons : List Program) (method : Method Program) :
    Prescription Program (fun _ => Method Program) (Demand.terminal (Continuation := Continuation) tag) :=
  ⟨lessons, fun _ _ => method, fun _ _ _ impossible => impossible.elim⟩

private theorem terminalUses {tag : Tag}
    (plan : Prescription Program (fun _ => Method Program) (Demand.terminal (Continuation := Continuation) tag))
    {lesson : Program} :
    Uses lesson (Demand.terminal tag) plan → lesson ∈ plan.1 := by
  rintro (member | ⟨_, _, _, impossible, _⟩)
  · exact member
  · exact impossible.elim

local notation "candidate(" c ")" => toPortCandidate computation weights c cueOf ports initial

private theorem probe
    (targetSolutions : SolutionsUseFullMastery computation cueOf ports target)
    (preserves : PortDominates cost peak (view := view) (candidate(target)) (candidate(source))
      (AdmittedTerminal (Continuation := Continuation)))
    {cohort : Entrant → Prop} {observation : Observation} {entry : Entrant}
    (inCohort : cohort entry) (atView : view entry = observation)
    {tag : Tag} {cap : Option Nat} {lessons : List Program} {sourceStudy : SkillCost}
    {method : Method Program} {budget : Input tag → SkillCost}
    (fold : Study cost (ops(source)) lessons (initial entry) SkillCost.orderedCost.zero =
      some (full source.toMasteryDAG, sourceStudy))
    (call : ∀ input, (ops(source)).call (full source.toMasteryDAG) tag method input = some (budget input))
    (fits : ∀ input bound, cap = some bound → SkillCost.peakBound.fits (SkillCost.orderedCost.add sourceStudy (budget input)) bound)
    (ready : ∀ bound, cap = some bound → ∀ entrant, cohort entrant → view entrant = observation →
      Ready cost peak (ops(source)) entrant bound (Demand.terminal tag)
        (terminalPlan (Continuation := Continuation) tag lessons method)) :
    ∃ (targetLessons : List Program) (targetStudy : SkillCost) (targetMethod : Method Program),
      Study cost (ops(target)) targetLessons (initial entry) SkillCost.orderedCost.zero =
        some (full target.toMasteryDAG, targetStudy) ∧
      SkillCost.orderedCost.le targetStudy sourceStudy ∧
      (∀ input, ∃ charge, (ops(target)).call (full target.toMasteryDAG) tag targetMethod input = some charge ∧
        SkillCost.orderedCost.le charge (budget input)) ∧
      ∀ bound, cap = some bound → ∀ entrant, cohort entrant → view entrant = observation →
        Ready cost peak (ops(target)) entrant bound (Demand.terminal tag)
          (terminalPlan (Continuation := Continuation) tag targetLessons targetMethod) := by
  let cohortAt := fun entrant => cohort entrant ∧ view entrant = observation
  have admissible : Admitted cost cohortAt _ (terminalBudget (Continuation := Continuation) tag
      (fun input => SkillCost.orderedCost.add sourceStudy (budget input))) :=
    ⟨⟨entry, inCohort, atView⟩, terminalBudgetDown _ _⟩
  have passes : Pass cost peak (view := view) (ops(source)) cohortAt _
      (terminalBudget (Continuation := Continuation) tag (fun input => SkillCost.orderedCost.add sourceStudy (budget input))) cap := by
    intro currentView _
    refine ⟨terminalPlan tag lessons method, ?_⟩
    intro entrant _
    refine ⟨⟨_, _, fold, ?_⟩, ?_⟩
    · intro offered equal input
      cases equal
      exact ⟨budget input, call input, ⟨⟨input, rfl, SkillCost.orderedCost.le_refl _⟩, fits input⟩,
        fun _ impossible => impossible.elim⟩
    · exact fun bound capEq => ready bound capEq entrant.val entrant.property.1 entrant.property.2
  have targetPass := (preserves ⟨cohortAt, Demand.terminal tag, _, cap⟩
    ⟨⟨admissible, ⟨tag, rfl⟩⟩, passes⟩).2
  obtain ⟨plan, plays⟩ := targetPass observation ⟨entry, ⟨inCohort, atView⟩, atView⟩
  obtain ⟨⟨studied, total, targetFold, calls⟩, _⟩ := plays ⟨entry, inCohort, atView⟩ atView
  obtain ⟨input⟩ := (tasks tag).inhabited
  have full := full_of_totalCalls computation weights cueOf ports targetSolutions (fun input => by
    obtain ⟨charge, called, _, _⟩ := calls tag rfl input
    exact ⟨charge, called⟩)
  subst studied
  have onlySource := studyOnly computation weights cueOf ports fold (by exact ⟨rfl, rfl, rfl⟩)
  have onlyTarget := studyOnly computation weights cueOf ports targetFold (by exact ⟨rfl, rfl, rfl⟩)
  have charges : ∀ input, ∃ charge,
      (ops(target)).call (full target.toMasteryDAG) tag (plan.2.1 tag rfl) input = some charge ∧
      SkillCost.orderedCost.le total sourceStudy ∧ SkillCost.orderedCost.le charge (budget input) := by
    intro input
    obtain ⟨charge, called, check, _⟩ := calls tag rfl input
    obtain ⟨sourceWork, sourcePeak⟩ := callStudyCoordinates computation weights cueOf ports (call input)
    obtain ⟨targetWork, targetPeak⟩ := callStudyCoordinates computation weights cueOf ports called
    exact ⟨charge, called, splitCharges onlySource onlyTarget sourceWork sourcePeak targetWork targetPeak
      (terminalBudgetExact check.1)⟩
  obtain ⟨_, _, cheaper, _⟩ := charges input
  refine ⟨plan.1, total, plan.2.1 tag rfl, targetFold, cheaper, ?_, ?_⟩
  · intro input
    obtain ⟨charge, called, _, cheaper⟩ := charges input
    exact ⟨charge, called, cheaper⟩
  · intro bound capEq entrant mem seen lesson current used reached front
    have member := terminalUses (terminalPlan tag plan.1 (plan.2.1 tag rfl)) used
    exact (plays ⟨entrant, mem, seen⟩ seen).2 bound capEq lesson current (Or.inl member) reached front


private def replacePreparation {demand : Demand Tag Continuation}
    (lessons : List Program) (plan : Prescription Program (fun _ => Method Program) demand) :
    Prescription Program (fun _ => Method Program) demand :=
  match demand with
  | .node .. => (lessons, plan.2)

private theorem translatedUses {demand : Demand Tag Continuation}
    (translate : Tag → Method Program → Method Program)
    (plan : Prescription Program (fun _ => Method Program) demand)
    {lesson : Program} :
    ¬ Uses lesson demand (Prescription.map (fun _ => []) translate demand plan) := by
  induction demand with
  | node tags live next child ih =>
    rintro (mem | ⟨tag, ht, branch, hb, used⟩)
    · simp at mem
    · exact ih tag ht branch hb (plan.2.2 tag ht branch hb) used

private def preparation {demand : Demand Tag Continuation}
    (plan : Prescription Program (fun _ => Method Program) demand) : List Program :=
  match demand with
  | .node .. => plan.1

private theorem replaceMappedPreparation {demand : Demand Tag Continuation}
    (translate : Tag → Method Program → Method Program)
    (plan : Prescription Program (fun _ => Method Program) demand) :
    replacePreparation [] (Prescription.map (fun _ => []) translate demand plan) =
      Prescription.map (fun _ => []) translate demand plan := by
  cases demand
  obtain ⟨lessons, _, _⟩ := plan
  have empty : lessons.flatMap (fun _ => ([] : List Program)) = [] := by induction lessons <;> simp [*]
  simp [replacePreparation, Prescription.map, empty] <;> rfl

private theorem studyFromFull {curriculum : Curriculum Program Cue}
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {plan : Prescription Program (fun _ => Method Program) demand} {charge : SkillCost}
    {log : List (Sigma Input)}
    (pass : PassNode cost (ops(curriculum)) demand limit plan (full curriculum.toMasteryDAG) charge log) :
    Study cost (ops(curriculum)) (preparation plan) (full curriculum.toMasteryDAG) charge =
      some (full curriculum.toMasteryDAG, charge) := by
  cases demand
  obtain ⟨_, _, studied, _⟩ := pass
  have empty := (fullStudy computation weights cueOf ports studied).1
  simpa [preparation, empty] using (study_nil cost (ops(curriculum))
    (current := full curriculum.toMasteryDAG) (charge := charge))

private theorem transfer
    (translate : Tag → Method Program → Method Program)
    (matchMethod : ∀ tag method, (∀ input, ∃ charge,
      (ops(source)).call (full source.toMasteryDAG) tag method input = some charge) →
      ∀ input charge, (ops(source)).call (full source.toMasteryDAG) tag method input = some charge →
        ∃ newCharge, (ops(target)).call (full target.toMasteryDAG) tag (translate tag method) input = some newCharge ∧
          SkillCost.le newCharge charge)
    {demand : Demand Tag Continuation} {limit : Limit SkillCost Input demand}
    {sourcePlan : Prescription Program (fun _ => Method Program) demand}
    {state : MasteryState Program} {sourceCharge sourceStudied : SkillCost} {log : List (Sigma Input)}
    (down : Downward cost limit)
    (pass : PassNode cost (ops(source)) demand limit sourcePlan state sourceCharge log)
    (sourceFold : Study cost (ops(source)) (preparation sourcePlan) state sourceCharge =
      some (full source.toMasteryDAG, sourceStudied))
    {lessons : List Program} {targetState : MasteryState Program} {targetCharge targetStudied : SkillCost}
    (targetFold : Study cost (ops(target)) lessons targetState targetCharge =
      some (full target.toMasteryDAG, targetStudied))
    (cheaper : SkillCost.le targetStudied sourceStudied) :
    PassNode cost (ops(target)) demand limit
      (replacePreparation lessons (Prescription.map (fun _ => []) translate demand sourcePlan))
      targetState targetCharge log := by
  induction demand generalizing state sourceCharge sourceStudied log lessons targetState targetCharge targetStudied with
  | node tags live next child ih =>
    obtain ⟨studied, total, fold, calls⟩ := pass
    simp only [preparation] at sourceFold
    rw [sourceFold] at fold
    cases fold
    refine ⟨_, _, targetFold, fun tag ht input => ?_⟩
    obtain ⟨charge, called, check, children⟩ := calls tag ht input
    obtain ⟨newCharge, newCalled, callCheaper⟩ := matchMethod tag (sourcePlan.2.1 tag ht)
      (fun other => by obtain ⟨charge, called, _⟩ := calls tag ht other; exact ⟨charge, called⟩) input charge called
    have totalCheaper := SkillCost.orderedCost.add_le_add cheaper callCheaper
    refine ⟨newCharge, newCalled, down _ _ totalCheaper check, fun branch hb => ?_⟩
    have sub := children branch hb
    have subFold := studyFromFull computation weights cueOf ports sub
    have passed := ih tag ht branch hb (fun position => down (.descend tag ht branch hb position))
      sub subFold (study_nil cost (ops(target)) (charge := SkillCost.orderedCost.add targetStudied newCharge)) totalCheaper
    simpa only [replaceMappedPreparation] using passed


/-- Terminal preservation extends to every admitted demand tree when both
curricula start empty and every licensed solution uses full mastery. -/
theorem preservesTests_of_terminals_of_fullSolutions
    (sourceSolutions : SolutionsUseFullMastery computation cueOf ports source)
    (targetSolutions : SolutionsUseFullMastery computation cueOf ports target)
    (preserves : PortDominates cost peak (view := view) (candidate(target)) (candidate(source))
      (AdmittedTerminal (Continuation := Continuation)))
    {cohort : Entrant → Prop} {demand : Demand Tag Continuation}
    {limit : Limit SkillCost Input demand} {cap : Option Nat}
    (admitted : Admitted cost cohort demand limit)
    (pass : Pass cost peak (view := view) (ops(source)) cohort demand limit cap) :
    Pass cost peak (view := view) (ops(target)) cohort demand limit cap := by
  classical
  cases demand with
  | node tags live next child =>
    intro observation occupied
    obtain ⟨entry, inCohort, atView⟩ := occupied
    obtain ⟨sourcePlan, sourcePlays⟩ := pass observation ⟨entry, inCohort, atView⟩
    have sourcePass := (sourcePlays ⟨entry, inCohort⟩ atView).1
    obtain ⟨studied, studyCharge, sourceFold, calls⟩ := sourcePass
    obtain ⟨rootTag, rootOffered⟩ := live
    obtain ⟨rootInput⟩ := (tasks rootTag).inhabited
    obtain ⟨rootCharge, rootCall, rootCheck, _⟩ := calls rootTag rootOffered rootInput
    have reachedFull := full_of_totalCalls computation weights cueOf ports sourceSolutions (fun input => by
      obtain ⟨charge, called, _, _⟩ := calls rootTag rootOffered input
      exact ⟨charge, called⟩)
    subst studied
    have matchTotal : ∀ tag method, (∀ input, ∃ charge,
        (ops(source)).call (full source.toMasteryDAG) tag method input = some charge) →
      ∃ (lessons : List Program) (targetStudy : SkillCost) (targetMethod : Method Program),
        Study cost (ops(target)) lessons (initial entry) SkillCost.orderedCost.zero =
          some (full target.toMasteryDAG, targetStudy) ∧
        SkillCost.le targetStudy studyCharge ∧
        (∀ input charge, (ops(source)).call (full source.toMasteryDAG) tag method input = some charge →
          ∃ newCharge,
            (ops(target)).call (full target.toMasteryDAG) tag targetMethod input = some newCharge ∧
            SkillCost.le newCharge charge) ∧
        ∀ bound, cap = some bound → ∀ entrant, cohort entrant → view entrant = observation →
          Ready cost peak (ops(target)) entrant bound (Demand.terminal tag)
            (terminalPlan (Continuation := Continuation) tag lessons targetMethod) := by
      intro tag method total
      let budget := fun input => (total input).choose
      have exactBudget input := (total input).choose_spec
      obtain ⟨lessons, targetStudy, targetMethod, fold, cheaper, newCalls, ready⟩ :=
        probe computation weights cueOf ports targetSolutions preserves inCohort atView sourceFold exactBudget
          (fun input bound capEq => by
            have sourcePeak := (callStudyCoordinates computation weights cueOf ports (exactBudget input)).2
            change (budget input).peak = 0 at sourcePeak
            have rootPeak := (callStudyCoordinates computation weights cueOf ports rootCall).2
            have within := rootCheck.2 bound capEq
            change max studyCharge.peak rootCharge.peak ≤ bound at within
            change max studyCharge.peak (budget input).peak ≤ bound
            simpa [sourcePeak, rootPeak] using within)
          (fun bound capEq entrant mem seen lesson current used reached front =>
            (sourcePlays ⟨entrant, mem⟩ seen).2 bound capEq lesson current (Or.inl (terminalUses _ used)) reached front)
      refine ⟨lessons, targetStudy, targetMethod, fold, cheaper, ?_, ready⟩
      intro input charge called
      have same := Option.some.inj ((exactBudget input).symm.trans called)
      exact same ▸ newCalls input
    have methods : ∀ tag method, (∀ input, ∃ charge,
        (ops(source)).call (full source.toMasteryDAG) tag method input = some charge) →
        ∃ targetMethod, ∀ input charge,
          (ops(source)).call (full source.toMasteryDAG) tag method input = some charge →
          ∃ newCharge, (ops(target)).call (full target.toMasteryDAG) tag targetMethod input = some newCharge ∧
            SkillCost.le newCharge charge := by
      intro tag method total
      obtain ⟨_, _, targetMethod, _, _, matched, _⟩ := matchTotal tag method total
      exact ⟨targetMethod, matched⟩
    -- The translation depends only on a total method, never on a play history.
    let translate := fun tag method =>
      if total : ∀ input, ∃ charge, (ops(source)).call (full source.toMasteryDAG) tag method input = some charge
      then (methods tag method total).choose else []
    have translated := fun tag method total => (methods tag method total).choose_spec
    obtain ⟨lessons, _, _, targetFold, cheaper, _, targetReady⟩ :=
      matchTotal rootTag (sourcePlan.2.1 rootTag rootOffered) (fun input => by
        obtain ⟨charge, called, _⟩ := calls rootTag rootOffered input
        exact ⟨charge, called⟩)
    refine ⟨replacePreparation lessons (Prescription.map (fun _ => []) translate _ sourcePlan), ?_⟩
    intro entrant seen
    constructor
    · apply transfer computation weights cueOf ports translate ?_ ?_ (sourcePlan := sourcePlan) ⟨_, _, sourceFold, calls⟩ sourceFold targetFold cheaper
      · intro tag method total
        simpa only [translate, dite_eq_left total] using translated tag method total
      · rintro position log charge smaller le ⟨within, fits⟩
        exact ⟨admitted.2 position log le within, fun bound eq => SkillCost.peakBound.fits_le le (fits bound eq)⟩
    · intro bound capEq lesson current used reached front
      refine targetReady bound capEq entrant.val entrant.property seen lesson current ?_ reached front
      obtain member | ⟨tag, offered, branch, available, later⟩ := used
      · exact Or.inl member
      · exact (translatedUses translate (sourcePlan.2.2 tag offered branch available) later).elim


/-- For empty-start curricula whose licensed solutions all use full mastery, weak
dominance on all admitted tests is equivalent to weak dominance on their
single-tag terminal tests. Both test classes allow arbitrary optional caps. -/
theorem portDominates_iff_terminalDominates_of_fullSolutions
    (sourceSolutions : SolutionsUseFullMastery computation cueOf ports source)
    (targetSolutions : SolutionsUseFullMastery computation cueOf ports target) :
    PortDominates cost peak (view := view)
      (toPortCandidate computation weights target cueOf ports initial)
      (toPortCandidate computation weights source cueOf ports initial)
      (fun cohort (demand : Demand Tag Continuation) limit _ => Admitted cost cohort demand limit) ↔
    PortDominates cost peak (view := view)
      (toPortCandidate computation weights target cueOf ports initial)
      (toPortCandidate computation weights source cueOf ports initial)
      (AdmittedTerminal (Continuation := Continuation)) := by
  constructor
  · rintro all ⟨cohort, demand, limit, cap⟩ ⟨⟨admitted, terminal⟩, passed⟩
    exact ⟨⟨admitted, terminal⟩, (all ⟨cohort, demand, limit, cap⟩ ⟨admitted, passed⟩).2⟩
  · rintro terminals ⟨cohort, demand, limit, cap⟩ ⟨admitted, passed⟩
    exact ⟨admitted, preservesTests_of_terminals_of_fullSolutions computation weights cueOf ports
      sourceSolutions targetSolutions terminals admitted passed⟩

end SkillModel
