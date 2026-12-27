import InkControlStudy

/-! Pruning acquired memory while preserving access along the retained paths. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel Contracts

variable {limits : Limits} {smaller larger : Memory limits}

/-- The paths reached from a start state have a learned target at each call
and at least one licensed choice at each open recall. -/
def RetainsAccess (memory : Memory limits) (start : State limits) : Prop :=
  ∀ {trace state}, Run memory start trace state →
    match state.current with
    | .enter (.call target _ _) => target ∈ memory.procedures
    | .enter (.recall field) => ∃ selected, memory.OpenCases field state.board selected
    | _ => True

private theorem RetainsAccess.after_step {state next : State limits} {interval : Interval}
    (access : RetainsAccess smaller state) (step : Step smaller state interval next) :
    RetainsAccess smaller next :=
  fun remaining => access (.step step remaining)

private theorem associations_subset (included : smaller.procedures ⊆ larger.procedures) :
    smaller.associations ⊆ larger.associations := by
  intro association present
  obtain ⟨term, known, supported⟩ := List.mem_flatMap.mp present
  exact List.mem_flatMap.mpr ⟨term, included known, supported⟩

private theorem keyed_associations_subset (included : smaller.procedures ⊆ larger.procedures) :
    Overlap.mapResponses Consequence.responseKey smaller.associations ⊆
      Overlap.mapResponses Consequence.responseKey larger.associations := by
  intro association present
  obtain ⟨raw, learned, equal⟩ := List.mem_map.mp present
  exact List.mem_map.mpr ⟨raw, associations_subset included learned, equal⟩

/-- Each recall choice retained after pruning was already licensed. -/
theorem Memory.OpenCases.mono (included : smaller.procedures ⊆ larger.procedures)
    {field : Field limits} {board : Board limits} {selected : Consequence limits}
    (available : smaller.OpenCases field board selected) : larger.OpenCases field board selected := by
  obtain ⟨term, known, support⟩ := available
  exact ⟨term, included known, support⟩

private theorem readMoment_eq_of_permutation (same : smaller.procedures.Perm larger.procedures) :
    readMoment smaller = readMoment larger := by
  classical
  funext facts selected interval
  have associations association :
      association ∈ Overlap.mapResponses Consequence.responseKey smaller.associations ↔
      association ∈ Overlap.mapResponses Consequence.responseKey larger.associations :=
    ⟨fun present => keyed_associations_subset same.subset present,
      fun present => keyed_associations_subset same.symm.subset present⟩
  simp only [readMoment, responseProfile,
    Overlap.profile_extensional associations (fun _ => Iff.rfl) selected.responseKey]

/-- Reordering acquired procedures preserves every transition and its exact paid interval. -/
theorem Step.of_procedure_permutation (same : smaller.procedures.Perm larger.procedures)
    {state next : State limits} {interval : Interval} (stepped : Step smaller state interval next) :
    Step larger state interval next := by
  have readSame := readMoment_eq_of_permutation same
  have lookupSame : lookupResult smaller = lookupResult larger := by
    funext table rest board stack
    simp only [lookupResult, readSame]
  have recallSame : recallResult smaller = recallResult larger := by
    funext field board stack selected
    simp only [recallResult, readSame]
  cases stepped with
  | move board stack step rest => exact .move board stack step rest
  | decline board stack => exact .decline board stack
  | lookup board stack table rest =>
    simpa only [lookupSame] using Step.lookup (memory := larger) board stack table rest
  | deposit board stack target glyph rest => exact .deposit board stack target glyph rest
  | occupied board stack offset rest =>
    simpa only [readSame] using Step.occupied (memory := larger) board stack offset rest
  | branch board stack field cases arms =>
    simpa only [readSame] using Step.branch (memory := larger) board stack field cases arms
  | sweep board stack sensor body rest =>
    simpa only [readSame] using Step.sweep (memory := larger) board stack sensor body rest
  | call board stack target yes no learned => exact .call board stack target yes no (same.mem_iff.mp learned)
  | resumeCall board stack yes no reply => exact .resumeCall board stack yes no reply
  | resumeSweep board stack sensor body rest reply => exact .resumeSweep board stack sensor body rest reply
  | «recall» board stack field selected available =>
    simpa only [recallSame] using Step.recall board stack field selected (available.mono same.subset)
  | recallMiss board stack field missing =>
    have missing' : ∀ selected, ¬ larger.OpenCases field board selected := fun selected available =>
      missing selected (available.mono same.symm.subset)
    simpa only [recallSame] using Step.recallMiss board stack field missing'

private theorem Run.of_procedure_permutation (same : smaller.procedures.Perm larger.procedures)
    {start output : State limits} {trace : Trace} (ran : Run smaller start trace output) :
    Run larger start trace output := by
  induction ran with
  | refl => exact .refl _
  | step head _ tail => exact .step (head.of_procedure_permutation same) tail

private theorem Finishes.of_procedure_permutation (same : smaller.procedures.Perm larger.procedures)
    {start : State limits} (finished : Finishes smaller start) : Finishes larger start := by
  induction finished with
  | submit board => exact .submit board
  | advance enabled _ all =>
    obtain ⟨interval, next, stepped⟩ := enabled
    exact .advance ⟨interval, next, stepped.of_procedure_permutation same⟩
      (fun head => all (head.of_procedure_permutation same.symm))

private theorem Submitted.of_memory_permutation (same : smaller.procedures.Perm larger.procedures)
    (entrySame : smaller.entry = larger.entry)
    {input output : Board limits} {trace : Trace} (submitted : Submitted smaller input trace output) :
    Submitted larger input trace output := by
  obtain ⟨entry, known, standing, ran⟩ := submitted
  exact ⟨entry, same.mem_iff.mp known, entrySame.symm.trans standing, ran.of_procedure_permutation same⟩

/-- Acquiring a subset of procedures uses at most the original address space. -/
theorem Fits.of_subset {capacity : Nat} (fits : Fits capacity larger)
    (included : smaller.procedures ⊆ larger.procedures) : Fits capacity smaller := by
  have addresses : smaller.addresses ⊆ larger.addresses := by
    intro address present
    obtain ⟨term, known, supported⟩ := List.mem_flatMap.mp present
    exact List.mem_flatMap.mpr ⟨term, included known, supported⟩
  obtain ⟨encode, injective⟩ := fits
  exact ⟨fun value => encode ⟨value.val, addresses value.property⟩, fun first second equal =>
    Subtype.ext (congrArg (fun value : {address // address ∈ larger.addresses} => value.val)
      (injective equal))⟩

private theorem readMoment_charge
    (included : smaller.procedures ⊆ larger.procedures) (facts : Observation limits)
    (selected : Consequence limits) (interval : Interval) :
    (∀ prices law, (charge prices law [readMoment smaller facts selected interval]).work ≤
      (charge prices law [readMoment larger facts selected interval]).work) ∧
    (readMoment smaller facts selected interval).slots =
      (readMoment larger facts selected interval).slots ∧
    (readMoment smaller facts selected interval).marks =
      (readMoment larger facts selected interval).marks := by
  classical
  refine ⟨?_, rfl, rfl⟩
  intro prices law
  simpa [charge, readMoment, responseProfile] using Nat.add_le_add_left
    (Overlap.price_monotone law (keyed_associations_subset included) facts selected.responseKey) (prices.tick * interval.ticks)

private theorem recallResult_match
    (included : smaller.procedures ⊆ larger.procedures)
    (board : Board limits) (stack : List (Frame limits)) (field : Field limits)
    (selected : Consequence limits) :
    let first := recallResult smaller field board stack selected
    let second := recallResult larger field board stack selected
    first.2 = second.2 ∧
    (∀ prices law, (charge prices law [first.1]).work ≤ (charge prices law [second.1]).work) ∧
    first.1.slots = second.1.slots ∧ first.1.marks = second.1.marks := by
  dsimp only
  cases selected with
  | deposit target glyph rest =>
    cases result : finishDeposit board stack target glyph rest field.sites.length field.sites.length with
    | mk interval next =>
      simpa [recallResult, result] using
        And.intro (Eq.refl next) (readMoment_charge included (field.observe board).facts
          (.deposit target glyph rest) interval)
  | _ =>
    exact ⟨rfl, readMoment_charge included _ _ _⟩

private theorem lookupResult_match
    (included : smaller.procedures ⊆ larger.procedures)
    (board : Board limits) (stack : List (Frame limits)) (table : Table limits) (rest : Term limits) :
    let first := lookupResult smaller table rest board stack
    let second := lookupResult larger table rest board stack
    first.2 = second.2 ∧
    (∀ prices law, (charge prices law [first.1]).work ≤ (charge prices law [second.1]).work) ∧
    first.1.slots = second.1.slots ∧ first.1.marks = second.1.marks := by
  dsimp only
  have matchCharge (interval : Interval) (selected : Consequence limits) :
      let first := if table.inputs.isEmpty then interval
        else readMoment smaller (operandFacts table board) selected interval
      let second := if table.inputs.isEmpty then interval
        else readMoment larger (operandFacts table board) selected interval
      (∀ prices law, (charge prices law [first]).work ≤ (charge prices law [second]).work) ∧
        first.slots = second.slots ∧ first.marks = second.marks := by
    by_cases empty : table.inputs.isEmpty
    · simp [empty]
    · simpa [empty] using readMoment_charge included (operandFacts table board) selected interval
  cases selected : lookupResponse table rest board with
  | deposit target glyph tail =>
    cases result : finishDeposit board stack target glyph tail table.inputs.length table.inputs.length with
    | mk interval next =>
      simpa [lookupResult, selected, result] using
        And.intro (Eq.refl next) (matchCharge interval (.deposit target glyph tail))
  | _ =>
    simp only [lookupResult, selected, true_and]
    exact matchCharge (physical stack table.inputs.length table.inputs.length 0) _

private theorem Step.match_in_larger_memory
    (included : smaller.procedures ⊆ larger.procedures)
    {state next : State limits} {first : Interval}
    (step : Step smaller state first next)
    (noMiss : RetainsAccess smaller state ∨ next.current ≠ .stuck) :
    ∃ second, Step larger state second next ∧
      (∀ prices law, (charge prices law [first]).work ≤ (charge prices law [second]).work) ∧
      first.slots = second.slots ∧ first.marks = second.marks := by
  cases step with
  | move board stack step rest => exact ⟨_, .move board stack step rest, fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | decline board stack => exact ⟨_, .decline board stack, fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | lookup board stack table rest =>
    obtain ⟨same, charges⟩ := lookupResult_match included board stack table rest
    exact ⟨_, same ▸ Step.lookup board stack table rest, charges⟩
  | deposit board stack target glyph rest =>
    exact ⟨_, .deposit board stack target glyph rest, fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | occupied board stack offset rest =>
    exact ⟨_, .occupied board stack offset rest, readMoment_charge included _ _ _⟩
  | branch board stack field cases arms =>
    exact ⟨_, .branch board stack field cases arms, readMoment_charge included _ _ _⟩
  | sweep board stack sensor body rest =>
    exact ⟨_, .sweep board stack sensor body rest, readMoment_charge included _ _ _⟩
  | call board stack target yes no learned =>
    exact ⟨_, .call board stack target yes no (included learned), fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | resumeCall board stack yes no reply =>
    exact ⟨_, .resumeCall board stack yes no reply, fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | resumeSweep board stack sensor body rest reply =>
    exact ⟨_, .resumeSweep board stack sensor body rest reply, fun _ _ => Nat.le_refl _, rfl, rfl⟩
  | «recall» board stack field selected available =>
    obtain ⟨same, charges⟩ := recallResult_match included board stack field selected
    exact ⟨_, same ▸ Step.recall board stack field selected (available.mono included), charges⟩
  | recallMiss board stack field missing =>
    rcases noMiss with access | continues
    · obtain ⟨selected, available⟩ := access (.refl _)
      exact (missing selected available).elim
    · exact (continues rfl).elim

private theorem Step.match_before_pruning
    (included : smaller.procedures ⊆ larger.procedures)
    {state next : State limits} {first : Interval}
    (access : RetainsAccess smaller state) (step : Step smaller state first next) :
    ∃ second, Step larger state second next ∧
      (∀ prices law, (charge prices law [first]).work ≤ (charge prices law [second]).work) ∧
      first.slots = second.slots ∧ first.marks = second.marks :=
  step.match_in_larger_memory included (Or.inl access)

private theorem Run.current_ne_stuck {start output : State limits} {trace : Trace}
    (ran : Run smaller start trace output) (outputNotStuck : output.current ≠ .stuck) :
    start.current ≠ .stuck := by
  cases ran with
  | refl => exact outputNotStuck
  | step head _ => cases head <;> simp

private theorem Run.match_nonstuck (included : smaller.procedures ⊆ larger.procedures)
    {start output : State limits} {trace : Trace}
    (ran : Run smaller start trace output) (outputNotStuck : output.current ≠ .stuck) :
    ∃ matched, Run larger start matched output := by
  induction ran with
  | refl => exact ⟨[], .refl _⟩
  | step head tail liftTail =>
    obtain ⟨interval, lifted, _⟩ :=
      head.match_in_larger_memory included (Or.inr (tail.current_ne_stuck outputNotStuck))
    obtain ⟨matched, remaining⟩ := liftTail outputNotStuck
    exact ⟨interval :: matched, .step lifted remaining⟩

/-- Adding acquired procedures preserves each possible completed execution's
board and reply. The larger memory can change the recognition charges. -/
theorem Runs.mono (included : smaller.procedures ⊆ larger.procedures)
    {term : Term limits} {input output : Board limits} {accepted : Bool}
    (ran : Runs smaller term input output accepted) : Runs larger term input output accepted := by
  obtain ⟨_, completed⟩ := ran
  exact completed.match_nonstuck included (by simp [State.returned])

private theorem Step.enabled_after_pruning
    {state next : State limits} {interval : Interval}
    (access : RetainsAccess smaller state) (step : Step larger state interval next) :
    ∃ first output, Step smaller state first output := by
  cases step with
  | move board stack step rest => exact ⟨_, _, .move board stack step rest⟩
  | decline board stack => exact ⟨_, _, .decline board stack⟩
  | lookup board stack table rest => exact ⟨_, _, .lookup board stack table rest⟩
  | deposit board stack target glyph rest => exact ⟨_, _, .deposit board stack target glyph rest⟩
  | occupied board stack offset rest => exact ⟨_, _, .occupied board stack offset rest⟩
  | branch board stack field cases arms => exact ⟨_, _, .branch board stack field cases arms⟩
  | sweep board stack sensor body rest => exact ⟨_, _, .sweep board stack sensor body rest⟩
  | call board stack target yes no _ => exact ⟨_, _, .call board stack target yes no (access (.refl _))⟩
  | resumeCall board stack yes no reply => exact ⟨_, _, .resumeCall board stack yes no reply⟩
  | resumeSweep board stack sensor body rest reply =>
    exact ⟨_, _, .resumeSweep board stack sensor body rest reply⟩
  | «recall» board stack field _ _ | recallMiss board stack field _ =>
    obtain ⟨selected, available⟩ := access (.refl _)
    exact ⟨_, _, .recall board stack field selected available⟩

/-- Every retained run has a matching endpoint before pruning. At any common
prices and law it uses no more work and the same live load and marks. -/
theorem Run.match_before_pruning (prices : Weights) (law : Overlap.Law)
    (included : smaller.procedures ⊆ larger.procedures)
    {start output : State limits} {trace : Trace} (ran : Run smaller start trace output)
    (access : RetainsAccess smaller start) :
    ∃ matched, Run larger start matched output ∧
      (charge prices law trace).work ≤ (charge prices law matched).work ∧
      (charge prices law trace).live = (charge prices law matched).live ∧
      (charge prices law trace).marks = (charge prices law matched).marks := by
  induction ran with
  | refl => exact ⟨[], .refl _, Nat.le_refl _, rfl, rfl⟩
  | step step _ inductionHypothesis =>
    obtain ⟨matched, matchedRun, work, live, marks⟩ := inductionHypothesis (access.after_step step)
    obtain ⟨interval, matchedStep, intervalCharge, slots, intervalMarks⟩ :=
      step.match_before_pruning included access
    have intervalWork := intervalCharge prices law
    refine ⟨interval :: matched, .step matchedStep matchedRun, ?_, ?_, ?_⟩
    · simp only [charge, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero] at intervalWork
      exact Nat.add_le_add intervalWork work
    · simp only [charge, List.foldr_cons] at live ⊢
      rw [slots, live]
    · simp only [charge, List.map_cons, List.sum_cons] at marks ⊢
      rw [intervalMarks, marks]

/-- A universally finishing execution still finishes after pruning when its
retained paths have the required access. -/
theorem Finishes.after_pruning (included : smaller.procedures ⊆ larger.procedures)
    {start : State limits} (finished : Finishes larger start) (access : RetainsAccess smaller start) :
    Finishes smaller start := by
  induction finished with
  | submit board => exact .submit board
  | advance enabled _ inductionHypothesis =>
    obtain ⟨_, _, step⟩ := enabled
    refine .advance (step.enabled_after_pruning access) ?_
    intro interval next smallerStep
    obtain ⟨_, largerStep, _⟩ := smallerStep.match_before_pruning included access
    exact inductionHypothesis largerStep (access.after_step smallerStep)

/-- Every retained submission gives the identical output on the identical
input before pruning, with weakly higher work and identical live load and marks. -/
theorem Submitted.match_before_pruning (prices : Weights) (law : Overlap.Law)
    (included : smaller.procedures ⊆ larger.procedures) (entrySame : smaller.entry = larger.entry)
    {input output : Board limits} {trace : Trace} (submitted : Submitted smaller input trace output)
    (access : ∀ entry, smaller.entry = some entry → RetainsAccess smaller (State.start entry input)) :
    ∃ matched, Submitted larger input matched output ∧
      (charge prices law trace).work ≤ (charge prices law matched).work ∧
      (charge prices law trace).live = (charge prices law matched).live ∧
      (charge prices law trace).marks = (charge prices law matched).marks := by
  obtain ⟨entry, known, standing, ran⟩ := submitted
  obtain ⟨matched, ranBefore, compared⟩ :=
    ran.match_before_pruning prices law included (access entry standing)
  exact ⟨matched, ⟨entry, included known, entrySame.symm.trans standing, ranBefore⟩, compared⟩

namespace Study

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
  {prices : Weights} {law : Overlap.Law}
  {smallerPreparation largerPreparation : SkillCost}

/-- Reordering acquired procedures preserves the family's assessment guarantee. -/
theorem Solves.of_memory_permutation (same : smaller.procedures.Perm larger.procedures)
    (entrySame : smaller.entry = larger.entry) (solved : Solves representations prices law smaller) :
    Solves representations prices law larger := by
  intro tag display
  obtain ⟨⟨entry, known, standing, finished⟩, correct⟩ := solved tag display
  exact ⟨⟨entry, same.mem_iff.mp known, entrySame.symm.trans standing, finished.of_procedure_permutation same⟩,
    fun trace output submitted => correct trace output (submitted.of_memory_permutation same.symm entrySame.symm)⟩

/-- The same preparation and standing entry have identical checks after reordering the acquired terms. -/
theorem checks_eq_of_memory_permutation (same : smaller.procedures.Perm larger.procedures)
    (entrySame : smaller.entry = larger.entry) (preparation : SkillCost) :
    checks representations prices law smaller preparation = checks representations prices law larger preparation := by
  funext point
  obtain ⟨⟨tag, input⟩, actual⟩ := point
  apply propext
  constructor
  · rintro ⟨display, trace, output, abstracted, submitted, charge⟩
    exact ⟨display, trace, output, abstracted, submitted.of_memory_permutation same entrySame, charge⟩
  · rintro ⟨display, trace, output, abstracted, submitted, charge⟩
    exact ⟨display, trace, output, abstracted, submitted.of_memory_permutation same.symm entrySame.symm, charge⟩

/-- Deleting acquired procedures preserves the family's universal guarantee
when the standing entry and access along all retained paths are preserved. -/
theorem solves_of_pruning (included : smaller.procedures ⊆ larger.procedures)
    (entrySame : smaller.entry = larger.entry)
    (entryKnown : ∀ entry, smaller.entry = some entry → entry ∈ smaller.procedures)
    (access : ∀ tag (display : (representations tag).ValidDisplay) entry,
      smaller.entry = some entry → RetainsAccess smaller (State.start entry display.val))
    (solves : Solves representations prices law larger) :
    Solves representations prices law smaller := by
  intro tag display
  obtain ⟨⟨entry, _, standing, finished⟩, correct⟩ := solves tag display
  have retained := entrySame.trans standing
  refine ⟨⟨entry, entryKnown entry retained, retained,
    finished.after_pruning included (access tag display entry retained)⟩, ?_⟩
  intro trace output submitted
  obtain ⟨matched, submittedBefore, _⟩ :=
    submitted.match_before_pruning prices law included entrySame (access tag display)
  exact correct matched output submittedBefore

private theorem checks_in_hull (preparationLe : SkillCost.le smallerPreparation largerPreparation)
    (matchExecution : ∀ tag (display : (representations tag).ValidDisplay) trace output,
      Submitted smaller display.val trace output →
        ∃ matched, Submitted larger display.val matched output ∧
          (charge prices law trace).work ≤ (charge prices law matched).work ∧
          (charge prices law trace).live = (charge prices law matched).live ∧
          (charge prices law trace).marks = (charge prices law matched).marks) :
    Order.Includes
      (Order.Hull CheckLe (checks representations prices law larger largerPreparation))
      (checks representations prices law smaller smallerPreparation) := by
  rintro ⟨⟨tag, input⟩, actual⟩ ⟨display, trace, output, rfl, submitted, rfl⟩
  obtain ⟨matched, submittedBefore, work, live, marks⟩ := matchExecution tag display trace output submitted
  let execution := charge prices law matched
  let upper : Check Input := ⟨⟨tag, (representations tag).abstractInput display⟩,
    largerPreparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩⟩
  refine ⟨upper, ⟨display, matched, output, rfl, submittedBefore, rfl⟩, rfl, ?_⟩
  exact SkillCost.orderedCost.add_le_add preparationLe
    ⟨Nat.le_refl _, Nat.le_refl _, work, Nat.le_of_eq live, Nat.le_of_eq marks⟩

private theorem checks_reverse_hull_fails
    (solves : Solves representations prices law larger)
    (inhabited : Nonempty (Σ tag, (representations tag).ValidDisplay))
    (investment : smallerPreparation.investment < largerPreparation.investment) :
    ¬ Order.Includes
      (Order.Hull CheckLe (checks representations prices law smaller smallerPreparation))
      (checks representations prices law larger largerPreparation) := by
  obtain ⟨⟨tag, display⟩⟩ := inhabited
  obtain ⟨entry, known, standing, finished⟩ := (solves tag display).1
  obtain ⟨trace, output, ran⟩ := finished.some_submission
  let execution := charge prices law trace
  let check : Check Input := ⟨⟨tag, (representations tag).abstractInput display⟩,
    largerPreparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩⟩
  have member : checks representations prices law larger largerPreparation check :=
    ⟨display, trace, output, rfl, ⟨entry, known, standing, ran⟩, rfl⟩
  intro covered
  obtain ⟨⟨⟨otherTag, otherInput⟩, actual⟩, ⟨otherDisplay, otherTrace, otherOutput, _, _, rfl⟩, below⟩ :=
    covered check member
  have impossible := below.2.1
  simp [check, SkillCost.add] at impossible
  exact Nat.not_le_of_lt investment impossible

/-- For a solved family with a valid display, strictly lower study investment
gives strict footprint improvement if all other preparation coordinates fit. -/
theorem strict_checks_of_lower_preparation {memory : Memory limits}
    (solves : Solves representations prices law memory)
    (inhabited : Nonempty (Σ tag, (representations tag).ValidDisplay))
    (preparationLe : SkillCost.le smallerPreparation largerPreparation)
    (investment : smallerPreparation.investment < largerPreparation.investment) :
    Order.Includes (Order.Hull CheckLe (checks representations prices law memory largerPreparation))
        (checks representations prices law memory smallerPreparation) ∧
    ¬ Order.Includes (Order.Hull CheckLe (checks representations prices law memory smallerPreparation))
        (checks representations prices law memory largerPreparation) :=
  ⟨checks_in_hull representations preparationLe
      (fun _ _ trace _ submitted => ⟨trace, submitted, Nat.le_refl _, rfl, rfl⟩),
    checks_reverse_hull_fails representations solves inhabited investment⟩

/-- Study steps contribute only investment and study peak to a schedule. -/
theorem Schedule.assessment_zero {capacity : Nat} {permits : Term limits → Prop}
    {before final : Memory limits} {steps : List (StudyStep limits)} {preparation : SkillCost}
    (schedule : Schedule prices capacity permits before steps final preparation) :
    preparation.time = 0 ∧ preparation.live = 0 ∧ preparation.marks = 0 := by
  induction schedule with
  | done => exact ⟨rfl, rfl, rfl⟩
  | next change _ remaining =>
    obtain ⟨time, live, marks⟩ := remaining
    cases change <;> simp [SkillCost.add, SkillCost.studyCharge, linkCharge, time, live, marks]

/-- Two acquisition schedules serving the same family have strictly ordered
footprints when the smaller memory preserves access, requires less investment,
and has no higher study peak. Strictness requires a valid display in the family. -/
theorem strict_schedule_pruning {capacity : Nat} {repertoire : List (Term limits)}
    {smallerSteps largerSteps : List (StudyStep limits)}
    (smallerSchedule : Schedule prices capacity (· ∈ repertoire) empty smallerSteps smaller smallerPreparation)
    (largerSchedule : Schedule prices capacity (· ∈ repertoire) empty largerSteps larger largerPreparation)
    (included : smaller.procedures ⊆ larger.procedures) (entrySame : smaller.entry = larger.entry)
    (access : ∀ tag (display : (representations tag).ValidDisplay) entry,
      smaller.entry = some entry → RetainsAccess smaller (State.start entry display.val))
    (solves : Solves representations prices law larger)
    (inhabited : Nonempty (Σ tag, (representations tag).ValidDisplay))
    (investment : smallerPreparation.investment < largerPreparation.investment)
    (peak : smallerPreparation.peak ≤ largerPreparation.peak) :
    Catalog.Feasible representations prices law capacity repertoire
        (checks representations prices law smaller smallerPreparation) ∧
    Catalog.Feasible representations prices law capacity repertoire
        (checks representations prices law larger largerPreparation) ∧
    Order.Includes (Order.Hull CheckLe (checks representations prices law larger largerPreparation))
        (checks representations prices law smaller smallerPreparation) ∧
    ¬ Order.Includes (Order.Hull CheckLe (checks representations prices law smaller smallerPreparation))
        (checks representations prices law larger largerPreparation) := by
  have entryKnown := smallerSchedule.entry_known (by simp [empty])
  have solvesSmaller := solves_of_pruning representations included entrySame entryKnown access solves
  obtain ⟨smallTime, smallLive, smallMarks⟩ := smallerSchedule.assessment_zero
  obtain ⟨largeTime, largeLive, largeMarks⟩ := largerSchedule.assessment_zero
  have preparationLe : SkillCost.le smallerPreparation largerPreparation :=
    ⟨Nat.le_of_lt investment, peak, Nat.le_of_eq (smallTime.trans largeTime.symm),
      Nat.le_of_eq (smallLive.trans largeLive.symm), Nat.le_of_eq (smallMarks.trans largeMarks.symm)⟩
  exact ⟨⟨_, _, _, smallerSchedule, solvesSmaller, rfl⟩, ⟨_, _, _, largerSchedule, solves, rfl⟩,
    checks_in_hull representations preparationLe (fun tag display _ _ submitted =>
      submitted.match_before_pruning prices law included entrySame (access tag display)),
    checks_reverse_hull_fails representations solves inhabited investment⟩

end Study

end Ink.Control
