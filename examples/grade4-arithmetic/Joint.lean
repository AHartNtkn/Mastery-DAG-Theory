import Suite
import InkSubtract
import InkTriangle
import InkCompare
import InkPlaces
import InkMultiplyStudy
import InkMixed
import InkRound
import InkCompareDecimal
import InkDivideFrame
import InkDividePreparation
import InkGcdPreparation
import InkFractionCompareStudy
import InkFactorsStudy
import InkLcmStudy

/-! Study and assess multiple written arithmetic procedures at one open cue. -/

set_option autoImplicit false

namespace Grade4.Joint

open Ink SkillModel Comparison Contracts

abbrev limits := InkDecimal.limits

/-- Offer each task at the same assessment position, with no continuation. -/
def exam (Tag : Type) (live : Nonempty Tag) : Demand Tag Empty :=
  .node (fun _ => True) (by obtain ⟨tag⟩ := live; exact ⟨tag, trivial⟩)
    (fun _ _ _ => False) (fun _ _ _ impossible => impossible.elim)

/-- One successful study schedule supports every task offered by a terminal demand. -/
theorem pass_exam
    {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {repertoire : Repertoire limits} {live : Nonempty Tag}
    {limit : Limit SkillCost Input (exam Tag live)}
    {studySteps : List (Repertoire.StudyStep limits)}
    {mastered : MasteryState (Code limits)} {studyCharge : SkillCost}
    (studied : Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports)
      studySteps InkDecimal.empty SkillCost.zero = some (mastered, studyCharge))
    (method : Tag → Method (Code limits))
    (calls : ∀ tag input, ∃ charge,
      repertoire.assessment InkDecimal.weights ports mastered tag (method tag) input = some charge ∧
      limit .root [⟨tag, input⟩] (SkillCost.orderedCost.add studyCharge charge)) :
    repertoire.Passes InkDecimal.weights ports (exam Tag live) limit := by
  intro observation _
  refine ⟨(studySteps, fun tag _ => method tag, fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨⟨mastered, studyCharge, studied, ?_⟩, fun _ impossible => by cases impossible⟩
  intro tag _ input
  obtain ⟨charge, called, within⟩ := calls tag input
  exact ⟨charge, called, ⟨within, fun _ impossible => by cases impossible⟩,
    fun _ impossible => impossible.elim⟩

/-- A committing accepted run of one mastered program incurs the open-cue rivalry charge. -/
theorem checked_singleton
    {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    (repertoire : Repertoire limits) (mastered : MasteryState (Code limits))
    (supported : ∀ code, mastered code → code ∈ repertoire.vertices)
    {program : Code limits} (known : mastered program)
    (tag : Tag) (input : Input tag) {output : Board limits} {trace : Trace (Code limits)}
    (ran : (machine limits).run program ((ports tag).display input) (output, true) trace)
    (correct : (tasks tag).accepts input ((ports tag).readout output)) :
    ∃ charge, play (machine limits) [[program]] ((ports tag).display input) =
        some (output, trace, [program]) ∧
      repertoire.assessment InkDecimal.weights ports mastered tag [[program]] input =
        some charge ∧ charge.time =
      (trace.map Moment.ticks).sum + (rivalCount repertoire.curriculum () mastered - 1) := by
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ran
  have played : play (machine limits) [[program]] ((ports tag).display input) =
      some (output, trace, [program]) := by simp [play, attempt, fired]
  have licensed : Licensed repertoire.curriculum () mastered [[program]] :=
    ⟨⟨supported, fun _ _ impossible => impossible.elim⟩, by
      simpa [SkillModel.Available, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG]
        using And.intro known (supported _ known)⟩
  let charge := assessCost (machine limits) InkDecimal.weights repertoire.curriculum
    () mastered trace [program]
  refine ⟨charge, played, ?_, ?_⟩
  · exact (exact_toPortCandidate_call (machine limits) InkDecimal.weights repertoire.curriculum
      (fun _ : Tag => ()) ports (fun _ : Unit => InkDecimal.empty)).mpr
        ⟨licensed, output, trace, [program], played, correct, rfl⟩
  · simp [charge, assessCost, InkDecimal.weights]

/-- The sixteen tasks covered by the joint assessment. -/
inductive Tag
  | add | subtract | compare | placeValue | fractionToDecimal | multiply | mixedToImproper | roundToPlace | compareDecimal
  | divmod | improperToMixed | gcd | compareFraction | factors | isPrime | lcm
  deriving DecidableEq

def Tag.suite : Tag → Suite.Tag
  | .add => .add
  | .subtract => .subtract
  | .compare => .compare
  | .placeValue => .placeValue
  | .fractionToDecimal => .fractionToDecimal
  | .multiply => .multiply
  | .mixedToImproper => .mixedToImproper
  | .roundToPlace => .roundToPlace
  | .compareDecimal => .compareDecimal
  | .divmod => .divmod
  | .improperToMixed => .improperToMixed
  | .gcd => .gcd
  | .compareFraction => .compareFraction
  | .factors => .factors
  | .isPrime => .isPrime
  | .lcm => .lcm

abbrev Input (tag : Tag) := Suite.Input tag.suite

abbrev tasks (tag : Tag) := Suite.tasks tag.suite

/-- Each task presents and reads a written calculation at the same open cue. -/
def ports : (tag : Tag) → Port (tasks tag) (Board limits) (Board limits)
  | .add => ⟨InkDecimal.display, InkDecimal.readout⟩
  | .subtract => ⟨InkSubtract.display, InkSubtract.readout⟩
  | .compare => ⟨InkCompare.display, InkCompare.readout⟩
  | .placeValue => ⟨InkPlaces.displayPlace, InkPlaces.readPlace⟩
  | .fractionToDecimal => ⟨InkPlaces.displayFraction, InkPlaces.readFraction⟩
  | .multiply => ⟨InkMultiply.display, InkMultiply.readout⟩
  | .mixedToImproper => ⟨InkMixed.display, InkMixed.readout⟩
  | .roundToPlace => ⟨InkRound.displayRound, InkRound.readRound⟩
  | .compareDecimal => ⟨InkCompareDecimal.display, InkCompareDecimal.readout⟩
  | .divmod => ⟨InkDivide.display, InkDivide.readout⟩
  | .improperToMixed => ⟨InkDivide.displayImproper, InkDivide.readoutMixed⟩
  | .gcd => ⟨InkGcd.display, InkGcd.readout⟩
  | .compareFraction => ⟨InkFractionCompare.display, InkFractionCompare.readout⟩
  | .factors => ⟨InkFactors.displayFactors, InkFactors.readFactors⟩
  | .isPrime => ⟨InkFactors.displayPrime, InkFactors.readPrime⟩
  | .lcm => ⟨InkLcm.display, InkLcm.readout⟩

def program : Tag → Code limits
  | .add => InkDecimal.program
  | .subtract => InkSubtract.program
  | .compare => InkCompare.program
  | .placeValue => InkPlaces.placeProgram
  | .fractionToDecimal => InkPlaces.fractionProgram
  | .multiply => InkMultiply.program
  | .mixedToImproper => InkMultiply.program
  | .roundToPlace => InkRound.roundProgram
  | .compareDecimal => InkCompareDecimal.program
  | .divmod | .improperToMixed => InkDivide.program
  | .gcd => InkGcd.program
  | .compareFraction => InkFractionCompare.program
  | .factors => InkFactors.factorsProgram
  | .isPrime => InkFactors.primeProgram
  | .lcm => InkLcm.program

def method (tag : Tag) : Method (Code limits) := [[program tag]]

def demand : Demand Tag Empty := exam Tag ⟨.add⟩

private def lookupOutputs : Code limits → Nat
  | .stop => 0
  | .move _ tail | .require _ tail => lookupOutputs tail
  | .inferAt table tail => (table.rows.map (fun row => row.1.val)).sum + lookupOutputs tail
  | .sweep _ body tail => lookupOutputs body + lookupOutputs tail

private def outlineShape (code : Code limits) : Nat × Nat × Nat × Nat :=
  let tableOutputs := match code with
    | .inferAt table _ => (table.rows.map (fun row => row.1.val)).sum
    | _ => 0
  ((outline code).length, ((outline code).map Moment.marks).sum, tableOutputs, lookupOutputs code)

private theorem distinct_of_outlineShape {left right : Code limits}
    (different : outlineShape left ≠ outlineShape right) : left ≠ right :=
  fun equal => different (congrArg outlineShape equal)

/-- The mastered facts, columns, and full procedures for sixteen tasks. -/
def repertoire : Repertoire limits :=
  ⟨[InkTriangle.unorderedFacts, InkDecimal.column, InkDecimal.program, InkSubtract.program,
    InkCompare.program, InkPlaces.placeProgram, InkPlaces.fractionProgram,
    InkMultiply.unitsProductFacts, InkMultiply.tensProductFacts, InkMultiply.column,
    InkMultiply.program, InkRound.roundProgram, InkCompareDecimal.program,
    InkDivide.program, InkGcd.program, InkMultiply.columnFor .interleaved, InkFractionCompare.program,
    InkFactors.testTrial, InkFactors.factorsProgram, InkFactors.primeProgram,
    InkLcm.addColumn, InkLcm.compareBand, InkLcm.lane true, InkLcm.program], by
    apply List.Pairwise.imp (fun different => distinct_of_outlineShape different)
    rw [← List.pairwise_map]
    decide +kernel⟩

abbrev afterSubtraction := gain InkTriangle.threeProgramMastery InkSubtract.program
abbrev afterComparison := gain afterSubtraction InkCompare.program
abbrev afterPlace := gain afterComparison InkPlaces.placeProgram
abbrev afterFraction := gain afterPlace InkPlaces.fractionProgram
abbrev afterUnits := gain afterFraction InkMultiply.unitsProductFacts
abbrev afterTens := gain afterUnits InkMultiply.tensProductFacts
abbrev afterMultiplyColumn := gain afterTens InkMultiply.column
abbrev afterMultiply := gain afterMultiplyColumn InkMultiply.program
abbrev afterRound := gain afterMultiply InkRound.roundProgram
abbrev afterDecimalComparison := gain afterRound InkCompareDecimal.program
abbrev afterDivision := gain afterDecimalComparison InkDivide.program
abbrev afterGcd := gain afterDivision InkGcd.program
abbrev afterInterleaved := gain afterGcd (InkMultiply.columnFor .interleaved)
abbrev afterFractionComparison := gain afterInterleaved InkFractionCompare.program
abbrev afterTrial := gain afterFractionComparison InkFactors.testTrial
abbrev afterFactors := gain afterTrial InkFactors.factorsProgram
abbrev afterPrime := gain afterFactors InkFactors.primeProgram
abbrev afterLcmColumn := gain afterPrime InkLcm.addColumn
abbrev afterLcmCompare := gain afterLcmColumn InkLcm.compareBand
abbrev afterLcmLane := gain afterLcmCompare (InkLcm.lane true)
abbrev mastered := gain afterLcmLane InkLcm.program

private theorem mastered_iff_member (code : Code limits) :
    mastered code ↔ code ∈ repertoire.vertices := by
  simp [mastered, gain, InkDecimal.empty, repertoire, or_assoc]

private theorem twenty_four_rivals :
    rivalCount repertoire.curriculum () mastered = 24 := by
  classical
  unfold rivalCount rivals
  have all : ∀ code ∈ repertoire.vertices,
      decide (mastered code ∧ repertoire.curriculum.indexed () code) = true := by
    intro code member
    exact decide_eq_true ⟨(mastered_iff_member code).2 member, member⟩
  change (repertoire.vertices.filter _).length = 24
  rw [List.filter_eq_self.mpr all]
  rfl

private theorem program_runs (tag : Tag) (input : Input tag) :
    ∃ output trace,
      (machine limits).run (program tag) ((ports tag).display input) (output, true) trace ∧
      (tasks tag).accepts input ((ports tag).readout output) := by
  cases tag with
  | add =>
    obtain ⟨output, trace, ran, correct⟩ := InkDecimal.solves_addition input
    exact ⟨output, trace, ⟨_, ran⟩, ⟨_, correct, rfl⟩⟩
  | subtract =>
    obtain ⟨output, trace, ran, correct⟩ := InkSubtract.solves_subtraction input
    refine ⟨output, trace, ⟨_, ran⟩, ⟨_, correct, ?_⟩⟩
    have valid := input.property
    unfold subtractCorrect
    omega
  | compare =>
    obtain ⟨fuel, output, trace, ran, correct⟩ := InkCompare.solves_comparison input
    refine ⟨output, trace, ⟨fuel, ran⟩, ⟨_, correct, ?_⟩⟩
    change compareCorrect input (if input.1 < input.2 then .lt
      else if input.1 = input.2 then .eq else .gt)
    by_cases less : input.1 < input.2
    · simp [less, compareCorrect]
    · by_cases equal : input.1 = input.2
      · simp [equal, compareCorrect]
      · simp [less, equal, compareCorrect]
        omega
  | placeValue =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkPlaces.solves_placeValue input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | fractionToDecimal =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkPlaces.solves_fractionToDecimal input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | multiply =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkMultiply.solves_multiply_task input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | mixedToImproper =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkMixed.solves_mixed_to_improper input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | roundToPlace =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkRound.solves_roundToPlace input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | compareDecimal =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkCompareDecimal.solves_compareDecimal input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | divmod =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkDivide.solves_divmod input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | improperToMixed =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkDivide.solves_improper_to_mixed input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | gcd =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkGcd.gcd_runs input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | compareFraction =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFractionCompare.solves_compareFraction input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | factors =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFactors.solves_factors input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩
  | isPrime =>
    obtain ⟨output, actions, answer, ran, read, correct⟩ := InkFactors.solves_is_prime input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

  | lcm =>
    obtain ⟨output, actions, answer, ran, read, correct, _⟩ := InkLcm.solves_lcm input
    obtain ⟨fuel, trace, evaluated⟩ := ran
    exact ⟨output, trace, ⟨fuel, by
      rw [← Procedure.evaluate_forget]
      simp [program, ports, evaluated]⟩,
      ⟨answer, read, correct⟩⟩

/-- Each checked answer visits its own full procedure and pays for twenty-three other mastered programs. -/
theorem checked_calls (tag : Tag) (input : Input tag) :
    ∃ output trace charge,
      play (machine limits) (method tag) ((ports tag).display input) =
        some (output, trace, [program tag]) ∧
      repertoire.assessment InkDecimal.weights ports mastered tag (method tag) input =
        some charge ∧ charge.time = (trace.map Moment.ticks).sum + 23 := by
  obtain ⟨output, trace, run, correct⟩ := program_runs tag input
  have known : mastered (program tag) := by
    apply (mastered_iff_member _).mpr
    cases tag <;> simp [program, repertoire]
  obtain ⟨charge, played, called, time⟩ := checked_singleton ports repertoire mastered
    (fun code => (mastered_iff_member code).mp) known tag input run correct
  exact ⟨output, trace, charge, played, called, by simpa [twenty_four_rivals] using time⟩

/-- The carrying column is learned once and reused to study addition and subtraction. -/
def commonStudy : List (Repertoire.StudyStep limits) :=
  [⟨InkTriangle.unorderedFacts, 59, 58⟩, ⟨InkDecimal.column, 95, 41⟩,
   ⟨InkDecimal.program, 19, 5⟩]

def studySteps : List (Repertoire.StudyStep limits) :=
  commonStudy ++ [⟨InkSubtract.program, 35, 14⟩, ⟨InkCompare.program, 67, 35⟩,
    ⟨InkPlaces.placeProgram, 29, 25⟩, ⟨InkPlaces.fractionProgram, 14, 3⟩,
    ⟨InkMultiply.unitsProductFacts, 59, 58⟩, ⟨InkMultiply.tensProductFacts, 59, 58⟩,
    ⟨InkMultiply.column, 188, 23⟩, ⟨InkMultiply.program, 71, 7⟩, ⟨InkRound.roundProgram, 39, 12⟩,
    ⟨InkCompareDecimal.program, 74, 15⟩, ⟨InkDivide.program, 403, 20⟩,
    ⟨InkGcd.program, 505, 18⟩, ⟨InkMultiply.columnFor .interleaved, 190, 23⟩,
    ⟨InkFractionCompare.program, 219, 23⟩, ⟨InkFactors.testTrial, 438, 25⟩,
    ⟨InkFactors.factorsProgram, 755, 29⟩, ⟨InkFactors.primeProgram, 755, 29⟩,
    ⟨InkLcm.addColumn, 111, 41⟩, ⟨InkLcm.compareBand, 65, 23⟩,
    ⟨InkLcm.lane true, 36, 5⟩, ⟨InkLcm.program, 223, 18⟩]

/-- The prescribed study charges are attainable as each preceding target becomes mastered. -/
inductive Prepared : MasteryState (Code limits) → List (Repertoire.StudyStep limits) → Prop where
  | nil (state) : Prepared state []
  | cons {state next step} :
      Preparation.Achievable InkDecimal.weights state step.target step.work step.peak →
      Prepared (gain state step.target) next → Prepared state (step :: next)

private def advance (current : MasteryState (Code limits) × SkillCost)
    (step : Repertoire.StudyStep limits) : MasteryState (Code limits) × SkillCost :=
  (gain current.1 step.target,
    SkillCost.orderedCost.add current.2 (SkillCost.studyCharge ⟨step.work, step.peak, 0⟩))

/-- Distinct supported targets turn a sequence of achievable charges into a checked study. -/
theorem study_prepared {Tag : Type} {Input Output : Tag → Type}
    {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (ports : ∀ tag, Port (tasks tag) (Board limits) (Board limits))
    {repertoire : Repertoire limits} {state : MasteryState (Code limits)}
    {steps : List (Repertoire.StudyStep limits)} (prepared : Prepared state steps)
    (contained : ∀ step ∈ steps, step.target ∈ repertoire.vertices)
    (distinct : (steps.map Repertoire.StudyStep.target).Nodup)
    (supported : ∀ code, state code → code ∈ repertoire.vertices)
    (fresh : ∀ step ∈ steps, ¬ state step.target)
    (charge : SkillCost) :
    Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports) steps state charge =
      some (steps.foldl advance (state, charge)) := by
  induction prepared generalizing charge with
  | nil => rfl
  | @cons state next step achievable tail ih =>
    have member := contained step List.mem_cons_self
    have ready : Repertoire.StudyReady InkDecimal.weights repertoire state step :=
      ⟨supported, member, fresh step List.mem_cons_self, achievable⟩
    have learned := (Repertoire.learn_eq_some_iff InkDecimal.weights ports).mpr ⟨ready, rfl, rfl⟩
    have pairwise := List.nodup_cons.mp distinct
    simp only [study_cons, learned, Option.bind_some, List.foldl_cons, advance]
    apply ih (fun item inside => contained item (List.mem_cons_of_mem _ inside)) pairwise.2
    · rintro code (known | rfl)
      · exact supported code known
      · exact member
    · intro item inside gained
      rcases gained with known | equal
      · exact fresh item (List.mem_cons_of_mem _ inside) known
      · exact pairwise.1 (equal ▸ List.mem_map_of_mem inside)

/-- A single study sequence reaches the state used by all sixteen checked calls. -/
theorem checked_study :
    Study SkillCost.orderedCost (repertoire.ops InkDecimal.weights ports)
      studySteps InkDecimal.empty SkillCost.zero = some (mastered, ⟨4508, 58, 0, 0, 0⟩) := by
  have multiplyColumn : Preparation.Achievable InkDecimal.weights afterTens InkMultiply.column 188 23 :=
    InkMultiply.column_from_shared_facts
      (by simp [afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
        InkTriangle.threeProgramMastery, gain])
      (Or.inl (Or.inr rfl)) (Or.inr rfl)
  have rounding : Preparation.Achievable InkDecimal.weights afterMultiply InkRound.roundProgram 39 12 :=
    InkRound.round_after_addition ⟨InkDecimal.program,
      by simp [afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain],
      Procedure.Equivalent.refl _⟩
  have decimalComparison : Preparation.Achievable InkDecimal.weights afterRound InkCompareDecimal.program 74 15 :=
    InkCompareDecimal.comparison_after_whole ⟨InkCompare.program,
      by simp [afterRound, afterMultiply, afterMultiplyColumn, afterTens, afterUnits,
        afterFraction, afterPlace, afterComparison, gain],
      Procedure.Equivalent.refl _⟩
  have division : Preparation.Achievable InkDecimal.weights afterDecimalComparison InkDivide.program 403 20 :=
    InkDivide.division_after_subtraction ⟨InkSubtract.program,
      by simp [afterDecimalComparison, afterRound, afterMultiply, afterMultiplyColumn, afterTens,
        afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction, gain],
      Procedure.Equivalent.refl _⟩
  have gcd : Preparation.Achievable InkDecimal.weights afterDivision InkGcd.program 505 18 :=
    InkGcd.gcd_after_division ⟨InkDivide.program, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have interleaved : Preparation.Achievable InkDecimal.weights afterGcd
      (InkMultiply.columnFor .interleaved) 190 23 :=
    InkMultiply.interleaved_from_arithmetic.monotone (by
      intro code known
      have earlier : afterTens code := by
        rcases known with (((absent | rfl) | rfl) | rfl)
        · exact absent.elim
        · simp [afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
            InkTriangle.threeProgramMastery, gain]
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl earlier))))))
  have fractionComparison : Preparation.Achievable InkDecimal.weights afterInterleaved
      InkFractionCompare.program 219 23 :=
    InkFractionCompare.comparison_from_column ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
      (by simp [afterInterleaved, afterGcd, afterDivision, afterDecimalComparison, afterRound,
        afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain])
  have trial : Preparation.Achievable InkDecimal.weights afterFractionComparison InkFactors.testTrial 438 25 :=
    InkFactors.trial_after_division_and_addition
      ⟨InkDivide.program, by simp [afterFractionComparison, afterInterleaved, afterGcd, afterDivision, gain],
        Procedure.Equivalent.refl _⟩
      (by simp [afterFractionComparison, afterInterleaved, afterGcd, afterDivision, afterDecimalComparison,
        afterRound, afterMultiply, afterMultiplyColumn, afterTens, afterUnits, afterFraction, afterPlace,
        afterComparison, afterSubtraction, InkTriangle.threeProgramMastery, gain])
  have factors : Preparation.Achievable InkDecimal.weights afterTrial InkFactors.factorsProgram 755 29 :=
    InkFactors.factors_after_trial ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have prime : Preparation.Achievable InkDecimal.weights afterFactors InkFactors.primeProgram 755 29 :=
    InkFactors.prime_after_trial ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
  have facts : afterPrime InkTriangle.unorderedFacts := by
    simp [afterPrime, afterFactors, afterTrial, afterFractionComparison, afterInterleaved, afterGcd,
      afterDivision, afterDecimalComparison, afterRound, afterMultiply, afterMultiplyColumn,
      afterTens, afterUnits, afterFraction, afterPlace, afterComparison, afterSubtraction,
      InkTriangle.threeProgramMastery, gain]
  have lcmColumn : Preparation.Achievable InkDecimal.weights afterPrime InkLcm.addColumn 111 41 :=
    InkLcm.add_column_from_triangular facts
  have lcmCompare : Preparation.Achievable InkDecimal.weights afterLcmColumn InkLcm.compareBand 65 23 :=
    InkLcm.comparison_from_triangular (Or.inl facts)
  have lcmLane : Preparation.Achievable InkDecimal.weights afterLcmCompare (InkLcm.lane true) 36 5 :=
    InkLcm.advancing_lane_from_column ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
  have lcm : Preparation.Achievable InkDecimal.weights afterLcmLane InkLcm.program 223 18 :=
    InkLcm.lcm_after_compare_and_lane ⟨_, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩
      ⟨_, Or.inr rfl, Procedure.Equivalent.refl _⟩
  have prepared : Prepared InkDecimal.empty studySteps := by
    apply Prepared.cons InkTriangle.unordered_acquirable
    apply Prepared.cons InkTriangle.column_from_unordered
    apply Prepared.cons InkTriangle.sweep_from_short_column
    apply Prepared.cons (InkSubtract.subtraction_after_addition_column
      ⟨InkDecimal.column, Or.inl (Or.inr rfl), Procedure.Equivalent.refl _⟩)
    apply Prepared.cons (InkCompare.comparison_after_subtraction
      ⟨InkSubtract.program, Or.inr rfl, Procedure.Equivalent.refl _⟩)
    apply Prepared.cons InkPlaces.place_cold
    apply Prepared.cons InkPlaces.fraction_cold
    apply Prepared.cons InkMultiply.units_acquirable
    apply Prepared.cons InkMultiply.tens_acquirable
    apply Prepared.cons multiplyColumn
    apply Prepared.cons (InkMultiply.program_from_mastered_column
      ⟨InkMultiply.column, Or.inr rfl, Procedure.Equivalent.refl _⟩)
    apply Prepared.cons rounding
    apply Prepared.cons decimalComparison
    apply Prepared.cons division
    apply Prepared.cons gcd
    apply Prepared.cons interleaved
    apply Prepared.cons fractionComparison
    apply Prepared.cons trial
    apply Prepared.cons factors
    apply Prepared.cons prime
    exact .cons lcmColumn (.cons lcmCompare (.cons lcmLane (.cons lcm (.nil _))))

  have targets : studySteps.map Repertoire.StudyStep.target = repertoire.vertices := rfl
  exact study_prepared ports prepared
    (fun step member => targets ▸ List.mem_map_of_mem member)
    (targets.symm ▸ repertoire.nodup) (fun _ impossible => impossible.elim)
    (fun _ _ impossible => impossible.elim) SkillCost.zero

/-- One prescription prepares all sixteen tasks under a common study-peak limit. -/
theorem passes_joint :
    repertoire.Passes InkDecimal.weights ports demand (fun _ _ charge => charge.peak ≤ 58) := by
  apply pass_exam ports checked_study method
  intro tag input
  obtain ⟨_, _, charge, _, called, _⟩ := checked_calls tag input
  obtain ⟨_, _, _, _, _, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) InkDecimal.weights repertoire.curriculum
      (fun _ : Tag => ()) ports (fun _ : Unit => InkDecimal.empty)).mp called
  refine ⟨_, called, ?_⟩
  change max 58 0 ≤ 58
  decide

end Grade4.Joint
