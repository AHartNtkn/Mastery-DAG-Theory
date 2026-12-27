import InkAdditionRepresentation
import InkCodeExecution
import InkDAG

/-! Four preparations for natural-number addition on the canonical aligned decimal
worksheet. The same written sweep is the standing entry in every case. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkStandingAddition

open Ink Ink.Control SkillModel Contracts
open Grade4.InkDecimal

inductive Plan where
  | direct
  | facts
  | column
  | factsColumn

abbrev factTerm : Term limits := Term.ofCode digitFacts
abbrev columnTerm : Term limits := Term.ofCode column
abbrev sweepTerm : Term limits := Term.ofCode program

def vertices : Plan → List (Term limits)
  | .direct => [sweepTerm]
  | .facts => [factTerm, sweepTerm]
  | .column => [columnTerm, sweepTerm]
  | .factsColumn => [factTerm, columnTerm, sweepTerm]

/-- The prerequisite relation includes the strict transitive edge in the last plan. -/
inductive Before : Plan → Term limits → Term limits → Prop where
  | factsSweep : Before .facts factTerm sweepTerm
  | columnSweep : Before .column columnTerm sweepTerm
  | bothFactsColumn : Before .factsColumn factTerm columnTerm
  | bothColumnSweep : Before .factsColumn columnTerm sweepTerm
  | bothFactsSweep : Before .factsColumn factTerm sweepTerm

def organization (plan : Plan) : DAG.Organization limits where
  entry := sweepTerm
  dag :=
    { vertices := vertices plan
      nodup := by cases plan <;> simp [vertices, Term.ofCode, Term.splice, digitFacts, column, finishColumn, program]
      before := Before plan
      ends := by intro _ _ edge; cases edge <;> simp [vertices]
      irrefl := by intro term edge; cases edge
      trans := by intro _ _ _ first second; cases first <;> cases second; exact .bothFactsSweep }

private theorem entry_learned (plan : Plan) : sweepTerm ∈ (organization plan).memory.procedures := by
  cases plan <;> simp [organization, DAG.Organization.memory, vertices]

/-- A common sufficient capacity, computed from the largest written address list. -/
noncomputable def capacity : Nat :=
  max (max (organization .direct).memory.addresses.length (organization .facts).memory.addresses.length)
    (max (organization .column).memory.addresses.length (organization .factsColumn).memory.addresses.length)

private theorem fits (plan : Plan) : Ink.Control.Fits capacity (organization plan).memory := by
  classical
  let addresses := (organization plan).memory.addresses
  have room : addresses.length ≤ capacity := by
    cases plan <;> dsimp [addresses, capacity] <;> omega
  let encode (address : {value // value ∈ addresses}) : Fin capacity :=
    ⟨addresses.idxOf address.val, Nat.lt_of_lt_of_le
      (List.idxOf_lt_length_iff.mpr address.property) room⟩
  refine ⟨encode, ?_⟩
  intro a b same
  apply Subtype.ext
  have index : addresses.idxOf a.val = addresses.idxOf b.val := congrArg Fin.val same
  have found (address : {value // value ∈ addresses}) :
      addresses[addresses.idxOf address.val]'(List.idxOf_lt_length_iff.mpr address.property) =
        address.val := List.getElem_idxOf _
  calc
    a.val = addresses[addresses.idxOf a.val]'(List.idxOf_lt_length_iff.mpr a.property) := (found a).symm
    _ = addresses[addresses.idxOf b.val]'(List.idxOf_lt_length_iff.mpr b.property) := by
      simp only [index]
    _ = b.val := found b

private theorem completed_of_eval {memory : Memory limits} {code : Code limits}
    {fuel : Nat} {input output : Board limits} {accepted : Bool}
    {trace : SkillModel.Trace (Code limits)}
    (ran : eval fuel code input = some ((output, accepted), trace)) :
    Study.Completed memory (Term.ofCode code) input := by
  obtain ⟨actual, path, _⟩ := ofCode_execution ran memory []
  exact ⟨output, accepted, actual, path.run⟩

/-- Reuse is justified by a completed run that enters the guarded body. -/
private theorem sweep_scope (memory : Memory limits) :
    ∃ board, Study.SweepHead memory (Study.Completed memory sweepTerm)
      hasColumn columnTerm board ∧ sees board hasColumn = true := by
  obtain ⟨output, trace, ran, _⟩ := solves_addition (0, 0)
  exact ⟨display (0, 0), .entry (completed_of_eval ran), (sweep_starts_digit_pair 0 0).2⟩

private theorem column_scope (memory : Memory limits) :
    ∃ board, Study.Completed memory columnTerm board := by
  obtain ⟨⟨output, accepted⟩, actions, fuel, trace, ran⟩ := column_starts_digit_pair 0 0
  exact ⟨display (0, 0), completed_of_eval (Procedure.eval_iff_exists_actions.mpr ⟨actions, ran⟩)⟩

section Study

variable {earlier resulting : Memory limits} {scope : Study.Scope limits}

private theorem studyFact :
    Study.Derives weights earlier resulting .study scope factTerm 104 103 :=
  .lookup .stop

private theorem studyTail :
    Study.Derives weights earlier resulting .study scope (Term.ofCode finishColumn) 89 41 :=
  .lookup (.lookup (.lookup (.move .stop)))

private theorem studyColumn :
    Study.Derives weights earlier resulting .study scope columnTerm 193 103 :=
  .lookup studyTail

private theorem reuseFact (known : factTerm ∈ earlier.procedures)
    (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm 93 41 :=
  .reuse (source := digitFacts) invoked known (.lookup .stop) studyTail

private theorem reuseColumn (known : columnTerm ∈ earlier.procedures)
    (invoked : ∃ board, scope board) :
    Study.Derives weights earlier resulting .study scope columnTerm 15 3 :=
  .reuse (source := column) (rest := .stop) invoked known
    (.lookup (.lookup (.lookup (.lookup (.move .stop))))) .stop

private noncomputable abbrev Earlier (plan : Plan) (term : Term limits) := (organization plan).ancestors term

private abbrev Acquires (plan : Plan) (term : Term limits) (work peak : Nat) :=
  let earlier := Earlier plan term
  let resulting := Study.install earlier term
  Study.Derives weights earlier resulting .study (Study.Completed resulting term) term work peak

private theorem directSweep : Acquires .direct sweepTerm 197 105 :=
  .sweep studyColumn .stop

private theorem factsSweep : Acquires .facts sweepTerm 97 43 :=
  .sweep (reuseFact ((organization .facts).mem_ancestors _ _ |>.mpr Before.factsSweep)
    (sweep_scope _)) .stop

private theorem columnSweep : Acquires .column sweepTerm 19 5 :=
  .sweep (reuseColumn ((organization .column).mem_ancestors _ _ |>.mpr Before.columnSweep)
    (sweep_scope _)) .stop

private theorem bothColumn : Acquires .factsColumn columnTerm 93 41 :=
  reuseFact ((organization .factsColumn).mem_ancestors _ _ |>.mpr Before.bothFactsColumn) (column_scope _)

private theorem bothSweep : Acquires .factsColumn sweepTerm 19 5 :=
  .sweep (reuseColumn ((organization .factsColumn).mem_ancestors _ _ |>.mpr Before.bothColumnSweep)
    (sweep_scope _)) .stop

end Study

private def effort (plan : Plan) : Term limits → Effort
  | .sweep .. => match plan with
      | .direct => ⟨197, 105, 0⟩
      | .facts => ⟨97, 43, 0⟩
      | _ => ⟨19, 5, 0⟩
  | .inferAt _ .stop => ⟨104, 103, 0⟩
  | _ => match plan with
      | .factsColumn => ⟨93, 41, 0⟩
      | _ => ⟨193, 103, 0⟩

/-- Attained preparation charges, including the standing link. -/
def attained : Plan → SkillCost
  | .direct => ⟨199, 105, 0, 0, 0⟩
  | .facts => ⟨203, 103, 0, 0, 0⟩
  | .column => ⟨214, 103, 0, 0, 0⟩
  | .factsColumn => ⟨218, 103, 0, 0, 0⟩

theorem prepares (plan : Plan) : DAG.Prepares weights capacity (organization plan) (attained plan) := by
  refine ⟨entry_learned plan, fits plan, effort plan, ?_, ?_⟩
  · intro term member
    cases plan
    · change term ∈ [sweepTerm] at member
      obtain rfl := List.mem_singleton.mp member
      exact directSweep
    · change term ∈ [factTerm, sweepTerm] at member
      simp at member
      rcases member with rfl | rfl
      · exact studyFact
      · exact factsSweep
    · change term ∈ [columnTerm, sweepTerm] at member
      simp at member
      rcases member with rfl | rfl
      · exact studyColumn
      · exact columnSweep
    · change term ∈ [factTerm, columnTerm, sweepTerm] at member
      simp at member
      rcases member with rfl | rfl | rfl
      · exact studyFact
      · exact bothColumn
      · exact bothSweep
  · cases plan <;> rfl

/-- Every preparation serves the same semantic task from the same worksheet convention,
at any shared recognition law. -/
theorem solves (plan : Plan) (law : Overlap.Law) :
    Study.Solves InkAdditionRepresentation.canonical weights law (organization plan).memory := by
  intro tag displayed
  let input := (InkAdditionRepresentation.canonical tag).abstractInput displayed
  have shown : display input = displayed.val :=
    congrArg Subtype.val (Representation.encode_abstractInput displayed)
  obtain ⟨output, trace, ran, answer⟩ := solves_addition input
  obtain ⟨actual, _, guaranteed⟩ :=
    ofCode_guarantees (prices := weights) (law := law) ran (entry_learned plan) rfl
  refine ⟨?_, ?_⟩
  · rw [← shown]
    exact guaranteed.1
  · intro billed board submitted
    rw [← shown] at submitted
    obtain ⟨rfl, _⟩ := guaranteed.2 billed board submitted
    exact ((InkAdditionRepresentation.canonical tag).accepts_readout_iff displayed board).mpr
      ⟨input.1 + input.2, answer, rfl⟩

theorem feasible (plan : Plan) (law : Overlap.Law) :
    DAG.Feasible InkAdditionRepresentation.canonical weights law capacity (organization plan)
      (Study.checks InkAdditionRepresentation.canonical weights law (organization plan).memory
        (attained plan)) :=
  ⟨attained plan, prepares plan, solves plan law, rfl⟩

private abbrev Association := Observation limits × Consequence limits

private theorem column_cases_in_sweep (association : Association)
    (member : association ∈ (instructions columnTerm).flatMap casesAt) :
    association ∈ (instructions sweepTerm).flatMap casesAt := by
  obtain ⟨term, instruction, supported⟩ := List.mem_flatMap.mp member
  apply List.mem_flatMap.mpr
  refine ⟨term, ?_, supported⟩
  change term ∈ sweepTerm :: (instructions columnTerm ++ instructions (.stop : Term limits))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ instruction)

private theorem same_associations_plain (association : Association) :
    association ∈ (organization .column).memory.associations ↔
      association ∈ (organization .direct).memory.associations := by
  change association ∈ (instructions columnTerm).flatMap casesAt ++
      ((instructions sweepTerm).flatMap casesAt ++ []) ↔
    association ∈ (instructions sweepTerm).flatMap casesAt ++ []
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim (column_cases_in_sweep _) id, Or.inr⟩

private theorem same_associations_facts (association : Association) :
    association ∈ (organization .factsColumn).memory.associations ↔
      association ∈ (organization .facts).memory.associations := by
  change association ∈ (instructions factTerm).flatMap casesAt ++
      ((instructions columnTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])) ↔
    association ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  simp only [List.append_nil, List.mem_append]
  exact ⟨fun member => member.elim Or.inl (fun rest => Or.inr (rest.elim (column_cases_in_sweep _) id)),
    fun member => member.elim Or.inl (fun rest => Or.inr (Or.inr rest))⟩

private theorem direct_associations_in_facts :
    (organization .direct).memory.associations ⊆ (organization .facts).memory.associations := by
  intro association member
  change association ∈ (instructions factTerm).flatMap casesAt ++
    ((instructions sweepTerm).flatMap casesAt ++ [])
  exact List.mem_append_right _ member

private theorem priced_mem {first second : Memory limits} (included : first.associations ⊆ second.associations) :
    Overlap.mapResponses Consequence.responseKey first.associations ⊆
      Overlap.mapResponses Consequence.responseKey second.associations := by
  intro association member
  obtain ⟨source, known, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨source, included known, rfl⟩

/-- The standalone column duplicates cases already supplied by the sweep. Both
organization pairs have identical recognition profiles on every read. -/
theorem column_preserves_profiles (observed : Observation limits) (selected : Consequence limits) :
    responseProfile (organization .column).memory observed selected =
      responseProfile (organization .direct).memory observed selected ∧
    responseProfile (organization .factsColumn).memory observed selected =
      responseProfile (organization .facts).memory observed selected := by
  classical
  constructor
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_plain item).mp) member,
       fun member => priced_mem (fun item => (same_associations_plain item).mpr) member⟩) (fun _ => Iff.rfl) _
  · exact Overlap.profile_extensional (fun association =>
      ⟨fun member => priced_mem (fun item => (same_associations_facts item).mp) member,
       fun member => priced_mem (fun item => (same_associations_facts item).mpr) member⟩) (fun _ => Iff.rfl) _

/-- In isolation, adding digit facts can only increase the price of a fixed read
at a common recognition law. -/
theorem facts_read_price (law : Overlap.Law) (observed : Observation limits)
    (selected : Consequence limits) :
    law.price (responseProfile (organization .direct).memory observed selected) ≤
      law.price (responseProfile (organization .facts).memory observed selected) := by
  classical
  exact law.monotone (Overlap.profile_monotone (priced_mem direct_associations_in_facts) _ _)

private theorem no_terminal_lookup {table : Table limits} {tail : Term limits}
    {cue : Observation limits} {response : Consequence limits}
    (nonterminal : tail ≠ .stop) (known : (cue, response) ∈ casesAt (.inferAt table tail)) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  simp only [casesAt] at known
  split at known
  · simp at known
  · obtain ⟨row, _, entry⟩ := List.mem_filterMap.mp known
    cases resolved : answer table row.2 with
    | none => simp [resolved] at entry
    | some value =>
      have same : Consequence.deposit table.target value tail = response := by
        simpa [resolved] using congrArg (Option.map Prod.snd) entry
      subst response
      cases tail <;> simp [Consequence.responseKey, Term.responseKey] at nonterminal ⊢

private theorem no_terminal_in_direct {cue : Observation limits} {response : Consequence limits}
    (known : (cue, response) ∈ (organization .direct).memory.associations) :
    response.responseKey ≠ .deposit pairPort 0 .stop := by
  change (cue, response) ∈ (instructions sweepTerm).flatMap casesAt ++ [] at known
  simp only [List.append_nil] at known
  obtain ⟨term, instruction, learned⟩ := List.mem_flatMap.mp known
  simp only [sweepTerm, Term.ofCode, program, column, finishColumn, Term.splice, instructions,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at instruction
  rcases instruction with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨value, _, entry⟩ := List.mem_map.mp learned
    have same := congrArg (fun entry : Association => entry.2.responseKey) entry
    intro bad
    rw [bad] at same
    simp only [sweepCase] at same
    split at same <;> cases same
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · exact no_terminal_lookup (by intro same; cases same) learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned
  · simp [casesAt] at learned

private abbrev zeroBoard := displayRows [(0, 0)]
private abbrev zeroObservation : Observation limits := [(leftPort, some 0), (rightPort, some 0)]

private theorem terminal_is_learned :
    (zeroObservation, Consequence.deposit pairPort 0 .stop) ∈
      (organization .facts).memory.associations := by
  change _ ∈ (instructions factTerm).flatMap casesAt ++ ((instructions sweepTerm).flatMap casesAt ++ [])
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨factTerm, List.mem_cons_self, ?_⟩
  change _ ∈ casesAt (.inferAt pairTable .stop)
  rw [casesAt, if_neg (by decide : ¬ pairTable.inputs.isEmpty = true)]
  apply List.mem_filterMap.mpr
  refine ⟨(0, [0, 0]), pair_mem.mpr ⟨0, 0, rfl⟩, ?_⟩
  rw [show answer pairTable [0, 0] = some 0 by decide +kernel]
  rfl

/-- On the zero worksheet, the standing entry takes the sweep guard and then
pays to read exactly the two digit operands. -/
theorem zero_worksheet_sum_read (plan : Plan) :
    let memory := (organization plan).memory
    let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
    let sumState : State limits := ⟨zeroBoard, .enter columnTerm, stack⟩
    ∃ guardInterval sumInterval next,
      Step memory (State.start sweepTerm zeroBoard) guardInterval sumState ∧
      Step memory sumState sumInterval next ∧
      sumInterval.recognition = some (responseProfile memory
        (operandFacts pairTable zeroBoard)
        (lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard)) := by
  let memory := (organization plan).memory
  let stack := [Frame.sweep hasColumn columnTerm (.stop : Term limits)]
  let result := lookupResult memory pairTable (Term.ofCode finishColumn) zeroBoard stack
  exact ⟨_, result.1, result.2, Step.sweep zeroBoard [] hasColumn columnTerm .stop,
    Step.lookup zeroBoard stack pairTable (Term.ofCode finishColumn), rfl⟩

/-- For 0 + 0 the first sum lookup has an extra compatible response when
standalone facts were studied. The rival deposits the same glyph and then stops.
The sweep's lookup deposits it and continues the column. -/
theorem facts_add_a_compatible_rival :
    let observed := operandFacts pairTable zeroBoard
    let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
    (responseProfile (organization .direct).memory observed selected).compatibleRivals <
      (responseProfile (organization .facts).memory observed selected).compatibleRivals := by
  classical
  let observed := operandFacts pairTable zeroBoard
  let selected := lookupResponse pairTable (Term.ofCode finishColumn) zeroBoard
  let rival : Consequence limits := .deposit pairPort 0 .stop
  let direct := Overlap.mapResponses Consequence.responseKey (organization .direct).memory.associations
  let facts := Overlap.mapResponses Consequence.responseKey (organization .facts).memory.associations
  have distinct : rival ≠ selected.responseKey := by
    have resolved : selected = .deposit pairPort 0 (Term.ofCode finishColumn) := by
      have readAnswer : (pairTable.inputs.mapM (sample zeroBoard)).bind (answer pairTable) = some 0 := by
        decide +kernel
      simp [selected, lookupResponse, readAnswer, show pairTable.target = pairPort from rfl]
    rw [resolved]
    simp [rival, Consequence.responseKey, Term.ofCode, finishColumn, Term.splice, Term.responseKey]
  have sameRead : observed = zeroObservation := rfl
  have familiar : rival ∈ Overlap.compatibleResponses facts observed selected.responseKey := by
    apply Overlap.mem_compatibleResponses.mpr
    refine ⟨distinct, observed, ?_, ?_, ?_⟩
    · rw [sameRead]
      exact List.mem_map.mpr ⟨(zeroObservation, rival), terminal_is_learned, rfl⟩
    · exact ⟨(leftPort, some 0), by rw [sameRead]; simp, by rw [sameRead]; simp⟩
    · rw [sameRead]
      simp [Overlap.Compatible, zeroObservation, leftPort, rightPort]
  have fresh : rival ∉ Overlap.compatibleResponses direct observed selected.responseKey := by
    intro member
    obtain ⟨_, cue, acquired, _, _⟩ := Overlap.mem_compatibleResponses.mp member
    obtain ⟨⟨_, source⟩, known, eq⟩ := List.mem_map.mp acquired
    obtain ⟨rfl, same⟩ := Prod.mk.inj eq
    exact no_terminal_in_direct known same
  have included :
      rival :: Overlap.compatibleResponses direct observed selected.responseKey ⊆
        Overlap.compatibleResponses facts observed selected.responseKey := by
    intro response present
    rcases List.mem_cons.mp present with rfl | alternative
    · exact familiar
    · obtain ⟨different, cue, learned, shared, compatible⟩ := Overlap.mem_compatibleResponses.mp alternative
      exact Overlap.mem_compatibleResponses.mpr
        ⟨different, cue, priced_mem direct_associations_in_facts learned, shared, compatible⟩
  have nodup := List.nodup_cons.mpr ⟨fresh, Overlap.compatibleResponses_nodup direct observed selected.responseKey⟩
  exact nodup.length_le_of_subset included

private def physicalBill (trace : List (Nat × Nat × Nat)) : Effort :=
  ⟨(trace.map (fun interval => weights.tick * interval.1)).sum,
    trace.foldr (fun interval peak => max (weights.slot * interval.2.1) peak) 0,
    (trace.map (fun interval => interval.2.2)).sum⟩

private theorem zero_bill (trace : Ink.Control.Trace) :
    charge weights Overlap.zeroLaw trace = physicalBill (trace.map Interval.physicalCharges) := by
  unfold charge physicalBill
  simp only [List.map_map, List.foldr_map, Interval.physicalCharges]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro interval _
  cases interval.recognition <;> rfl

/-- On every input all four standing entries have exactly the same execution
charge when the shared price of recognition is zero. The statement concerns
actual submissions, including the physical slots and marks. -/
theorem common_execution_at_zero_law (input : Nat × Nat) :
    ∃ execution : Effort, ∀ plan, ∃ output trace,
      Submitted (organization plan).memory (display input) trace output ∧
      charge weights Overlap.zeroLaw trace = execution ∧
      Guarantees weights Overlap.zeroLaw (organization plan).memory (display input)
        (fun board cost => readout board = some (input.1 + input.2) ∧ cost = execution) := by
  obtain ⟨output, sourceTrace, evaluated, answer⟩ := solves_addition input
  refine ⟨physicalBill (sourceTrace.map (sourceCharges 0)), ?_⟩
  intro plan
  obtain ⟨trace, path, physical⟩ := ofCode_execution evaluated (organization plan).memory []
  have paid := (zero_bill trace).trans (congrArg physicalBill physical)
  refine ⟨output, trace, ⟨sweepTerm, entry_learned plan, rfl, path.run⟩, paid, ?_, ?_⟩
  · exact ⟨sweepTerm, entry_learned plan, rfl, path.finishes (.submit output)⟩
  · rintro other board ⟨entry, _, linked, ran⟩
    have same : entry = sweepTerm := (Option.some.inj linked).symm
    subst entry
    obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
    exact ⟨answer, paid⟩

/-- A comparison of the attained witnesses. The direct preparation uses less
investment, while all three preparations with reuse have the same lower study peak. -/
theorem attained_tradeoff :
    (attained .direct).investment < (attained .facts).investment ∧
    (attained .facts).investment < (attained .column).investment ∧
    (attained .column).investment < (attained .factsColumn).investment ∧
    (attained .facts).peak < (attained .direct).peak ∧
    (attained .facts).peak = (attained .column).peak ∧
    (attained .column).peak = (attained .factsColumn).peak := by decide

private theorem cold_column_peak {earlier resulting : Memory limits}
    {scope : Study.Scope limits} {term : Term limits} {work peak : Nat}
    (derived : Study.Derives weights earlier resulting .study scope term work peak)
    (shape : term = columnTerm) (unprepared : earlier.procedures = []) : 103 ≤ peak := by
  change term = .inferAt pairTable (Term.ofCode finishColumn) at shape
  cases derived with
  | lookup tail =>
    cases shape
    exact Nat.le_max_left 103 _
  | reuse _ known _ _ => simp [unprepared] at known
  | _ => cases shape

private theorem cold_sweep_peak {earlier resulting : Memory limits}
    {scope : Study.Scope limits} {term : Term limits} {work peak : Nat}
    (derived : Study.Derives weights earlier resulting .study scope term work peak)
    (shape : term = sweepTerm) (unprepared : earlier.procedures = []) : 105 ≤ peak := by
  change term = .sweep hasColumn columnTerm .stop at shape
  cases derived with
  | sweep child _ =>
    cases shape
    exact Nat.le_trans (Nat.add_le_add_left (cold_column_peak child rfl unprepared) 2)
      (Nat.le_max_left _ _)
  | reuse _ known _ _ => simp [unprepared] at known
  | _ => cases shape

private theorem direct_preparation_peak {paid : SkillCost}
    (prepared : DAG.Prepares weights capacity (organization .direct) paid) : 105 ≤ paid.peak := by
  obtain ⟨_, _, effort, learned, rfl⟩ := prepared
  have noPrior : ((organization .direct).ancestors sweepTerm).procedures = [] := by
    have absent : ¬ Before .direct sweepTerm sweepTerm := by intro edge; cases edge
    simp [DAG.Organization.ancestors, organization, vertices, absent]
  have peak := cold_sweep_peak (learned sweepTerm (entry_learned .direct)) rfl noPrior
  exact Nat.le_trans peak (Nat.le_max_left _ _)

private abbrev AdditionInput (_ : Unit) := Nat × Nat

private def peakLimit (test : Study.Check AdditionInput) : Prop := test.2.peak ≤ 103

/-- The column prerequisite passes a study-peak ceiling that rules out every
preparation of the direct organization. The ceiling applies at every shared
recognition law because it constrains acquisition. -/
theorem column_passes_peak_limit (law : Overlap.Law) :
    DAG.Passes InkAdditionRepresentation.canonical weights law capacity (organization .column) peakLimit ∧
      ¬ DAG.Passes InkAdditionRepresentation.canonical weights law capacity (organization .direct) peakLimit := by
  constructor
  · refine ⟨_, feasible .column law, ?_⟩
    rintro ⟨⟨tag, input⟩, actual⟩ ⟨shown, trace, output, means, submitted, rfl⟩
    exact Nat.le_refl 103
  · rintro ⟨_, ⟨preparation, prepared, solved, rfl⟩, within⟩
    obtain ⟨shown, means⟩ := (InkAdditionRepresentation.canonical ()).covers (0, 0)
    obtain ⟨entry, learned, linked, finishes⟩ := (solved () shown).1
    obtain ⟨trace, output, ran⟩ := finishes.some_submission
    let execution := charge weights law trace
    let total := preparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩
    have check := within (⟨⟨(), (0, 0)⟩, total⟩ : Study.Check AdditionInput)
      ⟨shown, trace, output, means, ⟨entry, learned, linked, ran⟩, rfl⟩
    have lower := direct_preparation_peak prepared
    change max preparation.peak 0 ≤ 103 at check
    omega

/-- A lower bound from the written moves, lookups and sweeps. This calculation
counts no bindings in portions studied through intact reuse. -/
private def writtenWork (demand : Nat → Nat) : Term limits → Nat
  | .move _ rest => 1 + writtenWork demand rest
  | .inferAt table rest => table.inputs.length + 2 + demand (max 1 table.rows.length) + writtenWork demand rest
  | .sweep _ body rest => 3 + demand 1 + writtenWork demand body + writtenWork demand rest
  | _ => 0

private theorem splice_work (source : Code limits) (rest : Term limits) :
    writtenWork (fun _ => 0) (Term.splice source rest) ≤
      writtenWork (fun _ => 0) (Term.ofCode source) + writtenWork (fun _ => 0) rest := by
  induction source generalizing rest with
  | stop => simp [Term.ofCode, Term.splice, writtenWork]
  | move step tail ih =>
    have lower := ih rest
    simp only [Term.ofCode, Term.splice, writtenWork] at lower ⊢
    omega
  | inferAt table tail ih =>
    have lower := ih rest
    simp only [Term.ofCode, Term.splice, writtenWork] at lower ⊢
    omega
  | require sensor tail ih =>
    cases sensor <;> exact Nat.zero_le _
  | sweep sensor body tail bodyIH tailIH =>
    have lower := tailIH rest
    simp only [Term.ofCode, Term.splice, writtenWork] at lower ⊢
    omega

private theorem work_bounds {earlier resulting : Memory limits}
    {mode : Study.Mode} {scope : Study.Scope limits} {term : Term limits} {work peak : Nat}
    (derived : Study.Derives weights earlier resulting mode scope term work peak) :
    writtenWork (fun _ => 0) term ≤ work ∧
      (earlier.procedures = [] → mode = .study → writtenWork id term ≤ work) := by
  induction derived with
  | @move mode scope step rest work peak tail ih =>
    have physical := ih.1
    exact ⟨Nat.add_le_add_left physical _, fun empty studied =>
      Nat.add_le_add_left (ih.2 empty studied) _⟩
  | @lookup mode scope table rest work peak tail ih =>
    have physical := ih.1
    cases mode
    · constructor
      · change table.inputs.length + 2 + 0 + writtenWork (fun _ => 0) rest ≤
          1 * (table.inputs.length + 2) + 1 * max 1 table.rows.length + work
        omega
      · intro empty _
        have cold := ih.2 empty rfl
        change table.inputs.length + 2 + max 1 table.rows.length + writtenWork id rest ≤
          1 * (table.inputs.length + 2) + 1 * max 1 table.rows.length + work
        omega
    · constructor
      · change table.inputs.length + 2 + 0 + writtenWork (fun _ => 0) rest ≤
          1 * (table.inputs.length + 2) + 0 + work
        omega
      · intro _ equal
        cases equal
  | @sweep mode scope sensor body rest bodyWork bodyPeak restWork restPeak child tail childIH tailIH =>
    have bodyPhysical := childIH.1
    have restPhysical := tailIH.1
    cases mode
    · constructor
      · change 3 + 0 + writtenWork (fun _ => 0) body + writtenWork (fun _ => 0) rest ≤
          3 + 1 + bodyWork + restWork
        omega
      · intro empty _
        have bodyCold := childIH.2 empty rfl
        have restCold := tailIH.2 empty rfl
        change 3 + 1 + writtenWork id body + writtenWork id rest ≤ 3 + 1 + bodyWork + restWork
        omega
    · constructor
      · change 3 + 0 + writtenWork (fun _ => 0) body + writtenWork (fun _ => 0) rest ≤
          3 + 0 + bodyWork + restWork
        omega
      · intro _ equal
        cases equal
  | reuse _ known _ _ sourceIH tailIH =>
    exact ⟨Nat.le_trans (splice_work _ _) (Nat.add_le_add sourceIH.1 tailIH.1),
      fun empty _ => by simp [empty] at known⟩
  | _ => exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

private theorem column_preparation_investment {paid : SkillCost}
    (prepared : DAG.Prepares weights capacity (organization .column) paid) :
    213 ≤ paid.investment := by
  obtain ⟨_, _, effort, learned, rfl⟩ := prepared
  have noPrior : ((organization .column).ancestors columnTerm).procedures = [] := by
    have absent (term : Term limits) : ¬ Before .column term columnTerm := by intro edge; cases edge
    simp [DAG.Organization.ancestors, organization, vertices, absent]
  have columnKnown : columnTerm ∈ (organization .column).dag.vertices := by simp [organization, vertices]
  have columnBound : 193 ≤ (effort columnTerm).work :=
    (work_bounds (learned columnTerm columnKnown)).2 noPrior rfl
  have sweepBound : 18 ≤ (effort sweepTerm).work :=
    (work_bounds (learned sweepTerm (entry_learned .column))).1
  change 213 ≤ (effort columnTerm).work + ((effort sweepTerm).work + 2)
  omega

private def investmentLimit (test : Study.Check AdditionInput) : Prop := test.2.investment ≤ 199

/-- The direct preparation passes an investment ceiling that rules out every
preparation of the column-before-sweep organization. -/
theorem direct_passes_investment_limit (law : Overlap.Law) :
    DAG.Passes InkAdditionRepresentation.canonical weights law capacity (organization .direct) investmentLimit ∧
      ¬ DAG.Passes InkAdditionRepresentation.canonical weights law capacity (organization .column)
        investmentLimit := by
  constructor
  · refine ⟨_, feasible .direct law, ?_⟩
    rintro ⟨⟨tag, input⟩, actual⟩ ⟨shown, trace, output, means, submitted, rfl⟩
    exact Nat.le_refl 199
  · rintro ⟨_, ⟨preparation, prepared, solved, rfl⟩, within⟩
    obtain ⟨shown, means⟩ := (InkAdditionRepresentation.canonical ()).covers (0, 0)
    obtain ⟨entry, learned, linked, finishes⟩ := (solved () shown).1
    obtain ⟨trace, output, ran⟩ := finishes.some_submission
    let execution := charge weights law trace
    let total := preparation.add ⟨0, 0, execution.work, execution.live, execution.marks⟩
    have check := within (⟨⟨(), (0, 0)⟩, total⟩ : Study.Check AdditionInput)
      ⟨shown, trace, output, means, ⟨entry, learned, linked, ran⟩, rfl⟩
    have lower := column_preparation_investment prepared
    change preparation.investment + 0 ≤ 199 at check
    omega

/-- The direct and column-before-sweep organizations are incomparable at the
shared calibration. One passes the investment limit and the other passes the
study-peak limit. -/
theorem direct_column_incomparable (law : Overlap.Law) :
    ¬ DAG.DominatesAt InkAdditionRepresentation.canonical InkAdditionRepresentation.canonical
        weights law capacity (organization .direct) (organization .column) ∧
    ¬ DAG.DominatesAt InkAdditionRepresentation.canonical InkAdditionRepresentation.canonical
        weights law capacity (organization .column) (organization .direct) := by
  constructor
  · intro dominates
    have preserves := (DAG.dominatesAt_iff_downward_limits InkAdditionRepresentation.canonical
      InkAdditionRepresentation.canonical weights law capacity _ _).mp dominates
    have lower : Order.Lower Study.CheckLe peakLimit := by
      intro point upper comparable accepted
      exact Nat.le_trans comparable.2.2.1 accepted
    exact (column_passes_peak_limit law).2 (preserves peakLimit lower (column_passes_peak_limit law).1)
  · intro dominates
    have preserves := (DAG.dominatesAt_iff_downward_limits InkAdditionRepresentation.canonical
      InkAdditionRepresentation.canonical weights law capacity _ _).mp dominates
    have lower : Order.Lower Study.CheckLe investmentLimit := by
      intro point upper comparable accepted
      exact Nat.le_trans comparable.2.1 accepted
    exact (direct_passes_investment_limit law).2
      (preserves investmentLimit lower (direct_passes_investment_limit law).1)

end Grade4.InkStandingAddition
