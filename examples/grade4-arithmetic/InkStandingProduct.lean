import InkProductReuse
import InkMultiplyLayout
import InkCodeExecution
import InkDAG

/-! Standing recall of the adjacent worksheet's two-write elementary product. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace Grade4.InkStandingProduct

open Ink Ink.Control InkDecimal InkProductReuse SkillModel
open InkMultiply hiding displayOperands

private abbrev low := productLowFacts
private abbrev high := productHighFacts
private abbrev sevenFiveCue : List (Glyph limits) := [digitGlyph 7, digitGlyph 5]

/-- The operands at their ordinary adjacent-column sites. -/
def operands : Field limits :=
  ⟨low.inputs, by decide, low.ordered⟩

private def remaining (table : Table limits) : Table limits :=
  {table with
    rows := table.rows.filter (fun row => row.2 != sevenFiveCue)
    bounded := Nat.le_trans (List.length_filter_le ..) table.bounded
    proper := ⟨table.proper.1.filter _, fun row member => table.proper.2 row (List.mem_filter.mp member).1⟩}

private abbrev otherLow := remaining low
private abbrev otherHigh := remaining high

/-- The two-write product procedure on the other 99 operand pairs. -/
def otherProducts : Code limits :=
  .inferAt otherLow (.inferAt otherHigh .stop)

private abbrev entry : Term limits := .recall operands
private abbrev specialTerm := Term.ofCode sevenFive
private abbrev remainingTerm := Term.ofCode otherProducts

private def initialRowCount : Term limits → Nat
  | .inferAt table _ => table.rows.length
  | _ => 0

private theorem products_distinct : specialTerm ≠ remainingTerm := by
  intro same
  have lengths := congrArg initialRowCount same
  change 1 = 99 at lengths
  omega

/-- The two product procedures and the recall instruction are studied independently.
The acquired products supply the recall responses during execution. -/
def organization : DAG.Organization limits where
  entry := entry
  dag :=
    { vertices := [entry, specialTerm, remainingTerm]
      nodup := by
        have first : entry ≠ specialTerm := by intro same; cases same
        have second : entry ≠ remainingTerm := by intro same; cases same
        simp [first, second, products_distinct]
      before := fun _ _ => False
      ends := fun _ _ absent => absent.elim
      irrefl := fun _ absent => absent
      trans := fun _ _ _ absent _ => absent }

/-- Both product procedures are acquired, with the operand recall as standing entry. -/
def memory : Memory limits := organization.memory

private theorem fits : Fits memory.addresses.length memory := by
  classical
  let encode (address : {value // value ∈ memory.addresses}) : Fin memory.addresses.length :=
    ⟨memory.addresses.idxOf address.val, List.idxOf_lt_length_iff.mpr address.property⟩
  refine ⟨encode, ?_⟩
  intro first second same
  apply Subtype.ext
  have indices : memory.addresses.idxOf first.val = memory.addresses.idxOf second.val :=
    congrArg Fin.val same
  have foundFirst := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr first.property)
  have foundSecond := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr second.property)
  simpa only [indices, foundSecond] using foundFirst.symm

/-- The actual three-vertex memory has a finite preparation including its standing link. -/
theorem prepares (prices : Weights) :
    ∃ charge, DAG.Prepares prices memory.addresses.length organization charge := by
  classical
  have acquires (term : Term limits) (inDAG : term ∈ organization.dag.vertices) :
      ∃ work peak,
        let earlier := organization.ancestors term
        let resulting := Study.install earlier term
        Study.Derives prices earlier resulting .study (Study.Completed resulting term) term work peak := by
    change term ∈ [entry, specialTerm, remainingTerm] at inDAG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inDAG
    rcases inDAG with rfl | rfl | rfl
    · exact ⟨_, _, .recall (by decide)⟩
    · exact ⟨_, _, .lookup (.lookup .stop)⟩
    · exact ⟨_, _, .lookup (.lookup .stop)⟩
  let cost (term : Term limits) : Effort :=
    if member : term ∈ organization.dag.vertices then
      ⟨(acquires term member).choose, (acquires term member).choose_spec.choose, 0⟩
    else ⟨0, 0, 0⟩
  refine ⟨DAG.preparationCharge prices organization cost, by simp [organization], fits, cost, ?_, rfl⟩
  intro term member
  simpa only [cost, dite_eq_left member] using (acquires term member).choose_spec.choose_spec

private def tensTerm (first second : Digit) : Term limits :=
  if first = 7 ∧ second = 5 then
    match Term.ofCode sevenFive with
    | .inferAt _ rest => rest
    | term => term
  else .inferAt otherHigh .stop

private def unitsWrite (first second : Digit) : Consequence limits :=
  .deposit low.target (digitGlyph (productLow first second)) (tensTerm first second)

private def afterUnits (first second : Digit) : Board limits :=
  write (displayOperands first second) low.target (digitGlyph (productLow first second))

/-- The input board with exactly the product units and tens written at their normal sites. -/
def writtenProduct (first second : Digit) : Board limits :=
  write (afterUnits first second) high.target (digitGlyph (productHigh first second))

private def matchingResponses (memory : Memory limits) (field : Field limits) (board : Board limits) :
    List (Consequence limits) :=
  memory.procedures.flatMap fun term =>
    ((casesAt term).filter (fun learned => Overlap.fullMatch learned.1 (field.observe board).facts)).map Prod.snd

private theorem open_iff {field : Field limits} {board : Board limits} {response : Consequence limits} :
    memory.OpenCases field board response ↔ response ∈ matchingResponses memory field board := by
  simp only [Memory.OpenCases, matchingResponses, List.mem_flatMap, List.mem_map, List.mem_filter,
    Overlap.fullMatch_iff]
  constructor
  · rintro ⟨term, belongs, cue, learned, agrees⟩
    exact ⟨term, belongs, (cue, response), ⟨learned, agrees⟩, rfl⟩
  · rintro ⟨term, belongs, ⟨cue, _⟩, ⟨learned, agrees⟩, rfl⟩
    exact ⟨term, belongs, cue, learned, agrees⟩

private theorem matching_unique : ∀ first second : Digit,
    matchingResponses memory operands (displayOperands first second) = [unitsWrite first second] := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' constructor

/-- Both digit sites admit precisely one recall response on each of the 100 operand pairs. -/
theorem recall_unique (first second : Digit) (response : Consequence limits) :
    memory.OpenCases operands (displayOperands first second) response ↔
      response = unitsWrite first second := by
  rw [open_iff, matching_unique, List.mem_singleton]

private def tensTable (first second : Digit) : Table limits :=
  match tensTerm first second with
  | .inferAt table _ => table
  | _ => high

private theorem identifies_tens (first second : Digit) :
    tensTerm first second = .inferAt (tensTable first second) .stop := by
  by_cases special : first = 7 ∧ second = 5 <;> simp [tensTerm, tensTable, special] <;> rfl

private theorem deposits_units (first second : Digit) :
    depositAt low.target (digitGlyph (productLow first second)) (displayOperands first second) =
      some (afterUnits first second) := by
  rfl

private theorem resolves_tens : ∀ first second : Digit,
    lookupResponse (tensTable first second) .stop (afterUnits first second) =
      .deposit high.target (digitGlyph (productHigh first second)) .stop := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' constructor

private theorem deposits_tens (first second : Digit) :
    depositAt high.target (digitGlyph (productHigh first second)) (afterUnits first second) =
      some (writtenProduct first second) := by
  rfl

private theorem tens_shape (first second : Digit) :
    (tensTable first second).inputs = low.inputs := by
  by_cases special : first = 7 ∧ second = 5 <;> simp [tensTable, tensTerm, special] <;> rfl

private noncomputable def recallInterval (first second : Digit) : Interval :=
  readMoment memory (operands.observe (displayOperands first second)).facts
    (unitsWrite first second) (physical ([] : List (Frame limits)) 4 3 1)

private noncomputable def tensInterval (first second : Digit) : Interval :=
  readMoment memory (operandFacts (tensTable first second) (afterUnits first second))
    (.deposit high.target (digitGlyph (productHigh first second)) .stop)
    (physical ([] : List (Frame limits)) 4 3 1)

/-- The two paid reads carry the controller's rivalry profiles in the actual prepared memory. -/
noncomputable def productTrace (first second : Digit) : Ink.Control.Trace :=
  [recallInterval first second, tensInterval first second]

private theorem path (first second : Digit) :
    UniqueRun memory (State.start (.recall operands) (displayOperands first second))
      (productTrace first second) (State.returned (writtenProduct first second) true) := by
  let board := displayOperands first second
  let units := afterUnits first second
  let table := tensTable first second
  let middle : State limits := ⟨units, .enter (.inferAt table .stop), []⟩
  have allowed := (recall_unique first second (unitsWrite first second)).mpr rfl
  have continuation : enter (tensTerm first second) = .enter (.inferAt table .stop) := by
    rw [identifies_tens]
    simp only [enter, tens_shape] <;> rfl
  have firstStep : recallResult memory operands board [] (unitsWrite first second) =
      (recallInterval first second, middle) := by
    simp only [recallResult, unitsWrite, finishDeposit, board, deposits_units, continuation] <;> rfl
  have lastStep : lookupResult memory table .stop units [] =
      (tensInterval first second, State.returned (writtenProduct first second) true) := by
    simp only [lookupResult, table, units, resolves_tens, finishDeposit, deposits_tens, tens_shape] <;> rfl
  refine .step (next := middle) ?_ ?_ (.step ?_ ?_ (.refl _))
  · have stepped := Step.recall board [] operands (unitsWrite first second) allowed
    rw [firstStep] at stepped
    exact stepped
  · intro _ _ other
    change Step memory ⟨board, .enter (.recall operands), []⟩ _ _ at other
    cases other with
    | «recall» _ _ _ selected available =>
      obtain rfl := (recall_unique first second selected).mp available
      rw [firstStep]
      exact ⟨rfl, rfl⟩
    | recallMiss _ _ _ missing => exact (missing _ allowed).elim
  · have stepped := Step.lookup (memory := memory) units [] table .stop
    rw [lastStep] at stepped
    exact stepped
  · intro _ _ other
    change Step memory ⟨units, .enter (.inferAt table .stop), []⟩ _ _ at other
    cases other
    rw [lastStep]
    exact ⟨rfl, rfl⟩

/-- Every execution on a fresh adjacent operand display submits the same two marks
after eight physical ticks. Both actual read profiles are retained in its trace. -/
theorem serves (first second : Digit) (prices : Weights) (law : Overlap.Law) :
    Guarantees prices law memory (displayOperands first second)
      (fun output billed => output = writtenProduct first second ∧
        billed = charge prices law (productTrace first second)) := by
  refine ⟨⟨.recall operands, by simp [memory, DAG.Organization.memory, organization], rfl, (path first second).finishes (.submit _)⟩, ?_⟩
  rintro trace output ⟨entry, _, started, ran⟩
  have same : entry = .recall operands := by simpa [memory, DAG.Organization.memory, organization] using started.symm
  subst entry
  obtain ⟨rfl, rfl⟩ := (path first second).only_return rfl ran
  exact ⟨rfl, rfl⟩

theorem productTrace_physical (first second : Digit) :
    (productTrace first second).map Interval.physicalCharges = [(4, 3, 1), (4, 3, 1)] :=
  rfl

/-- An occupied tens site still admits the 7 × 5 recall, but blocks its second write. -/
theorem occupied_tens_fails :
    let board := write (displayOperands 7 5) high.target (digitGlyph 0)
    ¬ Finishes memory (State.start (.recall operands) board) := by
  let board := write (displayOperands 7 5) high.target (digitGlyph 0)
  let withUnits := write board low.target (digitGlyph 5)
  let table := tensTable 7 5
  change ¬ Finishes memory (State.start (.recall operands) board)
  intro finishes
  have available : memory.OpenCases operands board (unitsWrite 7 5) := by
    rw [open_iff]
    change unitsWrite 7 5 ∈ matchingResponses memory operands (displayOperands 7 5)
    simp only [matching_unique, List.mem_singleton]
  have recalled := finishes.after_step (Step.recall board [] operands _ available)
  have continued : (recallResult memory operands board [] (unitsWrite 7 5)).2 =
      ⟨withUnits, .enter (.inferAt table .stop), []⟩ := rfl
  rw [continued] at recalled
  have failed := recalled.after_step (Step.lookup withUnits [] table .stop)
  have stuck : (lookupResult memory table .stop withUnits []).2 = ⟨withUnits, .stuck, []⟩ := rfl
  rw [stuck] at failed
  exact Finishes.not_stuck withUnits [] failed

-- Lookup destinations distinguish the tables. Sweep sites and body lengths
-- distinguish the four controls in this particular written program.
private def multiplicationDecisionSite : Installation.Key limits →
    Option (Sum (Offset limits) (Offset limits × Nat))
  | .lookup table => some (.inl table.target)
  | .sweep (.occupied site) body _ => some (.inr (site, (instructions body).length))
  | _ => none

/-- The written multiplication routine takes 67 outline ticks and installs 540
binding units. The standing link is charged separately. -/
theorem inline_multiplication_work :
    Preparation.physicalWork weights InkMultiply.program = 67 ∧
    Installation.weight [Term.ofCode InkMultiply.program] = 540 := by
  refine ⟨by decide +kernel, ?_⟩
  have unique : ([Term.ofCode InkMultiply.program].flatMap Installation.keys).Nodup := by
    apply List.Pairwise.of_map (S := (· ≠ ·)) multiplicationDecisionSite
      (fun _ _ different same => different (congrArg multiplicationDecisionSite same))
    decide
  rw [Installation.weight_of_nodup_keys unique]
  decide +kernel

/-- The fixed 77 × 55 worksheet exercises the inline program in 468 ticks with
96 deposits. -/
theorem inline_multiplication_trace :
    ((Procedure.evaluate 1000 InkMultiply.program (InkMultiply.display (77, 55))).map
      (fun result => (result.1.2, (result.2.2.map Moment.ticks).sum, (result.2.2.map Moment.marks).sum))) =
      some (true, 468, 96) := by
  decide +kernel

end Grade4.InkStandingProduct
