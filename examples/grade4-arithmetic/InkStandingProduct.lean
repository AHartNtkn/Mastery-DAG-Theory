import InkProductReuse
import InkCodeExecution

/-! Standing recall of the adjacent worksheet's two-write elementary product. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace Grade4.InkStandingProduct

open Ink Ink.Control InkMultiply InkDecimal InkProductReuse SkillModel

private abbrev low := productLowFacts
private abbrev high := productHighFacts
private abbrev sevenFiveCue : List (Glyph limits) := [digitGlyph 7, digitGlyph 5]

/-- The operands at their ordinary adjacent-column sites. -/
def operands : Field limits :=
  ⟨low.inputs, by decide, low.order⟩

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

/-- The standing entry observes both operands once and recalls an acquired units write. -/
def memory : Memory limits :=
  ⟨[.recall operands, Term.ofCode sevenFive, Term.ofCode otherProducts], some (.recall operands)⟩

private def unitsWrite (first second : Digit) : Consequence limits :=
  .deposit low.target (digitGlyph (productLow first second))
    (if first = 7 ∧ second = 5 then
      match Term.ofCode sevenFive with
      | .inferAt _ rest => rest
      | term => term
    else .inferAt otherHigh .stop)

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

private def tensTerm (first second : Digit) : Term limits :=
  if first = 7 ∧ second = 5 then
    match Term.ofCode sevenFive with
    | .inferAt _ rest => rest
    | term => term
  else .inferAt otherHigh .stop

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

/-- The two paid reads carry the controller's rivalry profiles in the actual prepared memory. -/
noncomputable def productTrace (first second : Digit) : Ink.Control.Trace :=
  [readMoment memory (operands.observe (displayOperands first second)).facts
      (unitsWrite first second) (physical ([] : List (Frame limits)) 4 3 1),
   readMoment memory (operandFacts (tensTable first second) (afterUnits first second))
      (.deposit high.target (digitGlyph (productHigh first second)) .stop)
      (physical ([] : List (Frame limits)) 4 3 1)]

private theorem path (first second : Digit) :
    UniqueRun memory (State.start (.recall operands) (displayOperands first second))
      (productTrace first second) (State.returned (writtenProduct first second) true) := by
  let board := displayOperands first second
  let units := afterUnits first second
  let table := tensTable first second
  let middle : State limits := ⟨units, .enter (.inferAt table .stop), []⟩
  have allowed := (recall_unique first second (unitsWrite first second)).mpr rfl
  have firstStep : (recallResult memory operands board [] (unitsWrite first second)) =
      ((productTrace first second).head!, middle) := by
    change recallResult memory operands board [] (.deposit low.target
      (digitGlyph (productLow first second)) (tensTerm first second)) = _
    rw [identifies_tens]
    change recallResult memory operands board [] (.deposit low.target
      (digitGlyph (productLow first second)) (.inferAt table .stop)) = _
    simp only [recallResult, finishDeposit, deposits_units, board, middle, productTrace,
      List.head!_cons]
    rw [show unitsWrite first second = .deposit low.target (digitGlyph (productLow first second))
      (.inferAt table .stop) from congrArg (Consequence.deposit low.target
        (digitGlyph (productLow first second))) (identifies_tens first second)]
    rfl
  have lastStep : lookupResult memory table .stop units [] =
      ((productTrace first second)[1], State.returned (writtenProduct first second) true) := by
    simp only [lookupResult, table, units, resolves_tens, finishDeposit, deposits_tens, tens_shape]
    rfl
  refine .step ?_ ?_ (.step ?_ ?_ (.refl _))
  · have stepped := Step.recall board [] operands (unitsWrite first second) allowed
    rw [firstStep] at stepped
    exact stepped
  · intro _ _ other
    change Step memory ⟨board, .enter (.recall operands), []⟩ _ _ at other
    cases other with
    | recall _ _ _ selected available =>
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
  refine ⟨⟨.recall operands, by simp [memory], rfl, (path first second).finishes (.submit _)⟩, ?_⟩
  rintro trace output ⟨entry, _, started, ran⟩
  have same : entry = .recall operands := by simpa [memory] using started.symm
  subst entry
  obtain ⟨rfl, rfl⟩ := (path first second).only_return rfl ran
  exact ⟨rfl, rfl⟩

theorem productTrace_physical (first second : Digit) :
    (productTrace first second).map Interval.physicalCharges = [(4, 3, 1), (4, 3, 1)] :=
  rfl

end Grade4.InkStandingProduct
