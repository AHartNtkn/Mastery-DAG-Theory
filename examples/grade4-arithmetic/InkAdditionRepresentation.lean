import InkDecimal
import Suite

/-! Compare two worksheet widths for the same natural-number addition task. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkAdditionRepresentation
open Ink Contracts InkDecimal SkillModel Comparison Order

/-- Natural-number addition is the same frozen task under both worksheet conventions. -/
def task (_ : Unit) : Task (Nat × Nat) Nat :=
  Suite.tasks .add

/-- The canonical worksheet uses the minimum common width of the two operand rows. -/
noncomputable def canonical (tag : Unit) : Representation (task tag) (Board limits) (Board limits) :=
  Representation.ofDisplay (task tag) display display_injective readout

/-- A padded worksheet may use any nonempty common width that fits the operands. Its initial
board contains the two rows, initial zero carry, and end marker from `displayRows`. -/
private def Padded (board : Board limits) : Prop :=
  ∃ cols : Columns, displayRows cols = board ∧ 0 < cols.length

private noncomputable def paddedColumns (board : {board // Padded board}) : Columns :=
  board.property.choose

private def operands (cols : Columns) : Nat × Nat := (inputValue Prod.fst cols, inputValue Prod.snd cols)

private theorem paddedColumns_eq (cols : Columns) (positive : 0 < cols.length) :
    paddedColumns ⟨displayRows cols, ⟨cols, rfl, positive⟩⟩ = cols :=
  displayRows_injective (Exists.choose_spec (⟨cols, rfl, positive⟩ : Padded (displayRows cols))).1

private theorem decimal_operands (input : Nat × Nat) :
    operands (decimalColumns input.1 input.2) = input := by
  have values := decimalColumns_values input.1 input.2
  exact Prod.ext values.1 values.2

/-- The padded convention decodes both aligned decimal rows at their supplied width. -/
noncomputable def padded (tag : Unit) : Representation (task tag) (Board limits) (Board limits) where
  valid := Padded
  abstractInput board := operands (paddedColumns board)
  covers input := by
    refine ⟨⟨display input, ⟨decimalColumns input.1 input.2, rfl, decimalColumns_positive input⟩⟩, ?_⟩
    exact (congrArg operands (paddedColumns_eq _ (decimalColumns_positive input))).trans (decimal_operands input)
  abstractOutput := readout

private theorem value_append_zeros (select : Digit × Digit → Digit) (zero : select (0, 0) = 0)
    (cols : Columns) (extra : Nat) :
    inputValue select (cols ++ List.replicate extra (0, 0)) = inputValue select cols := by
  induction cols with
  | nil =>
    simp only [List.nil_append, inputValue]
    induction extra with
    | zero => rfl
    | succ extra ih => simp [List.replicate_succ, inputValue, zero, ih]
  | cons head rest ih => simp [inputValue, ih]

private def widenedColumns (input : Nat × Nat) (extra : Nat) : Columns :=
  decimalColumns input.1 input.2 ++ List.replicate extra (0, 0)

private theorem widened_positive (input : Nat × Nat) (extra : Nat) :
    0 < (widenedColumns input extra).length := by
  have positive := decimalColumns_positive input
  simp [widenedColumns]
  omega

/-- Every choice of additional most-significant zero columns gives a legal worksheet. -/
def widened (input : Nat × Nat) (extra : Nat) : (padded ()).ValidDisplay :=
  ⟨displayRows (widenedColumns input extra), ⟨_, rfl, widened_positive input extra⟩⟩

/-- Zero columns at the high end leave the semantic operands unchanged. -/
theorem widened_abstractInput (input : Nat × Nat) (extra : Nat) :
    (padded ()).abstractInput (widened input extra) = input := by
  change operands (paddedColumns ⟨displayRows (widenedColumns input extra),
    ⟨_, rfl, widened_positive input extra⟩⟩) = _
  rw [paddedColumns_eq _ (widened_positive input extra)]
  unfold operands widenedColumns
  rw [value_append_zeros Prod.fst rfl, value_append_zeros Prod.snd rfl]
  exact decimal_operands input

private theorem widened_injective (extra : Nat) {a b : Nat × Nat}
    (same : displayRows (widenedColumns a extra) = displayRows (widenedColumns b extra)) : a = b :=
  (widened_abstractInput a extra).symm.trans
    ((congrArg (padded ()).abstractInput (Subtype.ext same)).trans
      (widened_abstractInput b extra))

/-- A fixed padding convention admits exactly one worksheet for each operand pair. -/
noncomputable def fixedPadding (extra : Nat) (tag : Unit) :
    Representation (task tag) (Board limits) (Board limits) :=
  Representation.ofDisplay (task tag) (fun input => displayRows (widenedColumns input extra))
    (widened_injective extra) readout

/-- Different worksheet widths remain distinct concrete inputs for the same operands. -/
theorem widened_distinct (input : Nat × Nat) {first second : Nat} (different : first ≠ second) :
    (widened input first).val ≠ (widened input second).val := by
  intro same
  have widths := congrArg List.length (displayRows_injective same)
  simp [widenedColumns] at widths
  exact different widths

private theorem sweep_fires (cols : Columns) (positive : 0 < cols.length) :
    ∃ output trace,
      fire (machine limits) program (displayRows cols) = some ((output, true), trace) ∧
      readout output = some (inputValue Prod.fst cols + inputValue Prod.snd cols) ∧
      (trace.map Moment.ticks).sum = 18 * cols.length + 2 := by
  obtain ⟨output, trace, ran, read, ticks⟩ := solves_rows cols positive
  exact ⟨output, trace, (fire_iff _ (lawful limits) _ _ _ _).mpr ⟨_, ran⟩, read, ticks⟩

private theorem worksheet_call_exact
    {worksheet : ∀ tag, Representation (task tag) (Board limits) (Board limits)}
    {board : (worksheet ()).ValidDisplay} {cols : Columns}
    (shown : displayRows cols = board.val) (positive : 0 < cols.length)
    (means : operands cols = (worksheet ()).abstractInput board)
    (reads : (worksheet ()).abstractOutput = readout) :
    ∃ charge, (direct.ops weights (fun tag => (worksheet tag).port)).call
      directMastery () [[program]] board = some charge ∧ charge.time = 18 * cols.length + 2 := by
  obtain ⟨output, trace, fired, result, ticks⟩ := sweep_fires cols positive
  have played : play (machine limits) [[program]] board.val =
      some (output, trace, [program]) := by
    rw [← shown]
    simp [play, attempt, fired]
  have correct : (worksheet ()).concreteTask.accepts board ((worksheet ()).abstractOutput output) := by
    apply ((worksheet ()).accepts_readout_iff board output).mpr
    refine ⟨(operands cols).1 + (operands cols).2, by simpa only [reads, operands] using result, ?_⟩
    change (operands cols).1 + (operands cols).2 =
      ((worksheet ()).abstractInput board).1 + ((worksheet ()).abstractInput board).2
    rw [means]
  have charged := (exact_toPortCandidate_call (machine limits) weights direct.curriculum
    (fun _ : Unit => ()) (fun tag => (worksheet tag).port) (fun _ : Unit => empty)).mpr
      ⟨InkDecimal.direct_license, output, trace, [program], played, correct, rfl⟩
  refine ⟨_, charged, ?_⟩
  have one : rivalCount direct.curriculum () directMastery = 1 := by
    simp [rivalCount, rivals, direct, Repertoire.curriculum, openCurriculum,
      Repertoire.toMasteryDAG, directMastery, gain]
  simp [assessCost, one, weights, ticks]

private theorem canonical_call (board : (canonical ()).ValidDisplay) :
    ∃ charge, (direct.ops weights (fun tag => (canonical tag).port)).call
      directMastery () [[program]] board = some charge ∧
      charge.time = 18 * (decimalColumns ((canonical ()).abstractInput board).1
        ((canonical ()).abstractInput board).2).length + 2 :=
  worksheet_call_exact board.property.choose_spec (decimalColumns_positive _)
    (decimal_operands _) rfl

/-- Invoking the same mastered sweep costs 18 more assessment ticks per extra column. -/
theorem fixed_padding_call_time (input : Nat × Nat) (extra : Nat) :
    ∃ charge, (direct.ops weights (fun tag => (fixedPadding extra tag).port)).call
      directMastery () [[program]]
        (Representation.encode (injective := widened_injective extra) input) = some charge ∧
      charge.time = 18 * (decimalColumns input.1 input.2).length + 2 + 18 * extra := by
  have decoded := Representation.abstractInput_encode
    (task := task ()) (readout := readout) (injective := widened_injective extra) input
  have means : operands (widenedColumns input extra) = input := by
    have semantic := widened_abstractInput input extra
    change operands (paddedColumns (widened input extra)) = input at semantic
    rw [show paddedColumns (widened input extra) = widenedColumns input extra from
      paddedColumns_eq _ (widened_positive input extra)] at semantic
    exact semantic
  obtain ⟨charge, called, exactTime⟩ := worksheet_call_exact
    (worksheet := fixedPadding extra)
    (board := Representation.encode (injective := widened_injective extra) input)
    rfl (widened_positive input extra) (means.trans decoded.symm) rfl
  refine ⟨charge, called, ?_⟩
  rw [exactTime]
  simp [widenedColumns, Nat.mul_add]
  omega

private theorem worksheet_call_minimum (input : Nat × Nat) (extra : Nat)
    {worksheet : ∀ tag, Representation (task tag) (Board limits) (Board limits)}
    {board : (worksheet ()).ValidDisplay}
    (shown : board.val = displayRows (widenedColumns input extra))
    {mastered : MasteryState (Code limits)} {method : Method (Code limits)} {charge : SkillCost}
    (called : (direct.ops weights (fun tag => (worksheet tag).port)).call mastered () method
      board = some charge) :
    18 * (widenedColumns input extra).length + 2 ≤ charge.time := by
  obtain ⟨licensed, output, trace, visits, played, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) weights direct.curriculum
      (fun _ : Unit => ()) (fun tag => (worksheet tag).port) (fun _ : Unit => empty)).mp called
  obtain ⟨queue, rest, rfl⟩ := List.exists_cons_of_ne_nil licensed.2.1
  obtain ⟨nonempty, retrievable⟩ := licensed.2.2 queue List.mem_cons_self
  obtain ⟨first, fallback, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have indexed := (retrievable first List.mem_cons_self).2
  have eq : first = program := by
    simpa [direct, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG] using indexed
  subst first
  obtain ⟨sweepOutput, sweepTrace, fired, _, ticks⟩ :=
    sweep_fires _ (widened_positive input extra)
  change play (machine limits) ((program :: fallback) :: rest)
    board.val = _ at played
  rw [shown] at played
  have started : attempt (machine limits) (program :: fallback)
      (displayRows (widenedColumns input extra)) = some (sweepOutput, sweepTrace, [program]) := by
    simp [attempt, fired]
  rw [play, started] at played
  dsimp only [bind, Option.bind] at played
  obtain ⟨⟨finish, later, remaining⟩, _, combined⟩ := Option.bind_eq_some_iff.mp played
  have traceEq : trace = sweepTrace ++ later := by
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj combined)).2).1.symm
  simp only [assessCost, weights, Nat.one_mul, traceEq, List.map_append, List.sum_append, ticks]
  omega

private def exam (Continuation : Type) : Demand Unit Continuation := Demand.terminal ()

private def standardWidthTime {Continuation : Type} :
    Limit SkillCost (fun _ : Unit => Nat × Nat) (exam Continuation) :=
  fun _ log charge => charge.time ≤ (log.map fun entry =>
    18 * (decimalColumns entry.2.1 entry.2.2).length + 2).sum

private theorem canonical_passes {Continuation : Type} :
    Repertoire.RepresentedPasses weights canonical direct (exam Continuation) standardWidthTime := by
  intro observation _
  refine ⟨([⟨program, 197, 105⟩], fun _ _ => [[program]],
    fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨⟨directMastery, ⟨197, 105, 0, 0, 0⟩, ?_, ?_⟩, fun _ impossible => by cases impossible⟩
  · change Study SkillCost.orderedCost (direct.ops weights (fun tag => (canonical tag).port))
      [⟨program, 197, 105⟩] empty SkillCost.zero = some (directMastery, ⟨197, 105, 0, 0, 0⟩)
    rw [study_cons]
    have learned := (Repertoire.learn_eq_some_iff weights (fun tag => (canonical tag).port)).mpr
      ⟨direct_study, rfl, rfl⟩
    rw [learned]
    rfl
  · rintro ⟨⟩ _ board
    obtain ⟨charge, called, exactTime⟩ := canonical_call board
    refine ⟨charge, called, ⟨?_, fun _ impossible => by cases impossible⟩,
      fun _ impossible => impossible.elim⟩
    simpa [pullbackLimit, abstractHistory, standardWidthTime, SkillCost.orderedCost, SkillCost.add]
      using Nat.le_of_eq exactTime

private theorem fails_on_widened_zero {Continuation : Type}
    {worksheet : ∀ tag, Representation (task tag) (Board limits) (Board limits)}
    (board : (worksheet ()).ValidDisplay)
    (shown : board.val = (widened (0, 0) 1).val)
    (decoded : (worksheet ()).abstractInput board = (0, 0)) :
    ¬ Repertoire.RepresentedPasses weights worksheet direct (exam Continuation) standardWidthTime := by
  intro passes
  obtain ⟨⟨_, _, _⟩, allEntrants⟩ := passes () ⟨(), trivial, rfl⟩
  obtain ⟨⟨_, studyCharge, _, calls⟩, _⟩ := allEntrants ⟨(), trivial⟩ rfl
  obtain ⟨charge, called, ⟨within, _⟩, _⟩ := calls () rfl board
  have lower := worksheet_call_minimum (0, 0) 1 shown called
  change studyCharge.time + charge.time ≤
    18 * (decimalColumns ((worksheet ()).abstractInput board).1
      ((worksheet ()).abstractInput board).2).length + 2 at within
  rw [decoded] at within
  have oneColumn : decimalColumns 0 0 = [(0, 0)] := by
    rw [decimalColumns]
    rfl
  simp [oneColumn] at within
  simp [widenedColumns, oneColumn] at lower
  omega

private theorem canonical_in_padded (tag : Unit) (board : Board limits) :
    (canonical tag).valid board → (padded tag).valid board := by
  rintro ⟨input, rfl⟩
  exact ⟨decimalColumns input.1 input.2, rfl, decimalColumns_positive input⟩

private theorem common_worksheet_input (tag : Unit) (board : (canonical tag).ValidDisplay) :
    (padded tag).abstractInput ⟨board.val, canonical_in_padded tag board.val board.property⟩ =
      (canonical tag).abstractInput board := by
  let input := (canonical tag).abstractInput board
  let cols := paddedColumns ⟨board.val, canonical_in_padded tag board.val board.property⟩
  have left : displayRows cols = board.val := (canonical_in_padded tag board.val board.property).choose_spec.1
  have right : displayRows (decimalColumns input.1 input.2) = board.val := board.property.choose_spec
  change operands cols = input
  rw [displayRows_injective (left.trans right.symm), decimal_operands]

/-- The time bound for the canonical width separates the two worksheet conventions. -/
theorem canonical_has_gain (Continuation : Type) :
    Repertoire.RepresentedHasGain weights canonical padded Continuation direct direct :=
  (Repertoire.representedHasGain_iff_separating_limit weights canonical padded).mpr
    ⟨exam Continuation, standardWidthTime, fun _ _ _ _ cheaper within =>
      Nat.le_trans cheaper.2.2.1 within, canonical_passes,
      fails_on_widened_zero (widened (0, 0) 1) rfl (widened_abstractInput (0, 0) 1)⟩

/-- The same repertoire strictly improves under the canonical worksheet convention
because it retains coverage of every operand pair while narrowing its legal worksheets. -/
theorem canonical_strictly_dominates (Continuation : Type) :
    Repertoire.RepresentedStrictlyDominates weights canonical padded Continuation direct direct := by
  refine ⟨(Repertoire.representedDominates_iff_downward_limits weights canonical padded).mpr ?_,
    canonical_has_gain Continuation⟩
  intro demand limit _ passes
  exact Repertoire.representedPasses_of_restriction weights canonical padded
    canonical_in_padded common_worksheet_input (fun _ _ => rfl) passes

/-- Even with one display per input on each side, the canonical-width time limit separates them. -/
theorem fixed_padding_separated (Continuation : Type) :
    Repertoire.RepresentedHasGain weights canonical (fixedPadding 1) Continuation direct direct :=
  (Repertoire.representedHasGain_iff_separating_limit weights canonical (fixedPadding 1)).mpr
    ⟨exam Continuation, standardWidthTime, fun _ _ _ _ cheaper within =>
      Nat.le_trans cheaper.2.2.1 within, canonical_passes,
      fails_on_widened_zero (Representation.encode (injective := widened_injective 1) (0, 0)) rfl
        (Representation.abstractInput_encode (injective := widened_injective 1) (0, 0))⟩

end Grade4.InkAdditionRepresentation
