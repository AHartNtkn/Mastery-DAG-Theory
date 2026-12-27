import InkDecimal
import Suite

/-! Compare two worksheet widths for the same natural-number addition task. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkAdditionRepresentation
open Ink Contracts InkDecimal SkillModel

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

/-- Each extra leading zero column adds eighteen physical ticks to the addition sweep. -/
theorem fixed_padding_sweep_ticks (input : Nat × Nat) (extra : Nat) :
    ∃ output trace,
      fire (machine limits) program (widened input extra).val = some ((output, true), trace) ∧
      readout output = some (input.1 + input.2) ∧
      (trace.map Moment.ticks).sum = 18 * (decimalColumns input.1 input.2).length + 2 + 18 * extra := by
  obtain ⟨output, trace, ran, read, ticks⟩ :=
    sweep_fires (widenedColumns input extra) (widened_positive input extra)
  have means := widened_abstractInput input extra
  change operands (paddedColumns (widened input extra)) = input at means
  rw [show paddedColumns (widened input extra) = widenedColumns input extra from
    paddedColumns_eq _ (widened_positive input extra)] at means
  refine ⟨output, trace, ran, ?_, ?_⟩
  · rw [← means]
    exact read
  · rw [ticks]
    simp [widenedColumns, Nat.mul_add]
    omega

end Grade4.InkAdditionRepresentation
