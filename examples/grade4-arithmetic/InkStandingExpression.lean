import InkStandingJoint
import InkExprCorrect

/-! The operation sign lies outside the expression worksheet invariant and its readout. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink

private theorem printed_expression_initial (input : Suite.Input .evalExpr) :
    InkExpr.Worksheet (InkExpr.worksheetWidth input.val) (InkExpr.postorder input.val) 0 []
      (InkExpr.postorder input.val) (printedBody .evalExpr (Joint.display .evalExpr input)) := by
  let old := Joint.display .evalExpr input
  let printed := printedBody .evalExpr old
  have same (x y : Int) (outside : y ≠ 5) : printed.ink (x,y) = old.ink (x,y) := by
    change (printedBody .evalExpr old).ink (x,y) = _
    have position : old.pos = (0,0) := display_cursor .evalExpr input
    simp [printedBody, position, firstSite, secondSite, shift, outside]
  exact InkExpr.initialWorksheet_of_offRowFive _ _ printed rfl same

private theorem erase_expression_readout (board : Board InkDecimal.limits) :
    InkExpr.readout (eraseHeader (worksheetCursor .evalExpr) board) = InkExpr.readout board := by
  apply InkExpr.readout_eq_of_row (eraseHeader (worksheetCursor .evalExpr) board) board rfl
  intro x
  simp [eraseHeader, worksheetCells, worksheetCursor, firstSite, secondSite, shift]

/-- The printed header preserves the expression program and its decoded result. -/
theorem expression_printed (input : Suite.Input .evalExpr) :
    ∃ output actions,
      Procedure.Runs (Joint.program .evalExpr) (printedBody .evalExpr (Joint.display .evalExpr input))
        (output, true) actions ∧
      (Suite.tasks .evalExpr).decoded.accepts input
        (Joint.readout .evalExpr (eraseHeader (worksheetCursor .evalExpr) output)) := by
  obtain ⟨output, actions, answer, ran, read, correct⟩ :=
    InkExpr.solves_evalExpr_from input _ (printed_expression_initial input)
  refine ⟨output, actions, ran, ?_⟩
  change (Suite.tasks .evalExpr).decoded.accepts input
    (InkExpr.readout (eraseHeader (worksheetCursor .evalExpr) output))
  rw [erase_expression_readout]
  exact ⟨answer, read, correct⟩

end Grade4.Standing
