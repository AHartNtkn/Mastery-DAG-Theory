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
  have initial := InkExpr.initialWorksheet (InkExpr.worksheetWidth input.val) (InkExpr.postorder input.val)
  have same (x y : Int) (outside : y ≠ 5) : printed.ink (x,y) = old.ink (x,y) := by
    change (printedBody .evalExpr old).ink (x,y) = _
    have position : old.pos = (0,0) := display_cursor .evalExpr input
    simp [printedBody, position, firstSite, secondSite, shift, outside]
  change InkExpr.Worksheet _ _ _ _ _ printed
  refine ⟨initial.bound, initial.suffix, initial.cursor, ?_, ?_, ?_, ?_,
    initial.ordered, initial.earlier, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i within
      rw [same _ _ (by decide)]
      exact initial.rail.token i within
    · intro i within dx positive small
      rw [same _ _ (by decide)]
      exact initial.rail.gapCell i within dx positive small
  · intro j
    rw [same _ _ (by decide)]
    exact initial.routing j
  · intro j
    rw [same _ _ (by decide)]
    exact initial.completed j
  · intro j
    rw [same _ _ (by decide)]
    exact initial.popped j
  · intro entry present i within
    rw [same _ _ (by decide)]
    exact initial.values entry present i within
  · intro j i within available
    rw [same _ _ (by decide)]
    exact initial.uncopied j i within available
  · intro j i future within
    rw [same _ _ (by decide)]
    exact initial.future j i future within
  · intro j
    rw [same _ _ (by decide)]
    exact initial.before j
  · intro u v lower high
    rw [same _ _ (by omega)]
    exact initial.freshPanel u v lower high

private theorem erase_expression_readout (board : Board InkDecimal.limits) :
    InkExpr.readout (eraseHeader (worksheetCursor .evalExpr) board) = InkExpr.readout board := by
  let erased := eraseHeader (worksheetCursor .evalExpr) board
  have row (x : Int) : erased.ink (x,2) = board.ink (x,2) := by
    simp [erased, eraseHeader, worksheetCells, worksheetCursor, firstSite, secondSite, shift]
  have backward (fuel : Nat) : ∀ (x : Int) (acc : Nat),
      InkExpr.readBackward erased x acc fuel = InkExpr.readBackward board x acc fuel := by
    induction fuel with
    | zero => intro x acc; rfl
    | succ fuel ih => intro x acc; simp only [InkExpr.readBackward, row, ih]
  change InkExpr.readout erased = InkExpr.readout board
  by_cases atRow : board.pos.2 = 2
  · have cursor : erased.ink board.pos = board.ink board.pos := by
      have pair : board.pos = (board.pos.1, 2) := Prod.ext rfl atRow
      exact pair.symm ▸ row board.pos.1
    simp only [InkExpr.readout, show erased.pos = board.pos from rfl, cursor, row, backward]
  · simp [InkExpr.readout, show erased.pos = board.pos from rfl, atRow, guard, bind, Option.bind, failure]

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
