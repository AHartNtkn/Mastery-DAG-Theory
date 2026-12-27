import InkFractionArithmetic
import InkFractionWorksheetProof

/-! The three arithmetic worksheets use the same reducer. -/

set_option autoImplicit false

namespace Grade4.InkFractionArithmetic
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

/-- The reduction strip contract required by all three arithmetic tasks. -/
def ReductionSolves : Prop :=
  ∀ (input : Board limits) (num den : Nat), UnreducedHandoff input num den →
    (∀ x y : Int, 0 ≤ x → 0 < y → y ≤ 19 → read input x y = none) →
    ∃ out actions result, Runs InkReduction.reduce input (out,true) actions ∧
      readout out = some result ∧ result.ReducedValue num den

theorem solves_add (reducer : ReductionSolves) (input : FractionForm × FractionForm) :
    ∃ out actions result, Runs addProgram (display input) (out,true) actions ∧
      readout out = some result ∧ addFractionCorrect input result := by
  obtain ⟨loaded,pre,ranPre,rows,clear⟩ := fraction_operands_runs input .add (by intro h; contradiction)
  obtain ⟨out,post,result,ranPost,decoded,value⟩ := reducer loaded _ _ rows clear
  obtain ⟨actions,ran⟩ := runs_then ⟨pre,ranPre⟩ ⟨post,ranPost⟩
  exact ⟨out,actions,result,ran,decoded,value⟩

theorem solves_subtraction (reducer : ReductionSolves) (input : SubtractFractionInput) :
    ∃ out actions result, Runs subtractProgram (subtractDisplay input) (out,true) actions ∧
      readout out = some result ∧ subtractFractionCorrect input result := by
  obtain ⟨loaded,pre,ranPre,rows,clear⟩ := fraction_operands_runs input.val .subtract (fun _ => input.property)
  obtain ⟨out,post,result,ranPost,decoded,value⟩ := reducer loaded _ _ rows clear
  obtain ⟨actions,ran⟩ := runs_then ⟨pre,ranPre⟩ ⟨post,ranPost⟩
  exact ⟨out,actions,result,ran,decoded,value⟩

theorem solves_times_whole (reducer : ReductionSolves) (input : FractionForm × Nat) :
    ∃ out actions result, Runs wholeProgram (wholeDisplay input) (out,true) actions ∧
      readout out = some result ∧ multiplyFractionWholeCorrect input result := by
  obtain ⟨loaded,pre,ranPre,rows,clear⟩ := whole_operands_runs input
  obtain ⟨out,post,result,ranPost,decoded,value⟩ := reducer loaded _ _ rows clear
  obtain ⟨actions,ran⟩ := runs_then ⟨pre,ranPre⟩ ⟨post,ranPost⟩
  exact ⟨out,actions,result,ran,decoded,value⟩

end Grade4.InkFractionArithmetic
