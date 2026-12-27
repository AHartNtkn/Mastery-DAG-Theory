import InkExprRail

/-! Framed charged motion and fresh marks for the expression worksheets. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy along)
open InkReduction (stampAt stampAt_runs)

theorem strideScan_runs (port : Offset limits) (step : UnitStep) (stride count : Nat)
    (input : Board limits)
    (track : ∀ i ≤ count,
      (input.ink (shift (along input.pos step (stride*i)) port.val)).isSome = decide (i < count)) :
    ∃ output actions, Runs (strideScan port step stride) input (output,true) actions ∧
      output.pos = along input.pos step (stride*count) ∧ output.ink = input.ink := by
  let state (i : Nat) (board : Board limits) :=
    board.pos = along input.pos step (stride*i) ∧ board.ink = input.ink
  have more (i : Nat) (hi : i < count) (board : Board limits) (ready : state i board) :
      sees board (.occupied port) = true ∧
      ∃ after actions, Runs (walkBy step stride) board (after,true) actions ∧ state (i+1) after := by
    have occupied : sees board (.occupied port) = true := by
      simpa [sees, sample, ready.1, ready.2, hi] using track i (by omega)
    obtain ⟨after, actions, walked, same, atNext⟩ := InkDivide.walkBy_runs step stride board
    refine ⟨occupied,after,actions,walked,?_,same.trans ready.2⟩
    rw [atNext, ready.1]
    simp [along, shift, Nat.mul_add, Int.add_mul, Int.add_assoc]
  have halt (board : Board limits) (ready : state count board) :
      sees board (.occupied port) = false := by
    simpa [sees, sample, ready.1, ready.2] using track count (by omega)
  have start : state 0 input := by simp [state, along, shift]
  exact sweep_runs (.occupied port) (walkBy step stride) state count more halt input start

theorem strideEast_runs (input : Board limits) (x y : Int) (port : Offset limits)
    (stride count : Nat) (pos : input.pos = (x,y))
    (track : ∀ i ≤ count, (input.ink (x+(stride*i : Nat)+port.val.1,y+port.val.2)).isSome =
      decide (i < count)) :
    ∃ output actions, Runs (strideScan port east stride) input (output,true) actions ∧
      output.pos = (x+(stride*count : Nat),y) ∧ output.ink = input.ink := by
  obtain ⟨out, actions, ran, atEnd, same⟩ := strideScan_runs port east stride count input
    (fun i hi => by simpa [pos, along, shift] using track i hi)
  exact ⟨out,actions,ran,by simp [atEnd, pos, along, shift],same⟩

theorem strideWest_runs (input : Board limits) (x y : Int) (port : Offset limits)
    (stride count : Nat) (pos : input.pos = (x,y))
    (track : ∀ i ≤ count, (input.ink (x-(stride*i : Nat)+port.val.1,y+port.val.2)).isSome =
      decide (i < count)) :
    ∃ output actions, Runs (strideScan port west stride) input (output,true) actions ∧
      output.pos = (x-(stride*count : Nat),y) ∧ output.ink = input.ink := by
  obtain ⟨out, actions, ran, atEnd, same⟩ := strideScan_runs port west stride count input
    (fun i hi => by simpa [pos, along, shift, Int.sub_eq_add_neg] using track i hi)
  exact ⟨out,actions,ran,by simp [atEnd, pos, along, shift, Int.sub_eq_add_neg],same⟩

theorem strideNorth_runs (input : Board limits) (x y : Int) (port : Offset limits)
    (stride count : Nat) (pos : input.pos = (x,y))
    (track : ∀ i ≤ count, (input.ink (x+port.val.1,y+(stride*i : Nat)+port.val.2)).isSome =
      decide (i < count)) :
    ∃ output actions, Runs (strideScan port north stride) input (output,true) actions ∧
      output.pos = (x,y+(stride*count : Nat)) ∧ output.ink = input.ink := by
  obtain ⟨out, actions, ran, atEnd, same⟩ := strideScan_runs port north stride count input
    (fun i hi => by simpa [pos, along, shift] using track i hi)
  exact ⟨out,actions,ran,by simp [atEnd, pos, along, shift],same⟩

theorem strideSouth_runs (input : Board limits) (x y : Int) (port : Offset limits)
    (stride count : Nat) (pos : input.pos = (x,y))
    (track : ∀ i ≤ count, (input.ink (x+port.val.1,y-(stride*i : Nat)+port.val.2)).isSome =
      decide (i < count)) :
    ∃ output actions, Runs (strideScan port InkDivide.south stride) input (output,true) actions ∧
      output.pos = (x,y-(stride*count : Nat)) ∧ output.ink = input.ink := by
  obtain ⟨out, actions, ran, atEnd, same⟩ := strideScan_runs port InkDivide.south stride count input
    (fun i hi => by simpa [pos, along, shift, Int.sub_eq_add_neg] using track i hi)
  exact ⟨out,actions,ran,by simp [atEnd, pos, along, shift, Int.sub_eq_add_neg],same⟩

theorem writeLocal_runs (input : Board limits) (port : Offset limits) (digit : Digit)
    (site : Site) (address : shift input.pos port.val = site) (blank : input.ink site = none) :
    ∃ output actions, Runs (stampAt port digit) input (output,true) actions ∧ output.pos = input.pos ∧
      ∀ p, output.ink p = if p = site then some (digitGlyph digit) else input.ink p := by
  obtain ⟨actions, ran⟩ := stampAt_runs input port digit (by simpa [sample, address] using blank)
  exact ⟨write input port (digitGlyph digit),actions,ran,rfl,fun p => by simp [write, address]⟩

end Grade4.InkExpr
