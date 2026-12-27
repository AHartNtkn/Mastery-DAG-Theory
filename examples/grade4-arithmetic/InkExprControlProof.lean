import InkExprReadout

/-! Charged expression dispatch and result-row selection. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south repeat_stop repeat_step)
open InkGcd (scan)

private theorem dispatch_off (operator : Operator → Code limits)
    (candidates : List Token) (board : Board limits)
    (quiet : ∀ token ∈ candidates, sees board (.isGlyph instruction (tokenGlyph token)) = false) :
    ∃ actions, Runs (dispatchCases operator candidates) board (board,true) actions := by
  induction candidates with
  | nil => exact ⟨[], ⟨1, [], rfl⟩⟩
  | cons token tail ih =>
    obtain ⟨front, skipped⟩ := repeat_stop _ _ board (quiet token (by simp))
    obtain ⟨rest, continued⟩ := ih (fun t ht => quiet t (by simp [ht]))
    exact runs_then ⟨front, skipped⟩ ⟨rest, continued⟩

theorem dispatchCases_runs (operator : Operator → Code limits)
    (candidates : List Token) (selected : Token) (input output : Board limits)
    (selectedMem : selected ∈ candidates)
    (active : ∀ token ∈ candidates, sees input (.isGlyph instruction (tokenGlyph token)) =
      decide (token = selected))
    (quiet : ∀ token ∈ candidates, sees output (.isGlyph instruction (tokenGlyph token)) = false)
    (ran : ∃ actions, Runs (append (handleToken operator selected) (walkBy north 1))
      input (output,true) actions) :
    ∃ actions, Runs (dispatchCases operator candidates) input (output,true) actions := by
  induction candidates with
  | nil => simp at selectedMem
  | cons token tail ih =>
    by_cases atSelected : token = selected
    · subst token
      have entered : sees input (.isGlyph instruction (tokenGlyph selected)) = true := by
        simpa using active selected (by simp)
      obtain ⟨bodyActions, ranBody⟩ := ran
      obtain ⟨offActions, off⟩ := repeat_stop _ _ output (quiet selected (by simp))
      obtain ⟨combined, dispatched⟩ := repeat_step _ _ entered ⟨bodyActions,ranBody⟩ ⟨offActions,off⟩
      obtain ⟨tailActions, continued⟩ := dispatch_off operator tail output (fun t ht => quiet t (by simp [ht]))
      exact runs_then ⟨combined,dispatched⟩ ⟨tailActions,continued⟩
    · have off : sees input (.isGlyph instruction (tokenGlyph token)) = false := by
        simpa [atSelected] using active token (by simp)
      obtain ⟨front, skipped⟩ := repeat_stop _ _ input off
      have selectedTail : selected ∈ tail := by
        simpa [show selected ≠ token from fun same => atSelected same.symm] using selectedMem
      obtain ⟨rest, continued⟩ := ih selectedTail
        (fun t ht => active t (by simp [ht])) (fun t ht => quiet t (by simp [ht]))
      exact runs_then ⟨front,skipped⟩ ⟨rest,continued⟩

private theorem tokenCaseGlyph (token selected : Token)
    (ht : token ∈ tokenCases) (hs : selected ∈ tokenCases) :
    (tokenGlyph token == tokenGlyph selected) = decide (token = selected) := by
  simp only [tokenCases, List.mem_cons, List.not_mem_nil, or_false] at ht hs
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem guardOffInstruction (token : Token) (mem : token ∈ tokenCases) :
    tokenGlyph token ≠ (17 : Glyph limits) := by
  simp only [tokenCases, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide

theorem stepToken_runs (operator : Operator → Code limits) (selected : Token)
    {input finished : Board limits} {width i : Nat} {tokens : List Token}
    {actions : List (Action limits)} (selectedMem : selected ∈ tokenCases)
    (selectedRead : sample input instruction = some (tokenGlyph selected))
    (ran : Runs (handleToken operator selected) input (finished,true) actions)
    (rail : Rail finished width tokens) (within : i < tokens.length)
    (cursor : finished.pos = (anchor width i,0))
    (routing : finished.ink (anchor width i,1) = some 17) :
    ∃ output trace, Runs (stepToken operator) input (output,true) trace ∧
      output.pos = (anchor width (i+1),0) ∧ output.ink = finished.ink := by
  obtain ⟨moved, rising, rose, upInk, up⟩ := InkDivide.walkBy_runs north 1 finished
  have upPos : moved.pos = (anchor width i,1) := by simp [up, cursor, shift]
  have active (token : Token) (mem : token ∈ tokenCases) :
      sees input (.isGlyph instruction (tokenGlyph token)) = decide (token = selected) := by
    rw [sees, selectedRead]
    have same := tokenCaseGlyph selected token selectedMem mem
    simpa [eq_comm] using same
  have quiet (token : Token) (mem : token ∈ tokenCases) :
      sees moved (.isGlyph instruction (tokenGlyph token)) = false := by
    simp [sees, sample, upPos, upInk, shift, routing, Ne.symm (guardOffInstruction token mem)]
  obtain ⟨dispatched, selection⟩ := dispatchCases_runs operator tokenCases selected input moved
    selectedMem active quiet (runs_then ⟨actions,ran⟩ ⟨rising,rose⟩)
  obtain ⟨back, falling, fell, downInk, down⟩ := InkDivide.walkBy_runs south 1 moved
  have onRail : back.pos = (anchor width i,0) := by simp [down, upPos, shift]
  obtain ⟨output, final, advanced, atNext, nextInk⟩ :=
    nextToken_runs (rail.congr (fun x => congrFun (downInk.trans upInk) (x,0))) within onRail
  obtain ⟨trace, executed⟩ := runs_then ⟨dispatched,selection⟩
    (runs_then ⟨falling,fell⟩ ⟨final,advanced⟩)
  exact ⟨output,trace,executed,atNext,nextInk.trans (downInk.trans upInk)⟩

theorem selectResult_runs (board : Board limits) (width i : Nat) (tokens : List Token)
    (digits : List Digit) (nonempty : digits ≠ [])
    (rail : Rail board width tokens) (within : i < tokens.length)
    (pos : board.pos = (anchor width (i+1),0))
    (row : ∀ j ≤ digits.length,
      board.ink (anchor width i + (digits.length : Int)-1-(j : Int),2) = digits[j]?.map digitGlyph)
    (after : board.ink (anchor width i+(digits.length : Int),2) = none) :
    ∃ output actions, Runs selectResult board (output,true) actions ∧
      readout output = some (digits.foldl (fun value d => 10*value+d.val) 0) := by
  let x := anchor width i
  have xNonneg : 0 ≤ x := Int.mul_nonneg (Int.le_of_lt (pitch_pos width)) (Int.natCast_nonneg _)
  obtain ⟨prior, back, rewound, previous, backInk⟩ := previousToken_runs rail within pos
  obtain ⟨atValue, up, climbed, upInk, atRow⟩ := InkDivide.walkBy_runs north 2 prior
  have first : atValue.pos = (x,2) := by simp [atRow, previous, shift, x]
  have track (u : Int) (lo : x ≤ u) (hi : u ≤ x+(digits.length : Int)) :
      (atValue.ink (u+valuePort.val.1,2+valuePort.val.2)).isSome =
        decide (u < x+(digits.length : Int)) := by
    simp only [Int.add_zero]
    rw [upInk, backInk]
    by_cases before : u < x+(digits.length : Int)
    · let j := (x+(digits.length : Int)-1-u).toNat
      have atDigit : anchor width i + (digits.length : Int)-1-(j : Int) = u := by
        dsimp [j]
        change x+(digits.length : Int)-1-((x+(digits.length : Int)-1-u).toNat : Int) = u
        omega
      have inside : j < digits.length := by dsimp [j]; omega
      simp only [before, decide_true]
      rw [← atDigit, row j (by omega), List.getElem?_eq_getElem inside]
      rfl
    · have same : u = x+(digits.length : Int) := by omega
      simpa [before, same, x] using after
  obtain ⟨output, tail, scanned, endPos, endInk⟩ :=
    InkReduction.scanEast_runs atValue x 2 (x+(digits.length : Int)) valuePort first (by omega) track
  obtain ⟨actions, ran⟩ :=
    runs_then ⟨back,rewound⟩ (runs_then ⟨up,climbed⟩ ⟨tail,scanned⟩)
  have resultX : x + (digits.length : Int)-1+1 = x+(digits.length : Int) := by omega
  refine ⟨output,actions,ran, readout_row output (x+(digits.length : Int)-1) digits
    (by rwa [resultX]) nonempty (by rw [resultX]; omega) ?_ ?_⟩
  · rw [resultX, endInk, upInk, backInk]
    exact after
  · intro j hj
    rw [endInk, upInk, backInk]
    exact row j hj

end Grade4.InkExpr
