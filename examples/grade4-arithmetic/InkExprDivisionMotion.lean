import InkExprDivisionPanel

/-! Traverse the original remainder rungs without creating another worksheet guide. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand
open InkDivide (walkBy south)

theorem ascendRungs_runs (input : Board limits) (x : Int) (steps : Nat)
    (cursor : input.pos = (x,-20-7*(steps : Int)))
    (rungs : ∀ i ≤ steps, (input.ink (x,-20-7*(i : Int))).isSome)
    (before : input.ink (x,-13) = none) :
    ∃ output actions, Runs ascendRungs input (output,true) actions ∧
      output.pos = (x,0) ∧ output.ink = input.ink := by
  obtain ⟨lifted, up, climbed, liftInk, liftPos⟩ := InkDivide.walkBy_runs north 4 input
  have start : lifted.pos = (x,-16-7*(steps : Int)) := by simp [liftPos, cursor, shift] <;> omega
  have track (i : Nat) (hi : i ≤ steps) :
      (lifted.ink (x+(offset 0 3).val.1,-16-7*(steps : Int)+(7*i : Nat)+(offset 0 3).val.2)).isSome =
        decide (i < steps) := by
    rw [liftInk]
    by_cases beforeTop : i < steps
    · have address : -16-7*(steps : Int)+(7*i : Nat)+(offset 0 3).val.2 =
          -20-7*((steps-1-i : Nat) : Int) := by dsimp; push_cast; omega
      rw [address]
      simpa [beforeTop] using rungs (steps-1-i) (by omega)
    · have address : -16-7*(steps : Int)+(7*i : Nat)+(offset 0 3).val.2 = -13 := by
        dsimp
        push_cast
        omega
      rw [address]
      simpa [beforeTop] using before
  obtain ⟨top, tail, crossed, atTop, topInk⟩ :=
    strideNorth_runs lifted x (-16-7*(steps : Int)) (offset 0 3) 7 steps start track
  obtain ⟨output, last, returned, same, atEnd⟩ := InkDivide.walkBy_runs north 16 top
  obtain ⟨actions, ran⟩ := runs_then ⟨up,climbed⟩ (runs_then ⟨tail,crossed⟩ ⟨last,returned⟩)
  exact ⟨output,actions,ran,by simp [atEnd, atTop, shift] <;> omega,same.trans (topInk.trans liftInk)⟩

theorem descendRungs_runs (input : Board limits) (x : Int) (steps : Nat)
    (cursor : input.pos = (x,0))
    (rungs : ∀ i ≤ steps, (input.ink (x,-20-7*(i : Int))).isSome)
    (after : input.ink (x,-20-7*(steps : Int)-7) = none) :
    ∃ output actions, Runs descendRungs input (output,true) actions ∧
      output.pos = (x,-20-7*(steps : Int)) ∧ output.ink = input.ink := by
  obtain ⟨base, down, lowered, baseInk, basePos⟩ := InkDivide.walkBy_runs south 24 input
  have start : base.pos = (x,-24) := by simp [basePos, cursor, shift]
  have track (i : Nat) (hi : i ≤ steps) :
      (base.ink (x+(offset 0 (-3)).val.1,-24-(7*i : Nat)+(offset 0 (-3)).val.2)).isSome =
        decide (i < steps) := by
    rw [baseInk]
    by_cases beforeBottom : i < steps
    · have address : -24-(7*i : Nat)+(offset 0 (-3)).val.2 = -20-7*((i+1 : Nat) : Int) := by
        dsimp
        push_cast
        omega
      rw [address]
      simpa [beforeBottom] using rungs (i+1) (by omega)
    · have address : -24-(7*i : Nat)+(offset 0 (-3)).val.2 = -20-7*(steps : Int)-7 := by
        dsimp
        push_cast
        omega
      rw [address]
      simpa [beforeBottom] using after
  obtain ⟨bottom, tail, crossed, atBottom, bottomInk⟩ :=
    strideSouth_runs base x (-24) (offset 0 (-3)) 7 steps start track
  obtain ⟨output, last, returned, same, atEnd⟩ := InkDivide.walkBy_runs north 4 bottom
  obtain ⟨actions, ran⟩ := runs_then ⟨down,lowered⟩ (runs_then ⟨tail,crossed⟩ ⟨last,returned⟩)
  exact ⟨output,actions,ran,by simp [atEnd, atBottom, shift] <;> omega,same.trans (bottomInk.trans baseInk)⟩

end Grade4.InkExpr
