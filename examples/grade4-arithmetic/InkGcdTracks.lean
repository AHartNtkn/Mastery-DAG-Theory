import InkDivide

/-! Routing live decimal digits into the next Euclidean division band. -/

set_option autoImplicit false

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

def scan (port : Offset limits) (step : UnitStep) : Code limits :=
  .sweep (.occupied port) (.move step .stop) .stop

def copyRightRow (source target : Offset limits) (different : target ≠ source)
    (transform : Digit → Digit := id) : Code limits :=
  append (transferRow source target different east transform)
    (scan (offset (-1) source.val.2 (by exact ⟨by decide, source.property.2⟩)) west)

def markRail : Code limits :=
  .inferAt ⟨offset 0 (-4), [], by simp, by simp, by decide,
    [(digitGlyph 0, [])], by decide, by simp⟩ .stop

def seq (steps : List (Code limits)) : Code limits :=
  steps.foldr append .stop

/-- Shift the lower operand one column west, copy the return rail, and preserve
the upper operand's columns. Each step consumes four fresh rows. -/
def shiftDividendTail : Code limits :=
  seq [
    walkBy south 2,
    transferRow (offset 0 0) (offset (-1) (-4)) (by decide) west,
    .move south .stop,
    markRail,
    .move east .stop,
    transferRow (offset 0 0) (offset 0 (-4)) (by decide) east,
    walkBy north 3,
    copyRightRow (offset 0 0) (offset 0 (-4)) (by decide),
    walkBy south 4
  ]

def shiftDividend : Code limits :=
  append (.move west (scan (offset 1 (-2)) east)) shiftDividendTail

/-- Finish the handoff after the shifted operand ends at column -2. The old
remainder is copied into the next divisor row. The new partial remainder is zero. -/
def loadDivision : Code limits :=
  seq [
    copyRightRow (offset 0 0) (offset 0 (-4)) (by decide),
    walkBy south 8,
    copyRightRow (offset 0 4) (offset 0 (-4)) (by decide),
    copyRightRow (offset 0 4) (offset 0 (-2)) (by decide) (fun _ => 0),
    walkBy north 2,
    walkBy west 2,
    transferRow (offset 0 4) (offset 0 (-4)) (by decide) west,
    rewindLeft (offset 1 4),
    walkBy south 4
  ]

/-- Return to the band head on the next pair of operands. -/
def handoff : Code limits :=
  append (.move west shiftDividendTail)
    (.sweep (.occupied (offset (-1) (-2))) shiftDividend loadDivision)

end Grade4.InkGcd
