import InkReduction

/-! Transport the written gcd up its worksheet's side guide. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)

def stampAt (port : Offset limits) (digit : Digit) : Code limits :=
  .inferAt ⟨port, [], by simp, by simp, by decide, [(digitGlyph digit,[])],
    by decide +revert, by simp⟩ .stop

def descendGuide : Code limits :=
  .move south (scan (offset 0 (-1)) south)

def toDividend : Code limits :=
  seq [walkBy west 4, scan (offset (-1) 0) west, walkBy west 2,
    scan (offset 0 (-1)) west]

/-- Carry the selected glyph through the local movement branch, write it on the
top row, and locate the next uncopied digit on the old gcd track. -/
def ferryDigit (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 (-1)) 1,
    scan (offset 1 0) east,
    walkBy east 2,
    scan (offset 0 0) east,
    walkBy east 3,
    scan (offset 0 0) north,
    walkBy west 2,
    scan (offset 0 0) west,
    stampAt (offset 0 0) digit,
    scan (offset 1 0) east,
    walkBy east 2,
    descendGuide,
    toDividend
  ]

/-- Repeatedly select the current digit and run its local transport branch. -/
def forDigits (source : Offset limits) (transport : Digit → Code limits) : Code limits :=
  .sweep (.occupied source)
    (((List.finRange 10).reverse).foldr
      (fun digit next => .sweep (.isGlyph source (digitGlyph digit)) (transport digit) next)
      .stop)
    .stop

/-- From a completed GCD, copy the answer to the top row at columns 2 through
width+1, least significant digit first. -/
def recoverDivisor : Code limits :=
  seq [
    walkBy east 3,
    traceNorth,
    descendGuide,
    toDividend,
    forDigits (offset 0 0) ferryDigit,
    scan (offset 1 (-1)) east,
    walkBy east 2,
    scan (offset 0 0) east,
    walkBy east 3,
    scan (offset 0 0) north
  ]

end Grade4.InkReduction
