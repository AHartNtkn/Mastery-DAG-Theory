import InkReductionFerry

/-! Stage an exact quotient beside the earlier worksheet. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south transferRow)
open InkGcd (seq scan copyRightRow)

def rightEnd : Code limits := scan (offset 1 0) east
def leftEnd : Code limits := scan (offset (-1) 0) west

def extendRuler : Code limits :=
  seq [
    stampAt (offset 0 1) 1, rightEnd, walkBy east 3,
    scan (offset 0 3) east, stampAt (offset 0 3) 1,
    scan (offset (-1) 3) west, walkBy west 3, scan (offset 0 1) west
  ]

/-- Mark a width of clear staging space beside the old worksheet, counting one
place per written gcd digit. -/
def measureStage : Code limits :=
  seq [
    walkBy west 2,
    .sweep (.occupied (offset 0 0)) extendRuler .stop,
    scan (offset 1 1) east, walkBy east 2
  ]

def toStage : Code limits :=
  seq [.move east .stop, scan (offset 0 3) east, walkBy east 4]

def fromStage : Code limits :=
  seq [walkBy west 5, scan (offset (-1) 3) west, .move west .stop]

def divisorDigit (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 2) 1, rightEnd, walkBy east 2, toStage,
    scan (offset 0 (-2)) east, stampAt (offset 0 (-2)) digit,
    scan (offset (-1) (-2)) west, fromStage,
    walkBy west 2, leftEnd, scan (offset 0 2) east
  ]

def dividendDigit (sourceHeight : Nat) (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 1) 1, rightEnd, walkBy east 4, scan (offset 0 0) north,
    toStage, walkBy west 2, scan (offset 0 0) west, stampAt (offset 0 0) digit,
    rightEnd, walkBy east 2, fromStage,
    walkBy south sourceHeight, walkBy west 4, scan (offset 0 1) west
  ]

/-- Use the saved numerator and written gcd in a fresh division band to the right.
The new head is found from the measured width, and every operand digit is copied. -/
def stageDivisor : Code limits := seq [
    walkBy west 2, leftEnd, forDigits (offset 0 0) divisorDigit,
    scan (offset (-1) 2) west, rightEnd, walkBy east 2]
def stageDividend : Code limits := seq [
    walkBy south 7, walkBy west 4,
    forDigits (offset 0 0) (dividendDigit 7),
    scan (offset 1 1) east, walkBy east 4, scan (offset 0 0) north]
def stageFinal : Code limits := seq [
    toStage, copyRightRow (offset 0 (-2)) (offset 0 0) (by decide) (fun _ => 0)]
def divideNumerator : Code limits :=
  seq [measureStage, stageDivisor, stageDividend, stageFinal, InkDivide.program]

def toQuotient : Code limits :=
  seq [walkBy west 4, leftEnd, .move north .stop, walkBy west 2,
    scan (offset 0 1) west]

def ferryNumerator (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 1) 1, rightEnd, walkBy east 2, .move south .stop,
    scan (offset 0 0) east, walkBy east 3, scan (offset 0 0) north,
    walkBy east 2, scan (offset 0 0) east, stampAt (offset 0 0) digit,
    leftEnd, walkBy west 2, descendGuide, toQuotient
  ]

def recoverQuotient : Code limits :=
  seq [
    walkBy east 3, traceNorth, descendGuide, toQuotient,
    forDigits (offset 0 0) ferryNumerator,
    scan (offset 1 1) east, walkBy east 2, .move south .stop,
    scan (offset 0 0) east, walkBy east 3, scan (offset 0 0) north
  ]

/-- Move the first exact quotient to a clean result row above the worksheet. -/
def saveNumerator : Code limits := append recoverQuotient (walkBy south 5)

def crossFirstStage : Code limits :=
  seq [toStage, scan (offset 0 0) east, walkBy east 3]

def returnAcrossFirstStage : Code limits :=
  seq [walkBy west 4, leftEnd, fromStage]

def extendSecondRuler : Code limits :=
  seq [
    stampAt (offset 0 2) 1, rightEnd, walkBy east 5,
    scan (offset 0 3) east, stampAt (offset 0 3) 1,
    scan (offset (-1) 3) west, walkBy west 5, scan (offset 0 2) west
  ]

def measureSecondStage : Code limits :=
  seq [
    walkBy west 4, .sweep (.occupied (offset 0 0)) extendSecondRuler .stop,
    scan (offset 1 2) east, walkBy east 4
  ]

-- The second ruler abuts the filled first-quotient guide at this height.
def fromSecondStage : Code limits :=
  seq [walkBy west 5, scan (offset (-1) 3) west]

def secondDivisorDigit (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 (-1)) 1, rightEnd, walkBy east 2, crossFirstStage, toStage,
    scan (offset 0 (-2)) east, stampAt (offset 0 (-2)) digit,
    scan (offset (-1) (-2)) west, fromSecondStage, returnAcrossFirstStage,
    walkBy west 2, leftEnd, scan (offset 0 (-1)) east
  ]

def denominatorDigit (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 1) 1, rightEnd, walkBy east 4, scan (offset 0 0) north,
    crossFirstStage, toStage, walkBy west 2,
    scan (offset 0 0) west, stampAt (offset 0 0) digit,
    rightEnd, walkBy east 2, fromSecondStage, returnAcrossFirstStage,
    walkBy south 5, walkBy west 4, scan (offset 0 1) west
  ]

def moveNumeratorDigit (digit : Digit) : Code limits :=
  seq [
    stampAt (offset 0 1) 1, leftEnd, walkBy west 2, walkBy south 5,
    toStage, scan (offset 0 0) east, walkBy east 3, walkBy north 5,
    walkBy east 2, scan (offset 0 1) east, stampAt (offset 0 1) digit,
    scan (offset (-1) 1) west, walkBy west 2, walkBy south 5,
    walkBy west 4, leftEnd, fromSecondStage, walkBy north 5,
    walkBy east 2, scan (offset 0 1) east
  ]

/-- Place the first quotient above the row where the second quotient will be read. -/
def alignNumerator : Code limits :=
  seq [
    fromSecondStage, walkBy north 5, walkBy east 2,
    forDigits (offset 0 0) moveNumeratorDigit,
    scan (offset (-1) 1) west, walkBy west 2, walkBy south 5, toStage
  ]

/-- Divide the saved denominator by the same physically recovered gcd, on a
second disjoint band. -/
def stageDenominator : Code limits :=
  seq [
    measureSecondStage, returnAcrossFirstStage,
    walkBy west 2, leftEnd, forDigits (offset 0 0) secondDivisorDigit,
    scan (offset (-1) (-1)) west, rightEnd, walkBy east 2,
    walkBy south 5, walkBy west 4,
    forDigits (offset 0 0) denominatorDigit,
    scan (offset 1 1) east, walkBy east 4, scan (offset 0 0) north,
    crossFirstStage, stageFinal, alignNumerator
  ]

def divideDenominator : Code limits := append stageDenominator InkDivide.program

/-- Put the denominator directly below the numerator and stop at the right edge. -/
def saveDenominator : Code limits :=
  seq [recoverQuotient, walkBy east 2, scan (offset 0 0) east]

/-- Reduce an unreduced fraction by finding the gcd and dividing both displayed
operands by that written gcd. -/
def reduce : Code limits :=
  seq [findDivisor, recoverDivisor, divideNumerator, saveNumerator, divideDenominator, saveDenominator]

/-- Parse two aligned rows from the most significant place. -/
def parseRows (board : Board limits) (x y : Int) (upper lower : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 =>
    match InkDecimal.read board x (y+1), InkDecimal.read board x y with
    | none, none => some (upper,lower)
    | some a, some b =>
      if a.val < 10 ∧ b.val < 10 then
        parseRows board (x-1) y (10*upper+a.val) (10*lower+b.val) fuel
      else none
    | _, _ => none

/-- A fraction answer is two aligned little-endian rows ending at the cursor,
with numerator above denominator. -/
def readReduced (board : Board limits) : Option FractionForm := do
  let (x,y) := board.pos
  guard (0 < x ∧ (InkDecimal.read board x y).isNone ∧ (InkDecimal.read board x (y+1)).isNone)
  let (upper,lower) ← parseRows board (x-1) y 0 0 (x.toNat+1)
  if h : 0 < lower then pure ⟨upper,lower,h⟩ else none

/-- Supply decimal places to the same fraction reduction procedure. -/
def decimalToFraction : Code limits := append denominatorSweep reduce

end Grade4.InkReduction
