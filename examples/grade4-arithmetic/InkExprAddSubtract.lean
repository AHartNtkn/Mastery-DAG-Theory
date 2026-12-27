import InkExprControl

/-! Addition and subtraction panels share the same operand ferries and result rows. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (stampAt forDigits)

def writeResult (digit : Digit) : Code limits :=
  seq [walkBy north 2, scan valuePort east, stampAt valuePort digit, toAnchor]

def depositAddend (left subtract : Bool) (digit : Digit) : Code limits :=
  let row := if left then offset 0 0 else if subtract then offset 0 (-2) else offset 0 1
  let before := if left then offset (-1) 0 else if subtract then offset (-1) (-2) else offset (-1) 1
  seq [walkBy north 20, scan row east, stampAt row digit, scan before west, walkBy south 20]

abbrev sumPort := offset 0 (-1)
abbrev beforeSum := offset (-1) (-1)
abbrev copiedSum := offset 0 (-3)

def ferrySumDigit (digit : Digit) : Code limits :=
  seq [stampAt copiedSum 1, scan beforeSum west, walkBy south 20,
    writeResult digit, walkBy north 20, scan copiedSum east]

def horizontalKernel (subtract : Bool) : Code limits :=
  if subtract then InkSubtract.program else append (stampAt (offset 0 2) 0) InkDecimal.program

def recoverSum : Code limits :=
  seq [scan beforeSum west, forDigits sumPort ferrySumDigit,
    scan beforeSum west, walkBy south 20]

def addSubtract (subtract : Bool) : Code limits :=
  seq [gather (depositAddend false subtract), gather (depositAddend true subtract),
    walkBy north 20, horizontalKernel subtract, recoverSum]

end Grade4.InkExpr
