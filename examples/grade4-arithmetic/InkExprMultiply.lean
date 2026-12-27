import InkExprAddSubtract

/-! Populate multiplication's shared worksheet from the live expression operands. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq)
open InkReduction (stampAt forDigits)

def depositMultiplicand (digit : Digit) : Code limits :=
  seq [walkBy north 16, strideScan valuePort east 2, stampAt valuePort digit,
    stampAt (offset 0 1) 0, strideScan (offset (-2) 0) west 2, walkBy south 16]

def backFromProduct : Code limits :=
  seq [walkBy south 4, strideScan (offset 0 (-3)) south 7, walkBy south 16]

def toProduct : Code limits :=
  seq [walkBy north 20, strideScan valuePort north 7]

def depositMultiplier (digit : Digit) : Code limits :=
  seq [walkBy north 20, strideScan valuePort north 7, stampAt valuePort digit,
    stampAt (offset 0 (-2)) 0, stampAt (offset 0 3) 0,
    backFromProduct]

abbrev productPort := offset 0 (-3)
abbrev beforeProduct := offset (-2) (-3)
abbrev copiedProduct := offset 0 1

def ferryProductDigit (digit : Digit) : Code limits :=
  seq [stampAt copiedProduct 1, strideScan beforeProduct west 2, backFromProduct,
    writeResult digit, toProduct, strideScan copiedProduct east 2]

def recoverProduct : Code limits :=
  seq [strideScan beforeProduct west 2, forDigits productPort ferryProductDigit,
    strideScan beforeProduct west 2, backFromProduct]

def multiply : Code limits :=
  seq [gather depositMultiplier, gather depositMultiplicand,
    walkBy north 20, InkMultiply.program, recoverProduct]

end Grade4.InkExpr
