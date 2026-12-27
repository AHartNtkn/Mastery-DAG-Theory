import InkExprMultiply

/-! Populate long division's shared worksheet and recover its written quotient. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (stampAt forDigits)

abbrev divisorDigitPort := offset 0 (-2)

def extendDividendRuler : Code limits :=
  seq [walkBy south 10, walkBy west 2, scan valuePort west, stampAt valuePort 1,
    scan (offset 1 0) east, walkBy east 2, walkBy north 10]

def depositDivisor (digit : Digit) : Code limits :=
  seq [append extendDividendRuler (walkBy south 20), scan divisorDigitPort east,
    stampAt divisorDigitPort digit, stampAt valuePort 0,
    scan (offset (-1) (-2)) west, walkBy north 20]

def depositDividend (digit : Digit) : Code limits :=
  seq [walkBy south 10, walkBy west 2, scan valuePort west, walkBy east 1,
    walkBy south 10, scan valuePort east, stampAt valuePort digit,
    walkBy north 10, scan (offset 1 0) east, walkBy east 2, walkBy north 10]

def ascendRungs : Code limits :=
  seq [walkBy north 4, .sweep (.occupied (offset 0 3)) (walkBy north 7) .stop,
    walkBy north 16]

def descendRungs : Code limits :=
  seq [walkBy south 24, .sweep (.occupied (offset 0 (-3))) (walkBy south 7) .stop,
    walkBy north 4]

abbrev quotientPort := offset 0 1
abbrev copiedQuotient := offset 0 (-1)
abbrev nextCopiedQuotient := offset 1 (-1)

def quotientToAnchor : Code limits :=
  seq [scan nextCopiedQuotient east, walkBy east 2, ascendRungs]

def ferryQuotientDigit (digit : Digit) : Code limits :=
  seq [stampAt copiedQuotient 1, quotientToAnchor, writeResult digit, descendRungs,
    walkBy west 2, scan copiedQuotient west]

def divideSetup : Code limits :=
  seq [gather depositDivisor, gather depositDividend, walkBy south 20]

def divideFinish : Code limits :=
  seq [scan (offset (-1) 0) west, walkBy west 2, forDigits quotientPort ferryQuotientDigit,
    quotientToAnchor]

def divide : Code limits := append divideSetup (append InkDivide.program divideFinish)

end Grade4.InkExpr
