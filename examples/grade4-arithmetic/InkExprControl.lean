import InkExprFerry

/-! The finite Ink dispatch and finish sequence for expression evaluation. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)

abbrev tokenPort := offset 0 1

def handleToken (operator : Operator → Code limits) : Token → Code limits
  | .literal _ => finish
  | .operator kind => append (operator kind) finish

def tokenCases : List Token :=
  [.literal 0, .operator .add, .operator .subtract, .operator .multiply, .operator .divide]

/-- A handler returns at its token anchor. Leaving the instruction rail makes
every later dispatch test fail before one common move returns to the rail. -/
def dispatchCases (operator : Operator → Code limits) : List Token → Code limits
  | [] => .stop
  | token :: rest =>
    .sweep (.isGlyph instruction (tokenGlyph token))
      (append (handleToken operator token) (walkBy north 1)) (dispatchCases operator rest)

def dispatchToken (operator : Operator → Code limits) : Code limits :=
  dispatchCases operator tokenCases

def stepToken (operator : Operator → Code limits) : Code limits :=
  seq [dispatchToken operator, walkBy south 1, nextToken]

def selectResult : Code limits := seq [previousToken, walkBy north 2, scan valuePort east]

def execute (operator : Operator → Code limits) : Code limits :=
  append (.sweep (.occupied tokenPort) (stepToken operator) .stop) selectResult

/-- Decode adjacent digits from right to left, stopping at the first blank. -/
def readBackward (board : Board limits) (x : Int) (acc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    match board.ink (x,2) with
    | none => some acc
    | some digit =>
      if digit.val < 10 then readBackward board (x-1) (10*acc+digit.val) fuel else none

def readout (board : Board limits) : Option Nat := do
  guard (board.pos.2 = 2)
  guard (board.ink board.pos = none)
  let x := board.pos.1
  guard (board.ink (x-1,2)).isSome
  readBackward board (x-1) 0 (x.toNat+1)

theorem readout_display (input : EvalExprInput) : readout (display input) = none := by
  simp [readout, display, displayTokens, bind, Option.bind, guard, failure]

end Grade4.InkExpr
