import InkFractionRouting
import InkReductionQuotient

/-! Finish fraction arithmetic by reducing the two physically prepared operand rows. -/

set_option autoImplicit false

namespace Grade4.InkFractionArithmetic
open Ink Ink.Preparation InkDecimal

def program (operation : InkFractionNumerator.Operation) : Code limits :=
  append (operandsProgram operation) InkReduction.reduce

def addProgram : Code limits := program .add
def subtractProgram : Code limits := program .subtract
def wholeProgram : Code limits := append wholeOperandsProgram InkReduction.reduce

def subtractDisplay (input : SubtractFractionInput) : Board limits := display input.val

def readout := InkReduction.readReduced

end Grade4.InkFractionArithmetic
