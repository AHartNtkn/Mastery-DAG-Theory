import InkExprDivide

/-! The Ink procedure for the frozen expression-evaluation task. -/

set_option autoImplicit false

namespace Grade4.InkExpr

def handler : Operator → Ink.Code InkDecimal.limits
  | .add => addSubtract false
  | .subtract => addSubtract true
  | .multiply => multiply
  | .divide => divide

def program := execute handler

end Grade4.InkExpr
