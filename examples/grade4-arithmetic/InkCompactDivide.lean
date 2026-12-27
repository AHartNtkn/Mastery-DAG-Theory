import InkDivide

/-! Experimental long division that leaves a band in place after a failed subtraction. -/

set_option autoImplicit false

namespace Grade4.InkCompactDivide
open Ink Ink.Preparation InkDecimal InkBand Ink.Procedure InkDivide

private def scanRight : Code limits := .sweep hasColumn (.move east .stop) .stop

private def rewind : Code limits :=
  .move west (.sweep (.occupied (offset (-1) (-2))) (.move west .stop) .stop)

private def carried : Sensor limits := .isGlyph (offset 0 2) (carryGlyph 1)

private def failed : Sensor limits := .isGlyph (offset 0 2) (carryGlyph 0)

/-- Leave the continuation mark behind when the remainder is smaller than the divisor. -/
private def park : Code limits :=
  append rewind (.move west (.move north (.move north .stop)))

private def restore : Code limits :=
  .move east (.move south (.move south .stop))

private def trial : Code limits :=
  append InkSubtract.program
    (.sweep carried (InkDivide.routeTrial true) (.sweep failed park .stop))

/-- Start with the shared subtraction. Transfer only accepted differences to a fresh band. -/
def normalize : Code limits :=
  .sweep (.occupied InkDivide.flag) trial restore

/-- Bring down one digit and normalize the current subtotal. -/
def quotientDigit : Code limits :=
  append InkDivide.bringDown normalize

/-- Process all dividend digits and finish at the right edge of the last remainder row. -/
def program : Code limits :=
  .sweep (.occupied InkDivide.unread) quotientDigit scanRight

end Grade4.InkCompactDivide
