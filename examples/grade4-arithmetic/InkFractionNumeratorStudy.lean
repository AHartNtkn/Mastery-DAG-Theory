import InkFractionNumerator
import InkDividePreparation

/-! Study charges for the two numerator procedures. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Grade4.InkFractionNumerator
open Ink Ink.Procedure Ink.Preparation InkDecimal
open InkDivide (derives_cold)

/-- Learn the numerator operation with its own worksheet bindings. -/
theorem combine_acquirable {mastered : Code limits → Prop} (op : Operation) :
    Achievable weights mastered (combine op) (match op with | .add => 211 | .subtract => 224) 105 := by
  cases op <;> exact ⟨_, .refl _, derives_cold _ _⟩

end Grade4.InkFractionNumerator
