import Std

/-! What a task asks for. -/

namespace Contracts

/-- A task has inhabited inputs and accepts at least one output for each input. -/
structure Task (Input Output : Type) where
  inhabited : Nonempty Input
  accepts : Input → Output → Prop
  total : ∀ input, ∃ output, accepts input output

end Contracts
