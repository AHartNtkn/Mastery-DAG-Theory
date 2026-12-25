import Std

/-! I9 exercise evidence shared by transfer and teaching-order evaluation. -/
namespace I9

abbrev NameId := Nat

/-- One cold-work charge in eighths. Any one prepared supplier suffices. -/
structure Charge where
  weight : Nat
  suppliers : List NameId
  deriving Repr, DecidableEq, Inhabited

/-- A single demonstrated exercise. Charges are additive within this exercise. -/
abbrev Row := List Charge

structure Lesson where
  breadth : Nat
  rows : List Row
  deriving Repr, DecidableEq, Inhabited

end I9
