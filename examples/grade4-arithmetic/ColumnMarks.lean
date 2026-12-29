/-! The marks for working in columns, for the skills of `DAG.md` that add, subtract and multiply. -/

set_option autoImplicit false

namespace Ink.Columns

inductive Mark where
  | digit (value : Nat)
  | plus
  | minus
  | cross
  | line
  /-- How many tens go to the next column, in an addition or a multiplication. It can be 0. -/
  | carry (value : Nat)
  /-- A note over a column that its digits are to be added. It stands for remembering that this is an addition. -/
  | adding
  /-- The sum of the two digits of a column. -/
  | both (value : Nat)
  /-- What each digit is multiplied by. -/
  | times (multiplier : Nat)
  | product (value : Nat)
  /-- A product with the carry added. -/
  | sum (value : Nat)
  /-- How many tens were borrowed from this column. -/
  | lent (value : Nat)
  /-- What is left of the top digit after that. -/
  | left (value : Nat)
  /-- The 9 that a 0 becomes. A ten still has to be borrowed for it from the next column. -/
  | nine
  /-- What the bottom digit is taken from. -/
  | now (value : Nat)
  /-- Which place is asked for. The units are place 0. -/
  | asked (place : Nat)
deriving DecidableEq

end Ink.Columns
