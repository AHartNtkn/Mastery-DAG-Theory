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
  /-- Which number is larger, going by the digits from the left up to here. -/
  | noted (which : Ordering)
  /-- How often the divisor was taken away in this place. -/
  | count (value : Nat)
  /-- The place in front of the divisor. -/
  | front
  /-- The place after the dividend. -/
  | rest
  /-- Notes for writing numbers down square by square: for the first number of a division, for its last place, for the next number, and for what is left in the end. -/
  | starting
  | closing
  | going
  | finishing
  /-- For calculations one below the other: what to do next, written over every column. -/
  | phase (name : Nat)
  /-- Both numbers of a calculation are written down up to here, from the left. -/
  | ready
  /-- The line over the whole page ends here, on the left and on the right. -/
  | corner
  | edge
  /-- An answer that is not a number, such as yes or no, or a sign in a line of text. A plus sign there is not the one of a column addition. -/
  | verdict (value : Nat)
  /-- Under the line of text, where the learner reads or writes next. -/
  | head
deriving DecidableEq

end Ink.Columns
