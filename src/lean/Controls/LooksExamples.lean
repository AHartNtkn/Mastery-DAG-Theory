import Looks

/-! A times table with one product missing, in the way of `Looks.lean`.

`product a b` goes by the two factors: some mark, the gap beside it, the first mark of its row and the first mark of its column. That is four
looks wherever the gap is. `place a b` goes from the corner to the gap square by square, so it takes more looks the farther away the gap is. -/

set_option autoImplicit false

namespace Ink.Looks.Table

inductive Mark where | corner | factor (n : Nat) | product (n : Nat)
deriving DecidableEq
open Mark

def factors : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The factor of each row and column is written before it. -/
def table (gap : Nat × Nat) : Page Mark := ((0, 0), corner) :: (factors.flatMap fun (n : Nat) => [(((n : Int), 0), factor n), ((0, (n : Int)), factor n)]) ++
  factors.flatMap fun (a : Nat) => (factors.filter fun b => (a, b) ≠ gap).map fun (b : Nat) => (((a : Int), (b : Int)), product (a * b))

/-- Some mark, the gap to its right, and the two factors. -/
def fact (a b : Nat) : Rule Mark where
  looks := [⟨none, .anything⟩, ⟨some (0, .beside .on .level), .blank⟩, ⟨some (1, .last .up), .sign (.mark (factor a))⟩, ⟨some (1, .last .left), .sign (.mark (factor b))⟩]
  place := 1
  mark := .mark (product (a * b))

/-- From the corner, slanting as far as that helps and then straight. -/
def place (a b : Nat) : Rule Mark where
  looks := ⟨none, .sign (.mark corner)⟩ :: (List.range (max a b)).map fun step =>
    ⟨some (step, .beside (if step < a then .on else .level) (if step < b then .on else .level)), if step + 1 = max a b then .blank else .anything⟩
  place := max a b
  mark := .mark (product (a * b))

/-- In a table with a gap, the rule for its two factors fills it, and the rule for its place does too. This is checked for some gaps. -/
theorem fills : ∀ gap ∈ [(1, 1), (7, 8), (9, 9)], let (a, b) := gap; (fact a b).writes (table (a, b)) = [(((a : Int), (b : Int)), product (a * b))] ∧
    (place a b).writes (table (a, b)) = [(((a : Int), (b : Int)), product (a * b))] := by decide +kernel

/-- The rules for seven eights do nothing for a gap in the squares around it. -/
theorem only : ∀ gap ∈ [(6, 7), (6, 8), (6, 9), (7, 7), (7, 9), (8, 7), (8, 8), (8, 9)],
    (fact 7 8).writes (table gap) = [] ∧ (place 7 8).writes (table gap) = [] := by decide +kernel

theorem sizes : (∀ a b, (fact a b).size = 4) ∧ (place 7 8).size = 9 ∧
    (factors.flatMap fun a => factors.map fun b => (fact a b).size).sum = 324 ∧ (factors.flatMap fun a => factors.map fun b => (place a b).size).sum = 606 :=
  ⟨fun _ _ => rfl, by decide, by decide, by decide +kernel⟩

#print axioms fills
end Ink.Looks.Table
