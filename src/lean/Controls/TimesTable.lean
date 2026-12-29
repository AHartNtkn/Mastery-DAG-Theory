import Filling

/-! A times table with one product missing.

`fact a b` goes by the two factors: some mark, the gap beside it, the first mark of its row and the first mark of its column. That is four
looks wherever the gap is. `place a b` goes from the corner to the gap square by square, so it takes more looks the farther away the gap is. -/

set_option autoImplicit false

namespace Ink.TimesTable

inductive Mark where | corner | factor (n : Nat) | product (n : Nat)
deriving DecidableEq
open Mark

def factors : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The factor of each row and column is written before it. -/
def table (gap : Nat × Nat) : Page Mark := ((0, 0), corner) :: (factors.flatMap fun (n : Nat) => [(((n : Int), 0), factor n), ((0, (n : Int)), factor n)]) ++
  factors.flatMap fun (a : Nat) => (factors.filter fun b => (a, b) ≠ gap).map fun (b : Nat) => (((a : Int), (b : Int)), product (a * b))

/-- The gap to the right of some mark, and from there the two factors. -/
def fact (a b : Nat) : Step Mark :=
  let gap : Goes := .beside .on .level
  { sees := [([gap], none), ([gap, .last .up], some (.mark (factor a))), ([gap, .last .left], some (.mark (factor b)))], does := .write [gap] (.mark (product (a * b))) }

/-- The gap at this place, seen from the corner. -/
def place (a b : Nat) : Step Mark := see [((0, 0), some corner), (((a : Int), (b : Int)), none)] ((a : Int), (b : Int)) (product (a * b))

def filling (a b : Nat) : List (Act Mark) := [⟨[], .written ((a : Int), (b : Int)) (product (a * b))⟩]

/-- In a table with a gap, the rule for its two factors fills it, and the rule for its place does too. This is checked for some gaps. -/
theorem fills : ∀ gap ∈ [(1, 1), (7, 8), (9, 9)], (fact gap.1 gap.2).acts ⟨table gap, []⟩ = filling gap.1 gap.2 ∧
    (place gap.1 gap.2).acts ⟨table gap, []⟩ = filling gap.1 gap.2 := by decide +kernel

/-- The rules for seven eights do nothing for a gap in the squares around it. -/
theorem only : ∀ gap ∈ [(6, 7), (6, 8), (6, 9), (7, 7), (7, 9), (8, 7), (8, 8), (8, 9)],
    (fact 7 8).acts ⟨table gap, []⟩ = [] ∧ (place 7 8).acts ⟨table gap, []⟩ = [] := by decide +kernel

theorem sizes : (fact 7 8).cue = 4 ∧ (place 7 8).cue = 9 ∧
    (factors.flatMap fun a => factors.map fun b => (fact a b).cue).sum = 324 ∧ (factors.flatMap fun a => factors.map fun b => (place a b).cue).sum = 606 := by decide +kernel

#print axioms fills
end Ink.TimesTable
