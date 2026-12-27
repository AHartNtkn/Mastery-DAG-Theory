import InkStandingJoint

/-! Multiplication with a printed operation sign west of the working columns. -/

set_option autoImplicit false

namespace Grade4.Standing

open Ink Ink.Control SkillModel Contracts

private theorem west_of_multiplication (x y : Int) (east : -2 ≤ x) :
    worksheetCells (0,0) (x,y) := by
  constructor <;> intro equal <;> have column := congrArg Prod.fst equal
  · change x = -6 at column
    omega
  · change x = -5 at column
    omega

private theorem read_erased (board : Board limits) (x y : Int) (east : -2 ≤ x) :
    InkDecimal.read (eraseHeader (0,0) board) x y = InkDecimal.read board x y := by
  simp [InkDecimal.read, eraseHeader, west_of_multiplication x y east]

private theorem digits_erased (board : Board limits) (y x : Int) (w : Nat) (east : -2 ≤ x) :
    InkMultiply.readDigits (eraseHeader (0,0) board) y x w =
      InkMultiply.readDigits board y x w := by
  induction w generalizing x with
  | zero => simp [InkMultiply.readDigits, read_erased board x y east]
  | succ w ih => simp [InkMultiply.readDigits, read_erased board x y east, ih (x+2) (by omega)]

private theorem readout_erased (board : Board limits) :
    InkMultiply.readout (eraseHeader (0,0) board) = InkMultiply.readout board := by
  simp only [InkMultiply.readout, show (eraseHeader (0,0) board).pos = board.pos from rfl,
    read_erased board 0 _ (by decide), read_erased board (-2) _ (by decide),
    digits_erased board _ 0 _ (by decide)]

private theorem printed_on_worksheet (tag : Tag) (original : Board limits) (width : Nat)
    (cursor : original.pos = (0,0)) :
    InkMultiply.OnWorksheet (printedBody tag original) original width := by
  intro x y east _ _
  obtain ⟨first, second⟩ := west_of_multiplication x y east
  change InkDecimal.read (printedBody tag original) x y = InkDecimal.read original x y
  simp [InkDecimal.read, printedBody, cursor,
    first, second]

theorem serves_multiply (prices : Weights) (law : Overlap.Law)
    (board : (representations .multiply).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .multiply).concreteTask.accepts board
        ((representations .multiply).abstractOutput output)) := by
  apply serves_printed .multiply prices law _ board
  intro input
  let width := InkMultiply.width input.1 + InkMultiply.width input.2
  let original := printedBody .multiply (InkMultiply.display input)
  have widthPositive : 0 < width := by
    have := InkMultiply.width_pos input.1
    dsimp [width]
    omega
  have small : input.1 * input.2 + 0 < 10 ^ width := by
    rw [show width = InkMultiply.width input.1 + InkMultiply.width input.2 from rfl,
      Nat.pow_add, Nat.add_zero]
    exact Nat.mul_lt_mul_of_lt_of_lt (InkMultiply.width_bound input.1) (InkMultiply.width_bound input.2)
  obtain ⟨output, actions, ran, answer, _⟩ :=
    InkMultiply.solves_on_worksheet input.1 input.2 0 width (InkMultiply.width input.2)
      original rfl (printed_on_worksheet .multiply _ _ rfl) (InkMultiply.width_pos input.2) (InkMultiply.width_bound input.2) widthPositive small
  refine ⟨output, actions, ran, input.1 * input.2, ?_, rfl⟩
  change InkMultiply.readout (eraseHeader (0,0) output) = some (input.1 * input.2)
  rw [readout_erased]
  simpa using answer

theorem serves_mixed_to_improper (prices : Weights) (law : Overlap.Law)
    (board : (representations .mixedToImproper).ValidDisplay) :
    Guarantees prices law (controllerMemory Joint.program) board.val
      (fun output _ => (representations .mixedToImproper).concreteTask.accepts board
        ((representations .mixedToImproper).abstractOutput output)) := by
  apply serves_printed .mixedToImproper prices law _ board
  intro input
  obtain ⟨output, actions, answer, ran, read, correct⟩ :=
    InkMixed.solves_on_worksheet input (printedBody .mixedToImproper (InkMixed.display input))
      rfl (printed_on_worksheet .mixedToImproper _ _ rfl)
  refine ⟨output, actions, ran, answer, ?_, correct⟩
  change InkMixed.readout (eraseHeader (0,0) output) = some answer
  rw [InkMixed.readout_congr (readout_erased output) rfl (fun y => read_erased output 0 y (by decide))]
  exact read

end Grade4.Standing
