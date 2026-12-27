import InkMultiply

/-! Mixed-number conversion on the multiplication worksheet. -/

set_option autoImplicit false

namespace Grade4.InkMixed
open Ink Ink.Procedure InkMultiply
open InkDecimal (limits digitGlyph units)

private def responseWidth (input : MixedForm) : Nat :=
  width input.whole + width input.den

def display (input : MixedForm) : Board limits :=
  displayOperands input.whole input.den input.rem (responseWidth input) (width input.den)

/-- Read the original decimal digits of the denominator from the multiplier header. -/
private def readHeader (board : Board limits) : Nat → Nat → Option Nat
  | j, 0 => if InkDecimal.read board 0 (height j) = none then some 0 else none
  | j, count+1 => do
    let digit ← InkDecimal.read board 0 (height j)
    guard (digit.val < 10)
    let rest ← readHeader board (j+1) count
    pure (digit.val + 10*rest)

def readout (board : Board limits) : Option FractionForm := do
  let num ← InkMultiply.readout board
  let den ← readHeader board 0 (board.pos.2/7).toNat
  if positive : 0 < den then some ⟨num, den, positive⟩ else none

/-- Readout depends on the multiplication answer, the cursor's row and the denominator column. -/
theorem readout_congr {a b : Board limits}
    (result : InkMultiply.readout a = InkMultiply.readout b)
    (sameRow : a.pos.2 = b.pos.2)
    (denominator : ∀ y, InkDecimal.read a 0 y = InkDecimal.read b 0 y) :
    readout a = readout b := by
  have sameHeader (j count : Nat) : readHeader a j count = readHeader b j count := by
    induction count generalizing j with
    | zero => simp [readHeader, denominator]
    | succ count ih => simp [readHeader, denominator, ih]
  simp only [readout, result, sameRow, sameHeader]

private theorem header_value (board : Board limits) (j count value : Nat)
    (printed : ∀ i : Nat, i ≤ count → InkDecimal.read board 0 (height (j+i)) =
      if i < count then some (digitGlyph (digitAt value i)) else none) :
    readHeader board j count = some (value % 10^count) := by
  induction count generalizing j value with
  | zero =>
    have empty : InkDecimal.read board 0 (height j) = none := by simpa using printed 0 (by omega)
    simp [readHeader, empty, Nat.mod_one]
  | succ count ih =>
    have first : InkDecimal.read board 0 (height j) = some (digitGlyph (units value)) := by
      simpa [digitAt_zero] using printed 0 (by omega)
    have tail (i : Nat) (inside : i ≤ count) : InkDecimal.read board 0 (height (j+1+i)) =
        if i < count then some (digitGlyph (digitAt (value/10) i)) else none := by
      simpa [show j+1+i = j+(i+1) by omega, digitAt_succ] using printed (i+1) (by omega)
    have digit : value % 10 < 10 := Nat.mod_lt _ (by decide)
    simp [readHeader, first, InkDecimal.digitGlyph, InkDecimal.glyph, units, digit,
      ih _ _ tail, bind, Option.bind, pure, guard]
    rw [Nat.pow_succ, Nat.mul_comm (10^count) 10, Nat.mod_mul]

private theorem numerator_bound (input : MixedForm) :
    input.whole * input.den + input.rem < 10 ^ responseWidth input := by
  unfold responseWidth
  rw [Nat.pow_add]
  calc
    _ < input.whole * input.den + input.den :=
      Nat.add_lt_add_left input.rem_lt _
    _ = (input.whole+1)*input.den := by simp [Nat.add_mul]
    _ < (input.whole+1)*10^width input.den :=
      Nat.mul_lt_mul_of_pos_left (width_bound input.den) (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (width_bound input.whole)

theorem solves_on_worksheet (input : MixedForm) (original : Board limits)
    (cursor : original.pos = (0,0))
    (sheet : InkMultiply.OnWorksheet original (display input) (width input.den)) :
    ∃ out actions answer, Runs InkMultiply.program original (out,true) actions ∧
      readout out = some answer ∧ mixedToImproperCorrect input answer := by
  have positive : 0 < responseWidth input := by
    have := width_pos input.whole
    unfold responseWidth
    omega
  obtain ⟨out, actions, ran, numerator, row, _, headers, _⟩ :=
    InkMultiply.solves_on_worksheet input.whole input.den input.rem (responseWidth input) (width input.den)
      original cursor sheet (width_pos input.den) (width_bound input.den) positive (numerator_bound input)
  have heightCount : (out.pos.2 / 7).toNat = width input.den := by
    simp [row, height]
  have denominator : readHeader out 0 (width input.den) = some input.den := by
    rw [header_value out 0 _ input.den (by intro i inside; simpa using headers i inside), Nat.mod_eq_of_lt (width_bound input.den)]
  have denPos : 0 < input.den := by have := input.den_ge; omega
  refine ⟨out, actions, ⟨_, input.den, denPos⟩, ran, ?_, ⟨rfl,rfl⟩⟩
  simp [readout, numerator, heightCount, denominator, denPos, bind, Option.bind]

theorem solves_mixed_to_improper (input : MixedForm) :
    ∃ out actions answer, Runs InkMultiply.program (display input) (out,true) actions ∧
      readout out = some answer ∧ mixedToImproperCorrect input answer :=
  solves_on_worksheet input (display input) rfl (fun _ _ _ _ _ => rfl)

end Grade4.InkMixed
