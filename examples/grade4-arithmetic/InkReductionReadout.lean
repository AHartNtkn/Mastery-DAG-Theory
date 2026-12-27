import InkReductionQuotient

/-! Correctness of the aligned two-row fraction answer port. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink InkDecimal InkBand

private theorem parseRows_correct (board : Board limits) (x y : Int) (pairs : Columns)
    (upper lower fuel : Nat) (fits : pairs.length < fuel)
    (upperRow : ∀ i : Nat, i ≤ pairs.length → InkDecimal.read board (x-(i : Int)) (y+1) = pairs[i]?.map (digitGlyph ∘ Prod.fst))
    (lowerRow : ∀ i : Nat, i ≤ pairs.length → InkDecimal.read board (x-(i : Int)) y = pairs[i]?.map (digitGlyph ∘ Prod.snd)) :
    parseRows board x y upper lower fuel =
      some (((pairs.map Prod.fst).foldl (fun n d => d.val+10*n) upper),
        ((pairs.map Prod.snd).foldl (fun n d => d.val+10*n) lower)) := by
  induction pairs generalizing x upper lower fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have upperBlank : InkDecimal.read board x (y+1) = none := by simpa using upperRow 0 (by simp)
      have lowerBlank : InkDecimal.read board x y = none := by simpa using lowerRow 0 (by simp)
      rw [parseRows, upperBlank, lowerBlank]
      rfl
  | cons pair tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have atUpper : InkDecimal.read board x (y+1) = some (digitGlyph pair.1) := by simpa using upperRow 0 (by simp)
      have atLower : InkDecimal.read board x y = some (digitGlyph pair.2) := by simpa using lowerRow 0 (by simp)
      have moreUpper (i : Nat) (within : i ≤ tail.length) : InkDecimal.read board (x-1-(i : Int)) (y+1) =
          tail[i]?.map (digitGlyph ∘ Prod.fst) := by
        simpa [show x-1-(i : Int) = x-((i+1 : Nat) : Int) by omega] using upperRow (i+1) (by simp; omega)
      have moreLower (i : Nat) (within : i ≤ tail.length) : InkDecimal.read board (x-1-(i : Int)) y =
          tail[i]?.map (digitGlyph ∘ Prod.snd) := by
        simpa [show x-1-(i : Int) = x-((i+1 : Nat) : Int) by omega] using lowerRow (i+1) (by simp; omega)
      have up := pair.1.isLt
      have lo := pair.2.isLt
      rw [parseRows, atUpper, atLower]
      simp only [digitGlyph, glyph, up, lo, and_self, ite_true, List.map_cons, List.foldl_cons]
      rw [Nat.add_comm (10*upper), Nat.add_comm (10*lower)]
      exact ih _ _ _ fuel (by simp at fits; omega) moreUpper moreLower

/-- The worksheet port reads the two visible aligned rows, without using any
geometry of the preceding gcd or division workspaces. -/
theorem readReduced_correct (board : Board limits) (x y : Int) (digits : Columns)
    (cursor : board.pos = (x,y)) (fits : (digits.length : Int) ≤ x) (positiveX : 0 < x)
    (upperBlank : InkDecimal.read board x (y+1) = none) (lowerBlank : InkDecimal.read board x y = none)
    (upperRow : ∀ i : Nat, i ≤ digits.length → InkDecimal.read board (x-1-(i : Int)) (y+1) =
      digits[i]?.map (digitGlyph ∘ Prod.fst))
    (lowerRow : ∀ i : Nat, i ≤ digits.length → InkDecimal.read board (x-1-(i : Int)) y =
      digits[i]?.map (digitGlyph ∘ Prod.snd))
    (positiveDen : 0 < digitValue (digits.map Prod.snd).reverse) :
    readReduced board =
      some ⟨digitValue (digits.map Prod.fst).reverse, digitValue (digits.map Prod.snd).reverse, positiveDen⟩ := by
  have parsed := parseRows_correct board (x-1) y digits 0 0 (x.toNat+1) (by omega) upperRow lowerRow
  rw [InkDivide.fold_big_endian, InkDivide.fold_big_endian] at parsed
  simp [readReduced, cursor, positiveX, upperBlank, lowerBlank, guard, bind, Option.bind,
    parsed, positiveDen, pure]

end Grade4.InkReduction
