import InkExprProduct

/-! Charged construction of multiplication's operands and zero seeds. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkMultiply
open InkGcd (seq)
open InkDivide (walkBy south)
open InkReduction (stampAt)

theorem depositMultiplicand_runs (input : Board limits) (x : Int) (n : Nat) (digit : Digit)
    (cursor : input.pos = (x,0))
    (prefixRow : ∀ i ≤ n, (input.ink (x+2*(i : Int),16)).isSome = decide (i < n))
    (before : input.ink (x-2,16) = none) (accBlank : input.ink (x+2*(n : Int),17) = none) :
    ∃ output actions, Runs (depositMultiplicand digit) input (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p : Site, output.ink p =
        if p = (x+2*(n : Int),17) then some (digitGlyph 0)
        else if p = (x+2*(n : Int),16) then some (digitGlyph digit) else input.ink p := by
  obtain ⟨row, upSteps, climbed, rowInk, rowPos⟩ := InkDivide.walkBy_runs north 16 input
  have atRow : row.pos = (x,16) := by simp [rowPos, cursor, shift]
  obtain ⟨blank, eastSteps, eastward, atBlank, blankInk⟩ :=
    strideEast_runs row x 16 valuePort 2 n atRow (fun i hi => by
      simpa [rowInk] using prefixRow i hi)
  obtain ⟨written, headSteps, wroteHead, sameHead, headInk⟩ :=
    writeLocal_runs blank valuePort digit (x+2*(n : Int),16) (by simp [atBlank, shift])
      (by simpa [blankInk, rowInk] using prefixRow n (by omega))
  obtain ⟨seeded, seedSteps, wroteSeed, sameSeed, seedInk⟩ :=
    writeLocal_runs written (offset 0 1) 0 (x+2*(n : Int),17) (by simp [sameHead, atBlank, shift])
      (by rw [headInk]; simp [blankInk, rowInk, accBlank])
  have ink (p : Site) : seeded.ink p =
        if p = (x+2*(n : Int),17) then some (digitGlyph 0)
        else if p = (x+2*(n : Int),16) then some (digitGlyph digit) else input.ink p := by
    rw [seedInk, headInk, blankInk, rowInk]
  have westTrack (i : Nat) (hi : i ≤ n) :
      (seeded.ink (x+2*(n : Int)-(2*i : Nat)+(offset (-2) 0).val.1,16+(offset (-2) 0).val.2)).isSome =
        decide (i < n) := by
    have outside₁ :
        (x+2*(n : Int)-(2*i : Nat)+(offset (-2) 0).val.1,16+(offset (-2) 0).val.2) ≠
          (x+2*(n : Int),17) := by intro eq; have bad := congrArg Prod.snd eq; dsimp at bad; omega
    have outside₂ :
        (x+2*(n : Int)-(2*i : Nat)+(offset (-2) 0).val.1,16+(offset (-2) 0).val.2) ≠
          (x+2*(n : Int),16) := by
      intro eq
      have bad := congrArg Prod.fst eq
      dsimp at bad
      push_cast at bad
      omega
    rw [ink, ite_eq_right outside₁, ite_eq_right outside₂]
    by_cases more : i < n
    · have place : x+2*(n : Int)-(2*i : Nat)+(offset (-2) 0).val.1 =
          x+2*((n-i-1 : Nat) : Int) := by
        dsimp
        push_cast
        omega
      rw [place]
      simpa [more, show n-i-1 < n by omega] using prefixRow (n-i-1) (by omega)
    · have same : i = n := by omega
      subst i
      have back : x+2*(n : Int)-(2*n : Nat)+(offset (-2) 0).val.1 = x-2 := by
        dsimp
        push_cast
        omega
      rw [back]
      simp [before]
  obtain ⟨left, westSteps, rewound, atLeft, leftInk⟩ :=
    strideWest_runs seeded (x+2*(n : Int)) 16 (offset (-2) 0) 2 n
      (by simp [sameSeed, sameHead, atBlank]) westTrack
  obtain ⟨output, downSteps, descended, finalInk, finalPos⟩ := InkDivide.walkBy_runs south 16 left
  obtain ⟨actions, ran⟩ := runs_then ⟨upSteps,climbed⟩
    (runs_then ⟨eastSteps,eastward⟩ (runs_then ⟨headSteps,wroteHead⟩
      (runs_then ⟨seedSteps,wroteSeed⟩ (runs_then ⟨westSteps,rewound⟩ ⟨downSteps,descended⟩))))
  exact ⟨output,actions,ran,by simp [finalPos, atLeft, shift],fun p => by rw [finalInk,leftInk,ink]⟩

theorem depositMultiplier_runs (input : Board limits) (x : Int) (n : Nat) (digit : Digit)
    (cursor : input.pos = (x,0))
    (prefixColumn : ∀ i ≤ n, (input.ink (x,20+height i)).isSome = decide (i < n))
    (before : input.ink (x,13) = none)
    (carryBlank : input.ink (x,18+height n) = none)
    (shiftBlank : input.ink (x,23+height n) = none) :
    ∃ output actions, Runs (depositMultiplier digit) input (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p : Site, output.ink p =
        if p = (x,23+height n) then some (digitGlyph 0)
        else if p = (x,18+height n) then some (digitGlyph 0)
        else if p = (x,20+height n) then some (digitGlyph digit) else input.ink p := by
  obtain ⟨blank, upSteps, climbed, atBlank, blankInk⟩ :=
    toProduct_runs input x n cursor prefixColumn
  obtain ⟨header, first, wroteHeader, atHeader, headerInk⟩ :=
    writeLocal_runs blank valuePort digit (x,20+height n) (by simp [atBlank, shift])
      (by simpa [blankInk] using prefixColumn n (by omega))
  obtain ⟨withCarry, second, wroteCarry, atCarry, carryInk⟩ :=
    writeLocal_runs header (offset 0 (-2)) 0 (x,18+height n)
      (by simp [atHeader, atBlank, shift]; omega)
      (by rw [headerInk, ite_eq_right (by intro eq; injection eq; omega), blankInk]; exact carryBlank)
  obtain ⟨withShift, third, wroteShift, atShift, shiftInk⟩ :=
    writeLocal_runs withCarry (offset 0 3) 0 (x,23+height n)
      (by simp [atCarry, atHeader, atBlank, shift]; omega)
      (by rw [carryInk, ite_eq_right (by intro eq; injection eq; omega),
        headerInk, ite_eq_right (by intro eq; injection eq; omega), blankInk]; exact shiftBlank)
  have ink (p : Site) : withShift.ink p =
        if p = (x,23+height n) then some (digitGlyph 0)
        else if p = (x,18+height n) then some (digitGlyph 0)
        else if p = (x,20+height n) then some (digitGlyph digit) else input.ink p := by
    rw [shiftInk,carryInk,headerInk,blankInk]
  have untouched (y : Int) (safe : y ≠ 23+height n ∧ y ≠ 18+height n ∧ y ≠ 20+height n) :
      withShift.ink (x,y) = input.ink (x,y) := by simp [ink, safe.1, safe.2.1, safe.2.2]
  obtain ⟨output, last, returned, atEnd, finalInk⟩ :=
    backFromProduct_runs withShift x n (by rwa [atShift, atCarry, atHeader])
      (fun i hi => by
        rw [untouched _ (by unfold height; omega)]
        simpa [hi] using prefixColumn i (by omega))
      ((untouched 13 (by unfold height; omega)).trans before)
  obtain ⟨actions, ran⟩ := runs_then ⟨upSteps,climbed⟩ (runs_then ⟨first,wroteHeader⟩
    (runs_then ⟨second,wroteCarry⟩ (runs_then ⟨third,wroteShift⟩ ⟨last,returned⟩)))
  exact ⟨output,actions,ran,atEnd,fun p => by rw [finalInk,ink]⟩

end Grade4.InkExpr
