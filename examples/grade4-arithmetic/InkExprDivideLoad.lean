import InkExprDivide
import InkExprMotion

/-! Charged dividend and divisor writes in the expression division panel. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkReduction (scanEast_runs scanWest_runs)

private theorem rulerExtend_runs (input : Board limits) (x : Int) (n : Nat)
    (cursor : input.pos = (x,0))
    (ruler : ∀ i ≤ n, (input.ink (x-2-(i : Int),-10)).isSome = decide (i < n))
    (before : input.ink (x-1,-10) = none) :
    ∃ output actions, Runs extendDividendRuler input (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p : Site, output.ink p =
        if p = (x-2-(n : Int),-10) then some (digitGlyph 1) else input.ink p := by
  obtain ⟨low, down, descended, lowInk, lowPos⟩ := InkDivide.walkBy_runs south 10 input
  obtain ⟨left, away, leftward, leftInk, leftPos⟩ := InkDivide.walkBy_runs west 2 low
  have start : left.pos = (x-2,-10) := by simp [leftPos, lowPos, cursor, shift, Int.sub_eq_add_neg]
  have line (u : Int) (lo : x-2-(n : Int) ≤ u) (hi : u ≤ x-2) :
      (left.ink (u+valuePort.val.1,-10+valuePort.val.2)).isSome =
        decide (x-2-(n : Int) < u) := by
    let i := (x-2-u).toNat
    have place : x-2-(i : Int) = u := by dsimp [i]; omega
    have test : i < n ↔ x-2-(n : Int) < u := by omega
    simpa [leftInk, lowInk, place, test] using ruler i (by omega)
  obtain ⟨blank, scanned, searched, atBlank, blankInk⟩ :=
    scanWest_runs left (x-2) (-10) (x-2-(n : Int)) valuePort start (by omega) line
  obtain ⟨written, marker, stamped, samePos, updated⟩ :=
    writeLocal_runs blank valuePort 1 (x-2-(n : Int),-10) (by simp [atBlank, shift])
      (by simpa [blankInk, leftInk, lowInk] using ruler n (by omega))
  have ink (p : Site) : written.ink p =
        if p = (x-2-(n : Int),-10) then some (digitGlyph 1) else input.ink p := by
    rw [updated, blankInk, leftInk, lowInk]
  have eastTrack (u : Int) (lo : x-2-(n : Int) ≤ u) (hi : u ≤ x-2) :
      (written.ink (u+(offset 1 0).val.1,-10+(offset 1 0).val.2)).isSome = decide (u < x-2) := by
    have unique : (u+(offset 1 0).val.1,-10+(offset 1 0).val.2) ≠ (x-2-(n : Int),-10) := by
      intro eq
      have bad := congrArg Prod.fst eq
      dsimp at bad
      omega
    rw [ink, ite_eq_right unique]
    by_cases beforeEnd : u < x-2
    · let i := (x-2-(u+1)).toNat
      have atDigit : x-2-(i : Int) = u+1 := by dsimp [i]; omega
      have visible : i < n := by omega
      simpa [atDigit, beforeEnd, visible] using ruler i (by omega)
    · have atEnd : u+(offset 1 0).val.1 = x-1 := by dsimp; omega
      rw [atEnd]
      simpa [beforeEnd] using before
  obtain ⟨right, back, returned, atRight, backInk⟩ :=
    scanEast_runs written (x-2-(n : Int)) (-10) (x-2) (offset 1 0)
      (samePos.trans atBlank) (by omega) eastTrack
  obtain ⟨under, horizontal, crossed, underInk, underPos⟩ := InkDivide.walkBy_runs InkBand.east 2 right
  obtain ⟨output, upward, climbed, finalInk, finalPos⟩ := InkDivide.walkBy_runs north 10 under
  obtain ⟨actions, ran⟩ := runs_then ⟨down,descended⟩ (runs_then ⟨away,leftward⟩
    (runs_then ⟨scanned,searched⟩ (runs_then ⟨marker,stamped⟩
      (runs_then ⟨back,returned⟩ (runs_then ⟨horizontal,crossed⟩ ⟨upward,climbed⟩)))))
  exact ⟨output,actions,ran,by simp [finalPos, underPos, atRight, shift],
    fun p => by rw [finalInk, underInk, backInk, ink]⟩

theorem depositDivisor_runs (input : Board limits) (x : Int) (n : Nat) (digit : Digit)
    (cursor : input.pos = (x,0))
    (ruler : ∀ i ≤ n, (input.ink (x-2-(i : Int),-10)).isSome = decide (i < n))
    (rulerEdge : input.ink (x-1,-10) = none)
    (prefixRow : ∀ i ≤ n, (input.ink (x+(i : Int),-22)).isSome = decide (i < n))
    (before : input.ink (x-1,-22) = none) (remBlank : input.ink (x+(n : Int),-20) = none) :
    ∃ output actions, Runs (depositDivisor digit) input (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p : Site, output.ink p =
        if p = (x+(n : Int),-20) then some (digitGlyph 0)
        else if p = (x+(n : Int),-22) then some (digitGlyph digit)
        else if p = (x-2-(n : Int),-10) then some (digitGlyph 1) else input.ink p := by
  obtain ⟨atRuler, head, extended, atAnchor, rulerInk⟩ :=
    rulerExtend_runs input x n cursor ruler rulerEdge
  have other (p : Site) (different : p.2 ≠ -10) : atRuler.ink p = input.ink p := by
    rw [rulerInk, ite_eq_right (fun eq => different (congrArg Prod.snd eq))]
  obtain ⟨low, down, descended, lowInk, lowPos⟩ := InkDivide.walkBy_runs south 20 atRuler
  have start : low.pos = (x,-20) := by simp [lowPos, atAnchor, shift]
  obtain ⟨blank, east, scanned, atBlank, blankInk⟩ :=
    strideEast_runs low x (-20) divisorDigitPort 1 n start (fun i hi => by
      rw [lowInk, other _ (by dsimp; omega)]
      simpa using prefixRow i hi)
  obtain ⟨written, first, marked, samePos, digitInk⟩ :=
    writeLocal_runs blank divisorDigitPort digit (x+(n : Int),-22) (by simp [atBlank, shift])
      (by rw [blankInk, lowInk, other _ (by dsimp; omega)]; simpa using prefixRow n (by omega))
  obtain ⟨seeded, second, seededRun, seedPos, seedInk⟩ :=
    writeLocal_runs written valuePort 0 (x+(n : Int),-20) (by simp [samePos, atBlank, shift])
      (by rw [digitInk, ite_eq_right (by intro eq; injection eq; omega), blankInk, lowInk,
        other _ (by dsimp; omega)]; exact remBlank)
  have ink (p : Site) : seeded.ink p =
        if p = (x+(n : Int),-20) then some (digitGlyph 0)
        else if p = (x+(n : Int),-22) then some (digitGlyph digit)
        else if p = (x-2-(n : Int),-10) then some (digitGlyph 1) else input.ink p := by
    rw [seedInk,digitInk,blankInk,lowInk,rulerInk]
  have westTrack (u : Int) (lo : x ≤ u) (hi : u ≤ x+(n : Int)) :
      (seeded.ink (u+(offset (-1) (-2)).val.1,-20+(offset (-1) (-2)).val.2)).isSome = decide (x < u) := by
    have seedOff : (u-1,-22) ≠ (x+(n : Int),-20) := by intro eq; injection eq; omega
    have digitOff : (u-1,-22) ≠ (x+(n : Int),-22) := by intro eq; injection eq; omega
    have rulerOff : (u-1,-22) ≠ (x-2-(n : Int),-10) := by intro eq; injection eq; omega
    change (seeded.ink (u+-1,-22)).isSome = _
    have address : u + -1 = u-1 := by omega
    rw [address, ink, ite_eq_right seedOff, ite_eq_right digitOff, ite_eq_right rulerOff]
    by_cases atStart : u = x
    · simp [atStart, before]
    · let i := (u-x-1).toNat
      have place : x+(i : Int) = u-1 := by dsimp [i]; omega
      have occupied : i < n := by omega
      simpa [place, occupied, show x < u by omega] using prefixRow i (by omega)
  obtain ⟨rewound, west, returned, atX, westInk⟩ :=
    scanWest_runs seeded (x+(n : Int)) (-20) x (offset (-1) (-2))
      (by simp [seedPos, samePos, atBlank]) (by omega) westTrack
  obtain ⟨output, tail, climbed, finalInk, finalPos⟩ := InkDivide.walkBy_runs north 20 rewound
  obtain ⟨actions, ran⟩ := runs_then (runs_then ⟨head,extended⟩ ⟨down,descended⟩)
    (runs_then ⟨east,scanned⟩ (runs_then ⟨first,marked⟩ (runs_then ⟨second,seededRun⟩
      (runs_then ⟨west,returned⟩ ⟨tail,climbed⟩))))
  exact ⟨output,actions,ran,by simp [finalPos, atX, shift],fun p => by rw [finalInk,westInk,ink]⟩

theorem depositDividend_runs (input : Board limits) (x : Int) (width n : Nat) (digit : Digit)
    (inside : n < width) (cursor : input.pos = (x,0))
    (ruler : ∀ i ≤ width, (input.ink (x-2-(i : Int),-10)).isSome = decide (i < width))
    (rulerEdge : input.ink (x-1,-10) = none)
    (prefixRow : ∀ i ≤ n, (input.ink (x-1-(width : Int)+(i : Int),-20)).isSome = decide (i < n)) :
    ∃ output actions, Runs (depositDividend digit) input (output,true) actions ∧
      output.pos = (x,0) ∧
      ∀ p : Site, output.ink p =
        if p = (x-1-(width : Int)+(n : Int),-20) then some (digitGlyph digit) else input.ink p := by
  obtain ⟨low, down, descended, lowInk, lowPos⟩ := InkDivide.walkBy_runs south 10 input
  obtain ⟨left, away, leftward, leftInk, leftPos⟩ := InkDivide.walkBy_runs west 2 low
  have atLeft : left.pos = (x-2,-10) := by simp [leftPos, lowPos, cursor, shift, Int.sub_eq_add_neg]
  obtain ⟨edge, west, scanned, atEdge, edgeInk⟩ :=
    strideWest_runs left (x-2) (-10) valuePort 1 width atLeft (fun i hi => by
      simpa [leftInk,lowInk] using ruler i hi)
  obtain ⟨back, step, stepped, backInk, backPos⟩ := InkDivide.walkBy_runs east 1 edge
  obtain ⟨atRow, downward, dropped, rowInk, rowPos⟩ := InkDivide.walkBy_runs south 10 back
  let start := x-1-(width : Int)
  have rowStart : atRow.pos = (start,-20) := by
    simp [rowPos, backPos, atEdge, shift, start]
    omega
  have unchanged : atRow.ink = input.ink :=
    rowInk.trans (backInk.trans (edgeInk.trans (leftInk.trans lowInk)))
  obtain ⟨blank, east, searched, atBlank, blankInk⟩ :=
    strideEast_runs atRow start (-20) valuePort 1 n rowStart (fun i hi => by
      simpa [unchanged, start] using prefixRow i hi)
  obtain ⟨written, mark, marked, still, inkWrite⟩ :=
    writeLocal_runs blank valuePort digit (start+(n : Int),-20) (by simp [atBlank, shift])
      (by simpa [blankInk, unchanged, start] using prefixRow n (by omega))
  have ink (p : Site) : written.ink p =
      if p = (start+(n : Int),-20) then some (digitGlyph digit) else input.ink p := by
    rw [inkWrite, blankInk, unchanged]
  obtain ⟨above, up, rose, aboveInk, abovePos⟩ := InkDivide.walkBy_runs north 10 written
  have aboveMark : above.pos = (start+(n : Int),-10) := by simp [abovePos, still, atBlank, shift]
  have notPast : start+(n : Int) ≤ x-2 := by dsimp [start]; omega
  have line (u : Int) (lo : start+(n : Int) ≤ u) (hi : u ≤ x-2) :
      (above.ink (u+(offset 1 0).val.1,-10+(offset 1 0).val.2)).isSome = decide (u < x-2) := by
    have off : (u+(offset 1 0).val.1,-10+(offset 1 0).val.2) ≠ (start+(n : Int),-20) := by
      intro eq
      have bad := congrArg Prod.snd eq
      dsimp at bad
      omega
    rw [aboveInk, ink, ite_eq_right off]
    by_cases beforeEnd : u < x-2
    · let i := (x-2-(u+1)).toNat
      have atDigit : x-2-(i : Int) = u+1 := by dsimp [i]; omega
      have visible : i < width := by dsimp [start] at lo; omega
      simpa [atDigit, beforeEnd, visible] using ruler i (by omega)
    · have atEnd : u+(offset 1 0).val.1 = x-1 := by dsimp; omega
      rw [atEnd]
      simpa [beforeEnd] using rulerEdge
  obtain ⟨right, backTrack, returned, atRight, rightInk⟩ :=
    scanEast_runs above (start+(n : Int)) (-10) (x-2) (offset 1 0) aboveMark notPast line
  obtain ⟨under, horizontal, crossed, underInk, underPos⟩ := InkDivide.walkBy_runs InkBand.east 2 right
  obtain ⟨output, upward, climbed, finalInk, finalPos⟩ := InkDivide.walkBy_runs north 10 under
  obtain ⟨actions, ran⟩ := runs_then ⟨down,descended⟩ (runs_then ⟨away,leftward⟩
    (runs_then ⟨west,scanned⟩ (runs_then ⟨step,stepped⟩ (runs_then ⟨downward,dropped⟩
      (runs_then ⟨east,searched⟩ (runs_then ⟨mark,marked⟩ (runs_then ⟨up,rose⟩
        (runs_then ⟨backTrack,returned⟩ (runs_then ⟨horizontal,crossed⟩ ⟨upward,climbed⟩)))))))))
  exact ⟨output,actions,ran,by simp [finalPos, underPos, atRight, shift],
    fun p => by rw [finalInk, underInk, rightInk, aboveInk, ink]⟩

end Grade4.InkExpr
