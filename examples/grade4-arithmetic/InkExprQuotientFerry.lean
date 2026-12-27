import InkExprDivisionMotion
import InkExprDepositProof

/-! Move the written little-endian quotient back from the last division rung. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy)
open InkReduction (scanEast_runs scanWest_runs forDigits_indexed_runs)

abbrev divisionBottom (steps : Nat) : Int := -20-7*(steps : Int)

structure QuotientResult (board : Board limits) (x : Int) (steps : Nat)
    (digits : List Digit) (copied : Nat) : Prop where
  rungs : ∀ i ≤ steps, (board.ink (x,divisionBottom i)).isSome
  bottom : board.ink (x,divisionBottom steps-7) = none
  top : board.ink (x,-13) = none
  source : ∀ i ≤ digits.length, board.ink (x-2-(i : Int),divisionBottom steps+1) =
    digits[i]?.map digitGlyph
  progress : ∀ i ≤ digits.length,
    (board.ink (x-2-(i : Int),divisionBottom steps-1)).isSome = decide (i < copied)
  rightEdge : board.ink (x-1,divisionBottom steps-1) = none
  dest : ∀ i ≤ digits.length, board.ink (x+(i : Int),2) =
    if i < copied then digits[i]?.map digitGlyph else none

theorem QuotientResult.congr {board output : Board limits} {x : Int} {steps : Nat}
    {digits : List Digit} {copied : Nat} (h : QuotientResult board x steps digits copied)
    (same : output.ink = board.ink) : QuotientResult output x steps digits copied := by
  cases h
  constructor <;> simpa [same]

theorem quotientToAnchor_runs (input : Board limits) (x : Int) (steps n : Nat)
    (pos : input.pos = (x-2-(n : Int),divisionBottom steps))
    (progress : ∀ i < n, (input.ink (x-2-(i : Int),divisionBottom steps-1)).isSome)
    (rightEdge : input.ink (x-1,divisionBottom steps-1) = none)
    (rungs : ∀ i ≤ steps, (input.ink (x,divisionBottom i)).isSome)
    (top : input.ink (x,-13) = none) :
    ∃ output actions, Runs quotientToAnchor input (output,true) actions ∧
      output.pos = (x,0) ∧ output.ink = input.ink := by
  let y := divisionBottom steps
  have track (u : Int) (lo : x-2-(n : Int) ≤ u) (hi : u ≤ x-2) :
      (input.ink (u+nextCopiedQuotient.val.1,y+nextCopiedQuotient.val.2)).isSome = decide (u < x-2) := by
    by_cases before : u < x-2
    · let i := (x-3-u).toNat
      have place : x-2-(i : Int) = u+1 := by dsimp [i]; omega
      have visible : i < n := by dsimp [i]; omega
      change (input.ink (u+1,y-1)).isSome = _
      rw [← place]
      simpa [y, before, place] using progress i visible
    · have same : u = x-2 := by omega
      subst u
      have point : x-2+nextCopiedQuotient.val.1 = x-1 := by dsimp; omega
      rw [point]
      simpa [y, Int.sub_eq_add_neg, before] using rightEdge
  obtain ⟨atRight, front, moved, rightPos, rightInk⟩ :=
    scanEast_runs input (x-2-(n : Int)) y (x-2) nextCopiedQuotient pos (by omega) track
  obtain ⟨atZero, medial, stepped, zeroInk, zeroPos⟩ := InkDivide.walkBy_runs east 2 atRight
  have atZero' : atZero.pos = (x,divisionBottom steps) := by simp [zeroPos, rightPos, shift, y]
  obtain ⟨output, tail, climbed, atEnd, same⟩ :=
    ascendRungs_runs atZero x steps atZero' (fun i hi => by rw [zeroInk,rightInk]; exact rungs i hi)
      (by rwa [zeroInk,rightInk])
  obtain ⟨actions, ran⟩ :=
    runs_then ⟨front,moved⟩ (runs_then ⟨medial,stepped⟩ ⟨tail,climbed⟩)
  exact ⟨output,actions,ran,atEnd,same.trans (zeroInk.trans rightInk)⟩

theorem ferryQuotient_runs (input : Board limits) (width token steps : Nat) (tokens : List Token)
    (digits : List Digit) (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token-2,divisionBottom steps))
    (ready : QuotientResult input (anchor width token) steps digits 0) :
    ∃ output actions,
      Runs (InkReduction.forDigits quotientPort ferryQuotientDigit) input (output,true) actions ∧
      output.pos = (anchor width token-2-(digits.length : Int),divisionBottom steps) ∧
      QuotientResult output (anchor width token) steps digits digits.length ∧
      (∀ p : Site, (p.2 ≠ divisionBottom steps-1 ∧ p.2 ≠ 2) ∨
        (p.2 = 2 ∧ p.1 < anchor width token) ∨
        p.1 < anchor width token-(digits.length : Int)-1 ∨ anchor width token+(digits.length : Int) ≤ p.1 →
        output.ink p = input.ink p) := by
  let x := anchor width token
  let y := divisionBottom steps
  let state (n : Nat) (board : Board limits) :=
    board.pos = (x-2-(n : Int),y) ∧ QuotientResult board x steps digits n ∧
    ∀ p : Site, (p.2 ≠ y-1 ∧ p.2 ≠ 2) ∨ (p.2 = 2 ∧ p.1 < x) ∨ p.1 < x-(digits.length : Int)-1 ∨ x+(digits.length : Int) ≤ p.1 →
      board.ink p = input.ink p
  have visible (n : Nat) (inside : n ≤ digits.length) (board : Board limits)
      (current : state n board) : sample board quotientPort = digits[n]?.map digitGlyph := by
    simpa [sample, shift, current.1, y] using current.2.1.source n inside
  have one (n : Nat) (inside : n < digits.length) (board : Board limits)
      (current : state n board) :
      ∃ output actions, Runs (ferryQuotientDigit digits[n]) board (output,true) actions ∧
        state (n+1) output := by
    let mark := (x-2-(n : Int),y-1)
    have fresh : board.ink mark = none := by simpa [mark, y] using current.2.1.progress n (by omega)
    obtain ⟨marked, head, stamped, still, markInk⟩ :=
      writeLocal_runs board copiedQuotient 1 mark (by simp [mark, current.1, shift, Int.sub_eq_add_neg]) fresh
    have keep (p : Site) (off : p ≠ mark) : marked.ink p = board.ink p := by
      rw [markInk, ite_eq_right off]
    have safe (p : Site) (nonmark : p.2 ≠ y-1) : marked.ink p = board.ink p :=
      keep p (fun eq => nonmark (congrArg Prod.snd eq))
    have rungs (i : Nat) (hi : i ≤ steps) : (marked.ink (x,divisionBottom i)).isSome := by
      rw [keep _ (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
      exact current.2.1.rungs i hi
    have oldMarks (i : Nat) (hi : i < n) : (marked.ink (x-2-(i : Int),y-1)).isSome := by
      rw [keep _ (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
      simpa [y, hi] using current.2.1.progress i (by omega)
    have before : marked.ink (x-1,y-1) = none := by
      rw [keep _ (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
      exact current.2.1.rightEdge
    obtain ⟨atAnchor, traveled, moved, anchorPos, anchorInk⟩ :=
      quotientToAnchor_runs marked x steps n (still.trans current.1) oldMarks before rungs
        (by rw [safe _ (by dsimp [y,divisionBottom]; omega)]; exact current.2.1.top)
    have anchorRail : Rail atAnchor width tokens := rail.congr (fun u => by
      rw [anchorInk, safe _ (by dsimp [y,divisionBottom]; omega)]
      exact current.2.2 (u,0) (Or.inl ⟨by dsimp [y,divisionBottom]; omega, by dsimp; omega⟩))
    have destPrefix (i : Nat) (hi : i ≤ n) :
        (atAnchor.ink (x+(i : Int),2)).isSome = decide (i < n) := by
      rw [anchorInk, safe _ (by dsimp [y,divisionBottom]; omega), current.2.1.dest i (by omega)]
      by_cases before : i < n
      · simp [before, List.getElem?_eq_getElem (show i < digits.length by omega)]
      · simp [before]
    obtain ⟨withDigit, put, placed, stayed, digitInk⟩ :=
      writeResult_runs atAnchor width token n tokens anchorRail within (by omega) digits[n]
        anchorPos destPrefix
    have combined (p : Site) :
        withDigit.ink p = if p = (x+(n : Int),2) then some (digitGlyph digits[n])
          else if p = mark then some (digitGlyph 1) else board.ink p := by
      rw [digitInk,anchorInk,markInk]
    have settled (p : Site) (notDest : p.2 ≠ 2) (notMark : p ≠ mark) :
        withDigit.ink p = board.ink p := by
      rw [combined, ite_eq_right (fun eq => notDest (congrArg Prod.snd eq)), ite_eq_right notMark]
    obtain ⟨bottom, path, descended, bottomPos, bottomInk⟩ :=
      descendRungs_runs withDigit x steps stayed
        (fun i hi => by rw [settled _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
                        exact current.2.1.rungs i hi)
        (by rw [settled _ (by dsimp [divisionBottom]; omega) (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
            exact current.2.1.bottom)
    obtain ⟨left, two, stepped, leftInk, leftPos⟩ := InkDivide.walkBy_runs west 2 bottom
    have atLeft : left.pos = (x-2,y) := by simp [leftPos, bottomPos, shift, y, Int.sub_eq_add_neg]
    have newProgress (i : Nat) (hi : i ≤ digits.length) :
        (left.ink (x-2-(i : Int),y-1)).isSome = decide (i < n+1) := by
      rw [leftInk,bottomInk,combined]
      have off : (x-2-(i : Int),y-1) ≠ (x+(n : Int),2) := by
        intro eq
        have bad := congrArg Prod.snd eq
        dsimp [y,divisionBottom] at bad
        omega
      rw [ite_eq_right off]
      by_cases atNew : i = n
      · subst i
        simp [mark]
      · have before : i < n+1 ↔ i < n := by omega
        have other : (x-2-(i : Int),y-1) ≠ mark := by
          intro eq
          have bad := congrArg Prod.fst eq
          dsimp [mark] at bad
          omega
        simp [other, before, y, current.2.1.progress i hi]
    have track (u : Int) (lo : x-2-((n+1 : Nat) : Int) ≤ u) (hi : u ≤ x-2) :
        (left.ink (u+copiedQuotient.val.1,y+copiedQuotient.val.2)).isSome =
          decide (x-2-((n+1 : Nat) : Int) < u) := by
      let i := (x-2-u).toNat
      have place : x-2-(i : Int) = u := by dsimp [i]; omega
      have before : i < n+1 ↔ x-2-((n+1 : Nat) : Int) < u := by omega
      simp only [Int.add_zero]
      rw [show y + -1 = y-1 by omega]
      change (left.ink (u,y-1)).isSome = _
      rw [← place]
      simpa [before, place] using newProgress i (by omega)
    obtain ⟨output, last, resumed, position, same⟩ :=
      scanWest_runs left (x-2) y (x-2-((n+1 : Nat) : Int)) copiedQuotient atLeft (by omega) track
    have frame (p : Site) (outside : (p.2 ≠ y-1 ∧ p.2 ≠ 2) ∨ (p.2 = 2 ∧ p.1 < x) ∨ p.1 < x-(digits.length : Int)-1 ∨
        x+(digits.length : Int) ≤ p.1) : output.ink p = board.ink p := by
      have off₁ : p ≠ (x+(n : Int),2) := by intro eq; subst p; dsimp at outside; omega
      have off₂ : p ≠ mark := by intro eq; subst p; dsimp [mark,y,divisionBottom] at outside; omega
      rw [same,leftInk,bottomInk,combined,ite_eq_right off₁,ite_eq_right off₂]
    have restore (p : Site) (notDest : p.2 ≠ 2) (notMark : p ≠ mark) :
        output.ink p = board.ink p := by
      rw [same,leftInk,bottomInk,settled p notDest notMark]
    have result : QuotientResult output x steps digits (n+1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [restore _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
        exact current.2.1.rungs i hi
      · rw [restore _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark] at bad; omega)]
        exact current.2.1.bottom
      · rw [restore _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.snd eq; dsimp [mark,y,divisionBottom] at bad; omega)]
        exact current.2.1.top
      · intro i hi
        rw [restore _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.snd eq; dsimp [mark,y,divisionBottom] at bad; omega)]
        exact current.2.1.source i hi
      · intro i hi
        rw [same]
        exact newProgress i hi
      · rw [restore _ (by dsimp [divisionBottom]; omega)
          (by intro eq; have bad := congrArg Prod.fst eq; dsimp [mark,y,divisionBottom] at bad; omega)]
        exact current.2.1.rightEdge
      · intro i hi
        rw [same,leftInk,bottomInk,combined]
        by_cases equal : i = n
        · subst i
          simp [List.getElem?_eq_getElem inside]
        · have distinct : (i : Int) ≠ (n : Int) := by omega
          have before : i < n+1 ↔ i < n := by omega
          have off : (x+(i : Int),2) ≠ mark := by
            intro eq
            have bad := congrArg Prod.snd eq
            dsimp [mark,y,divisionBottom] at bad
            omega
          simp [distinct, off, before, current.2.1.dest i hi]
    obtain ⟨actions, ran⟩ := runs_then ⟨head,stamped⟩ (runs_then ⟨traveled,moved⟩
      (runs_then ⟨put,placed⟩ (runs_then ⟨path,descended⟩ (runs_then ⟨two,stepped⟩ ⟨last,resumed⟩))))
    exact ⟨output,actions,ran,position,result,fun p h => (frame p h).trans (current.2.2 p h)⟩
  exact forDigits_indexed_runs quotientPort ferryQuotientDigit digits state visible one input
    ⟨by simpa [x,y] using cursor,ready,fun _ _ => rfl⟩

theorem divideFinish_runs (input : Board limits) (width token steps : Nat)
    (tokens : List Token) (digits : List Digit)
    (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token+(width : Int),divisionBottom steps))
    (ready : QuotientPanel input (anchor width token) width steps digits)
    (clean : ∀ i ≤ digits.length, input.ink (anchor width token+(i : Int),2) = none) :
    ∃ output actions, Runs divideFinish input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ (i : Nat), i ≤ digits.length →
        output.ink (anchor width token+(i : Int),2) = digits[i]?.map digitGlyph) ∧
      (∀ p : Site, (p.2 ≠ divisionBottom steps-1 ∧ p.2 ≠ 2) ∨
        (p.2 = 2 ∧ p.1 < anchor width token) ∨
        p.1 < anchor width token-(digits.length : Int)-1 ∨
        anchor width token+(digits.length : Int) ≤ p.1 → output.ink p = input.ink p) := by
  let x := anchor width token
  let y := divisionBottom steps
  have track (u : Int) (lo : x ≤ u) (hi : u ≤ x+(width : Int)) :
      (input.ink (u+(offset (-1) 0).val.1,y+(offset (-1) 0).val.2)).isSome =
        decide (x < u) := by
    by_cases atStart : u = x
    · subst u
      simpa [y, Int.sub_eq_add_neg] using ready.leftOfRemainder
    · let j := (u-x-1).toNat
      have place : x+(j : Int) = u + -1 := by dsimp [j]; omega
      have within : j < width := by omega
      have point : anchor width token+(j : Int) = u + -1 := place
      simpa [point, y, within, show x < u by omega] using ready.remainder j (by omega)
  obtain ⟨atZero, head, rewound, zeroPos, zeroInk⟩ :=
    scanWest_runs input (x+(width : Int)) y x (offset (-1) 0) cursor (by omega) track
  obtain ⟨start, first, walked, startInk, startPos⟩ := InkDivide.walkBy_runs west 2 atZero
  have atStart : start.pos = (x-2,y) := by simp [startPos, zeroPos, shift, Int.sub_eq_add_neg]
  have above : divisionBottom steps+1 = -19-7*(steps : Int) := by unfold divisionBottom; omega
  have below : divisionBottom steps-1 = -21-7*(steps : Int) := by unfold divisionBottom; omega
  have row : QuotientResult input x steps digits 0 :=
    ⟨ready.rungs,ready.underneath,ready.leadingEdge,
      fun i hi => by simpa [above] using ready.quotient i hi,
      fun i hi => by simpa [below] using ready.progress i hi,
      by simpa [below] using ready.rightOfProgress,fun i hi => by simpa using clean i hi⟩
  have preserved := startInk.trans zeroInk
  obtain ⟨filled, body, copied, atEnd, final, frame⟩ :=
    ferryQuotient_runs start width token steps tokens digits
      (rail.congr (fun u => congrFun preserved (u,0))) within distance atStart (row.congr preserved)
  obtain ⟨output, tail, returned, atAnchor, same⟩ :=
    quotientToAnchor_runs filled x steps digits.length atEnd
      (fun i hi => by simpa [hi] using final.progress i (by omega))
      final.rightEdge final.rungs final.top
  obtain ⟨actions, ran⟩ :=
    runs_then ⟨head,rewound⟩ (runs_then ⟨first,walked⟩ (runs_then ⟨body,copied⟩ ⟨tail,returned⟩))
  refine ⟨output,actions,ran,atAnchor,?_,?_⟩
  · intro i hi
    rw [same, final.dest i hi]
    by_cases inside : i < digits.length <;> simp [inside]
  · intro p safe
    rw [same, frame p safe, preserved]

end Grade4.InkExpr
