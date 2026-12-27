import InkExprDepositProof

/-! Recover the digits actually written by a horizontal addition or subtraction. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (stampAt_runs scanEast_runs scanWest_runs forDigits_indexed_runs)

structure SumResult (board : Board limits) (x : Int) (digits : List Digit) (copied : Nat) : Prop where
  source : ∀ i ≤ digits.length, board.ink (x+(i : Int),19) = digits[i]?.map digitGlyph
  boundary : board.ink (x-1,19) = none
  progress : ∀ i ≤ digits.length, (board.ink (x+(i : Int),17)).isSome = decide (i < copied)
  dest : ∀ i ≤ digits.length, board.ink (x+(i : Int),2) =
    if i < copied then digits[i]?.map digitGlyph else none

theorem rewindSum_runs (board : Board limits) (x : Int) (digits : List Digit) (n : Nat)
    (within : n ≤ digits.length) (pos : board.pos = (x+(n : Int),20))
    (source : ∀ k ≤ digits.length, board.ink (x+(k : Int),19) = digits[k]?.map digitGlyph)
    (boundary : board.ink (x-1,19) = none) :
    ∃ output actions, Runs (scan beforeSum west) board (output,true) actions ∧
      output.pos = (x,20) ∧ output.ink = board.ink := by
  refine scanWest_runs board (x+(n : Int)) 20 x beforeSum pos (by omega) ?_
  intro u lo hi
  simp only []
  by_cases first : u = x
  · subst u
    simpa [Int.sub_eq_add_neg] using boundary
  · let k := (u-x-1).toNat
    have atPrevious : x+(k : Int) = u + -1 := by dsimp [k]; omega
    have inside : k < digits.length := by omega
    have passed : x < u := by omega
    simpa [atPrevious, List.getElem?_eq_getElem inside, passed] using congrArg Option.isSome (source k (by omega))

theorem ferrySum_runs (input : Board limits) (width token : Nat) (tokens : List Token)
    (digits : List Digit) (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token,20))
    (ready : SumResult input (anchor width token) digits 0) :
    ∃ output actions,
      Runs (InkReduction.forDigits sumPort ferrySumDigit) input (output,true) actions ∧
      output.pos = (anchor width token+(digits.length : Int),20) ∧
      SumResult output (anchor width token) digits digits.length ∧ Rail output width tokens ∧
      (∀ site : Site, (site.2 ≠ 17 ∧ site.2 ≠ 2) ∨ site.1 < anchor width token ∨
        anchor width token+(digits.length : Int) ≤ site.1 → output.ink site = input.ink site) := by
  let x := anchor width token
  let state (n : Nat) (board : Board limits) :=
    board.pos = (x+(n : Int),20) ∧ SumResult board x digits n ∧ Rail board width tokens ∧
    ∀ site : Site, (site.2 ≠ 17 ∧ site.2 ≠ 2) ∨ site.1 < x ∨
      x+(digits.length : Int) ≤ site.1 → board.ink site = input.ink site
  have seeDigit (n : Nat) (inside : n ≤ digits.length) (board : Board limits)
      (current : state n board) : sample board sumPort = digits[n]?.map digitGlyph := by
    simpa [sample, current.1, shift] using current.2.1.source n inside
  have one (n : Nat) (inside : n < digits.length) (board : Board limits)
      (current : state n board) :
      ∃ output actions, Runs (ferrySumDigit digits[n]) board (output,true) actions ∧
        state (n+1) output := by
    have blank : sample board copiedSum = none := by
      simpa [sample, current.1, shift] using current.2.1.progress n (by omega)
    obtain ⟨markActions, marked⟩ := stampAt_runs board copiedSum 1 blank
    let written := write board copiedSum (digitGlyph 1)
    have markInk (p : Site) :
        written.ink p = if p = (x+(n : Int),17) then some (digitGlyph 1) else board.ink p := by
      simp [written, write, current.1, shift]
    have markOff (p : Site) (safe : p.2 ≠ 17) : written.ink p = board.ink p := by
      rw [markInk, ite_eq_right (fun eq => safe (congrArg Prod.snd eq))]
    have sourceRow (k : Nat) (hk : k ≤ digits.length) :
        written.ink (x+(k : Int),19) = digits[k]?.map digitGlyph := by
      rw [markOff _ (by dsimp; omega)]
      exact current.2.1.source k hk
    have leftBoundary : written.ink (x-1,19) = none := by
      rw [markOff _ (by dsimp; omega)]
      exact current.2.1.boundary
    obtain ⟨atStart, backActions, rewound, atLeft, backInk⟩ :=
      rewindSum_runs written x digits n (by omega) current.1 sourceRow leftBoundary
    obtain ⟨atAnchor, downActions, descended, downInk, downPos⟩ :=
      InkDivide.walkBy_runs south 20 atStart
    have anchorPos : atAnchor.pos = (x,0) := by simp [downPos, atLeft, shift]
    have anchorRail : Rail atAnchor width tokens :=
      current.2.2.1.congr (fun u => by
        rw [downInk, backInk, markOff _ (by dsimp; omega)])
    have writtenPrefix (k : Nat) (hk : k ≤ n) :
        (atAnchor.ink (x+(k : Int),2)).isSome = decide (k < n) := by
      rw [downInk, backInk, markOff _ (by dsimp; omega), current.2.1.dest k (by omega)]
      by_cases before : k < n
      · simp [before, List.getElem?_eq_getElem (show k < digits.length by omega)]
      · simp [before]
    obtain ⟨atResult, putActions, placed, stayed, resultInk⟩ :=
      writeResult_runs atAnchor width token n tokens anchorRail within (by omega) digits[n]
        anchorPos writtenPrefix
    obtain ⟨above, upActions, climbed, upInk, upPos⟩ := InkDivide.walkBy_runs north 20 atResult
    have atSum : above.pos = (x,20) := by simp [upPos, stayed, shift, x]
    have combinedInk (p : Site) :
        above.ink p =
          if p = (x+(n : Int),2) then some (digitGlyph digits[n])
          else if p = (x+(n : Int),17) then some (digitGlyph 1) else board.ink p := by
      rw [upInk, resultInk, downInk, backInk, markInk]
    have progress (k : Nat) (hk : k ≤ digits.length) :
        (above.ink (x+(k : Int),17)).isSome = decide (k < n+1) := by
      rw [combinedInk]
      by_cases atMark : k = n
      · subst k
        simp
      · have other : (k : Int) ≠ (n : Int) := by omega
        have before : k < n+1 ↔ k < n := by omega
        simp [other, before, current.2.1.progress k hk]
    have copiedTrack (u : Int) (lo : x ≤ u) (hi : u ≤ x+((n+1 : Nat) : Int)) :
        (above.ink (u+copiedSum.val.1,20+copiedSum.val.2)).isSome =
          decide (u < x+((n+1 : Nat) : Int)) := by
      let k := (u-x).toNat
      have coordinate : x+(k : Int) = u := by dsimp [k]; omega
      have before : k < n+1 ↔ u < x+((n+1 : Nat) : Int) := by omega
      simpa [coordinate, before] using progress k (by omega)
    obtain ⟨output, last, scanned, next, same⟩ :=
      scanEast_runs above x 20 (x+((n+1 : Nat) : Int)) copiedSum atSum (by omega) copiedTrack
    have confined (p : Site) (safe : (p.2 ≠ 17 ∧ p.2 ≠ 2) ∨ p.1 < x ∨
        x+(digits.length : Int) ≤ p.1) : output.ink p = board.ink p := by
      have notDest : p ≠ (x+(n : Int),2) := by
        intro eq
        subst p
        dsimp at safe
        omega
      have notMark : p ≠ (x+(n : Int),17) := by
        intro eq
        subst p
        dsimp at safe
        omega
      rw [same, combinedInk, ite_eq_right notDest, ite_eq_right notMark]
    have effects (p : Site) (progressOff : p.2 ≠ 17) (destOff : p.2 ≠ 2) :
        output.ink p = board.ink p := confined p (Or.inl ⟨progressOff,destOff⟩)
    have newState : SumResult output x digits (n+1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [effects _ (by dsimp; omega) (by dsimp; omega)]
        exact current.2.1.source k hk
      · rw [effects _ (by dsimp; omega) (by dsimp; omega)]
        exact current.2.1.boundary
      · intro k hk
        rw [same]
        exact progress k hk
      · intro k hk
        rw [same, combinedInk]
        by_cases atMark : k = n
        · subst k
          simp [List.getElem?_eq_getElem inside]
        · have other : (k : Int) ≠ (n : Int) := by omega
          have before : k < n+1 ↔ k < n := by omega
          simp [other, before, current.2.1.dest k hk]
    obtain ⟨actions, ran⟩ := runs_then ⟨markActions,marked⟩
      (runs_then ⟨backActions,rewound⟩ (runs_then ⟨downActions,descended⟩
        (runs_then ⟨putActions,placed⟩ (runs_then ⟨upActions,climbed⟩ ⟨last,scanned⟩))))
    refine ⟨output,actions,ran, next, newState, current.2.2.1.congr (fun x =>
      effects (x,0) (by dsimp; omega) (by dsimp; omega)), ?_⟩
    intro p safe
    exact (confined p safe).trans (current.2.2.2 p safe)
  exact forDigits_indexed_runs sumPort ferrySumDigit digits state seeDigit one input
    ⟨by simpa [x] using cursor,ready,rail,fun _ _ => rfl⟩

theorem recoverSum_runs (input : Board limits) (width token : Nat) (tokens : List Token)
    (digits : List Digit) (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token+(digits.length : Int),20))
    (ready : SumResult input (anchor width token) digits 0) :
    ∃ output actions, Runs recoverSum input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ i ≤ digits.length, output.ink (anchor width token+(i : Int),2) = digits[i]?.map digitGlyph) ∧
      (∀ site : Site, (site.2 ≠ 17 ∧ site.2 ≠ 2) ∨ site.1 < anchor width token ∨
        anchor width token+(digits.length : Int) ≤ site.1 → output.ink site = input.ink site) := by
  obtain ⟨start, first, rewound, left, startInk⟩ :=
    rewindSum_runs input _ digits digits.length (by omega) cursor ready.source ready.boundary
  have firstRow : SumResult start (anchor width token) digits 0 := by
    exact ⟨by rw [startInk]; exact ready.source, by rw [startInk]; exact ready.boundary,
      by rw [startInk]; exact ready.progress, by rw [startInk]; exact ready.dest⟩
  obtain ⟨done, medial, recovered, right, result, _, frame⟩ :=
    ferrySum_runs start width token tokens digits (rail.congr (fun x => congrFun startInk (x,0)))
      within distance left firstRow
  obtain ⟨back, second, retreated, again, backInk⟩ :=
    rewindSum_runs done _ digits digits.length (by omega) right result.source result.boundary
  obtain ⟨output, last, descended, outputInk, outputPos⟩ := InkDivide.walkBy_runs south 20 back
  obtain ⟨actions, ran⟩ := runs_then ⟨first,rewound⟩ (runs_then ⟨medial,recovered⟩
    (runs_then ⟨second,retreated⟩ ⟨last,descended⟩))
  refine ⟨output,actions,ran,by simp [outputPos, again, shift],?_,?_⟩
  · intro i hi
    rw [outputInk, backInk, result.dest i hi]
    by_cases inside : i < digits.length
    · rw [ite_eq_left inside]
    · simp [inside]
  · intro site safe
    rw [outputInk, backInk, frame site safe, startInk]

end Grade4.InkExpr
