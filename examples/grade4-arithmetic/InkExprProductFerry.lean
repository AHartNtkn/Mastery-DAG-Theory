import InkExprProductLoad
import InkExprDepositProof

/-! Return the high multiplication accumulator to the expression result row. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkMultiply
open InkReduction (forDigits_indexed_runs)

structure ProductResult (board : Board limits) (x : Int) (width : Nat)
    (digits : List Digit) (copied : Nat) : Prop where
  headers : ∀ i ≤ width, (board.ink (x,20+height i)).isSome = decide (i < width)
  bottom : board.ink (x,13) = none
  source : ∀ i ≤ digits.length,
    board.ink (x+2*(i : Int),20+height width-3) = digits[i]?.map digitGlyph
  boundary : board.ink (x-2,20+height width-3) = none
  progress : ∀ i ≤ digits.length,
    (board.ink (x+2*(i : Int),21+height width)).isSome = decide (i < copied)
  dest : ∀ i ≤ digits.length, board.ink (x+(i : Int),2) =
    if i < copied then digits[i]?.map digitGlyph else none

theorem ProductResult.congr {board output : Board limits} {x : Int} {width : Nat}
    {digits : List Digit} {copied : Nat} (h : ProductResult board x width digits copied)
    (same : output.ink = board.ink) : ProductResult output x width digits copied := by
  cases h
  constructor <;> simpa [same]

theorem rewindProduct_runs (board : Board limits) (x : Int) (width : Nat)
    (digits : List Digit) (n : Nat) (within : n ≤ digits.length)
    (pos : board.pos = (x+2*(n : Int),20+height width))
    (source : ∀ i ≤ digits.length,
      board.ink (x+2*(i : Int),20+height width-3) = digits[i]?.map digitGlyph)
    (boundary : board.ink (x-2,20+height width-3) = none) :
    ∃ output actions, Runs (strideScan beforeProduct west 2) board (output,true) actions ∧
      output.pos = (x,20+height width) ∧ output.ink = board.ink := by
  have line (i : Nat) (hi : i ≤ n) :
      (board.ink (x+2*(n : Int)-(2*i : Nat)+beforeProduct.val.1,
        20+height width+beforeProduct.val.2)).isSome = decide (i < n) := by
    by_cases inside : i < n
    · let j := n-1-i
      have coordinate : x+2*(n : Int)-(2*i : Nat)+beforeProduct.val.1 = x+2*(j : Int) := by
        dsimp [j]
        push_cast
        omega
      have digit : j < digits.length := by dsimp [j]; omega
      rw [coordinate]
      simpa [Int.sub_eq_add_neg, inside, List.getElem?_eq_getElem digit] using
        congrArg Option.isSome (source j (by omega))
    · have coordinate : x+2*(n : Int)-(2*i : Nat)+beforeProduct.val.1 = x-2 := by
        dsimp
        push_cast
        omega
      rw [coordinate]
      simpa [Int.sub_eq_add_neg, inside] using boundary
  obtain ⟨output, actions, ran, next, same⟩ :=
    strideWest_runs board (x+2*(n : Int)) (20+height width) beforeProduct 2 n pos line
  exact ⟨output,actions,ran,by simpa using next,same⟩

theorem ferryProduct_runs (input : Board limits) (width token : Nat) (tokens : List Token)
    (digits : List Digit) (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token,20+height width))
    (ready : ProductResult input (anchor width token) width digits 0) :
    ∃ output actions,
      Runs (InkReduction.forDigits productPort ferryProductDigit) input (output,true) actions ∧
      output.pos = (anchor width token+2*(digits.length : Int),20+height width) ∧
      ProductResult output (anchor width token) width digits digits.length ∧
      (∀ p : Site, (p.2 ≠ 21+height width ∧ p.2 ≠ 2) ∨ p.1 < anchor width token ∨
        anchor width token+2*(digits.length : Int) ≤ p.1 → output.ink p = input.ink p) := by
  let x := anchor width token
  let high := 20+height width
  let state (n : Nat) (board : Board limits) :=
    board.pos = (x+2*(n : Int),high) ∧ ProductResult board x width digits n ∧
    ∀ p : Site, (p.2 ≠ 21+height width ∧ p.2 ≠ 2) ∨ p.1 < x ∨
      x+2*(digits.length : Int) ≤ p.1 → board.ink p = input.ink p
  have see (n : Nat) (inside : n ≤ digits.length) (board : Board limits)
      (current : state n board) : sample board productPort = digits[n]?.map digitGlyph := by
    simpa [sample, current.1, shift, high, Int.sub_eq_add_neg] using current.2.1.source n inside
  have one (n : Nat) (inside : n < digits.length) (board : Board limits)
      (current : state n board) :
      ∃ output actions, Runs (ferryProductDigit digits[n]) board (output,true) actions ∧
        state (n+1) output := by
    let mark := (x+2*(n : Int),21+height width)
    have address : shift board.pos copiedProduct.val = mark := by
      simp [current.1, shift, mark, high]
      omega
    have fresh : board.ink mark = none := by
      simpa [mark] using current.2.1.progress n (by omega)
    obtain ⟨written, stamps, marked, stillPos, markInk⟩ :=
      writeLocal_runs board copiedProduct 1 mark address fresh
    have markOff (p : Site) (safe : p.2 ≠ mark.2) : written.ink p = board.ink p := by
      rw [markInk, ite_eq_right (fun eq => safe (congrArg Prod.snd eq))]
    have productSource (i : Nat) (hi : i ≤ digits.length) :
        written.ink (x+2*(i : Int),20+height width-3) = digits[i]?.map digitGlyph := by
      rw [markOff _ (by dsimp [mark]; omega)]
      exact current.2.1.source i hi
    obtain ⟨left, west, rewound, atLeft, westInk⟩ :=
      rewindProduct_runs written x width digits n (by omega) (stillPos.trans current.1)
        productSource ((markOff _ (by dsimp [mark]; omega)).trans current.2.1.boundary)
    obtain ⟨atToken, down, descended, anchorPos, downInk⟩ :=
      backFromProduct_runs left x width atLeft (fun i hi => by
        rw [westInk, markOff _ (by dsimp [mark, height]; omega)]
        simpa [hi] using current.2.1.headers i (by omega))
      (by rw [westInk, markOff _ (by dsimp [mark, height]; omega)]; exact current.2.1.bottom)
    have anchorRail : Rail atToken width tokens := rail.congr (fun u => by
      rw [downInk, westInk, markOff _ (by dsimp [mark, height]; omega)]
      exact current.2.2 (u,0) (Or.inl ⟨by dsimp [height]; omega, by dsimp; omega⟩))
    have destPrefix (i : Nat) (hi : i ≤ n) :
        (atToken.ink (x+(i : Int),2)).isSome = decide (i < n) := by
      rw [downInk, westInk, markOff _ (by dsimp [mark,height]; omega), current.2.1.dest i (by omega)]
      by_cases before : i < n
      · simp [before, List.getElem?_eq_getElem (show i < digits.length by omega)]
      · simp [before]
    obtain ⟨withDigit, put, placed, stayed, digitInk⟩ :=
      writeResult_runs atToken width token n tokens anchorRail within (by omega) digits[n]
        anchorPos destPrefix
    have combined (p : Site) :
        withDigit.ink p = if p = (x+(n : Int),2) then some (digitGlyph digits[n])
          else if p = mark then some (digitGlyph 1) else board.ink p := by
      rw [digitInk, downInk, westInk, markInk]
    have safeRows (p : Site) (safe : p.2 ≠ 21+height width ∧ p.2 ≠ 2) :
        withDigit.ink p = board.ink p := by
      rw [combined, ite_eq_right (fun eq => safe.2 (congrArg Prod.snd eq)),
        ite_eq_right (fun eq => safe.1 (congrArg Prod.snd eq))]
    obtain ⟨top, up, returned, atTop, topInk⟩ :=
      toProduct_runs withDigit x width stayed (fun i hi => by
        rw [safeRows _ (by dsimp [height]; omega)]
        exact current.2.1.headers i hi)
    have progressed (i : Nat) (hi : i ≤ digits.length) :
        (top.ink (x+2*(i : Int),21+height width)).isSome = decide (i < n+1) := by
      rw [topInk, combined, ite_eq_right (by intro eq; have bad := congrArg Prod.snd eq; dsimp [height] at bad; omega)]
      by_cases atNew : i = n
      · subst i
        simp [mark]
      · have before : i < n+1 ↔ i < n := by omega
        have atOther : (x+2*(i : Int),21+height width) ≠ mark := by
          intro eq
          have bad := congrArg Prod.fst eq
          dsimp [mark] at bad
          omega
        simp [atOther, before, current.2.1.progress i hi]
    have progressTrack (i : Nat) (hi : i ≤ n+1) :
        (top.ink (x+(2*i : Nat)+copiedProduct.val.1,20+height width+copiedProduct.val.2)).isSome =
          decide (i < n+1) := by
      have level : 20+height width+copiedProduct.val.2 = 21+height width := by dsimp; omega
      simpa [level] using progressed i (by omega)
    obtain ⟨output, east, advanced, position, same⟩ :=
      strideEast_runs top x (20+height width) copiedProduct 2 (n+1) atTop progressTrack
    have frame (p : Site) (safe : (p.2 ≠ 21+height width ∧ p.2 ≠ 2) ∨ p.1 < x ∨
        x+2*(digits.length : Int) ≤ p.1) : output.ink p = board.ink p := by
      have destOff : p ≠ (x+(n : Int),2) := by intro eq; subst p; dsimp at safe; omega
      have markOff : p ≠ mark := by intro eq; subst p; dsimp [mark] at safe; omega
      rw [same, topInk, combined, ite_eq_right destOff, ite_eq_right markOff]
    have keep (p : Site) (h : p.2 ≠ 21+height width ∧ p.2 ≠ 2) : output.ink p = board.ink p :=
      frame p (Or.inl h)
    have result : ProductResult output x width digits (n+1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [keep _ (by dsimp [height]; omega)]
        exact current.2.1.headers i hi
      · rw [keep _ (by dsimp [height]; omega)]
        exact current.2.1.bottom
      · intro i hi
        rw [keep _ (by dsimp [height]; omega)]
        exact current.2.1.source i hi
      · rw [keep _ (by dsimp [height]; omega)]
        exact current.2.1.boundary
      · intro i hi
        rw [same]
        exact progressed i hi
      · intro i hi
        rw [same, topInk, combined]
        by_cases equal : i = n
        · subst i
          simp [List.getElem?_eq_getElem inside]
        · have distinct : (i : Int) ≠ (n : Int) := by omega
          have before : i < n+1 ↔ i < n := by omega
          have atOther : (x+(i : Int),2) ≠ mark := by
            intro eq
            have bad := congrArg Prod.snd eq
            dsimp [mark,height] at bad
            omega
          simp [distinct, atOther, before, current.2.1.dest i hi]
    obtain ⟨actions, ran⟩ := runs_then ⟨stamps,marked⟩ (runs_then ⟨west,rewound⟩
      (runs_then ⟨down,descended⟩ (runs_then ⟨put,placed⟩ (runs_then ⟨up,returned⟩ ⟨east,advanced⟩))))
    exact ⟨output,actions,ran,by simpa [high] using position,result,
      fun p safe => (frame p safe).trans (current.2.2 p safe)⟩
  exact forDigits_indexed_runs productPort ferryProductDigit digits state see one input
    ⟨by simpa [x,high] using cursor,ready,fun _ _ => rfl⟩

theorem recoverProduct_runs (input : Board limits) (width token : Nat) (tokens : List Token)
    (digits : List Digit) (rail : Rail input width tokens) (within : token < tokens.length)
    (distance : (digits.length : Int) < pitch width)
    (cursor : input.pos = (anchor width token+2*(digits.length : Int),20+height width))
    (ready : ProductResult input (anchor width token) width digits 0) :
    ∃ output actions, Runs recoverProduct input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ (i : Nat), i ≤ digits.length →
        output.ink (anchor width token+(i : Int),2) = digits[i]?.map digitGlyph) ∧
      (∀ p : Site, (p.2 ≠ 21+height width ∧ p.2 ≠ 2) ∨ p.1 < anchor width token ∨
        anchor width token+2*(digits.length : Int) ≤ p.1 → output.ink p = input.ink p) := by
  obtain ⟨start, head, rewound, atStart, startInk⟩ :=
    rewindProduct_runs input _ width digits digits.length (by omega) cursor ready.source ready.boundary
  obtain ⟨endRow, middle, ferried, atEnd, recovered, frame⟩ :=
    ferryProduct_runs start width token tokens digits
      (rail.congr (fun x => congrFun startInk (x,0))) within distance atStart (ready.congr startInk)
  obtain ⟨again, medial, reset, againPos, againInk⟩ :=
    rewindProduct_runs endRow _ width digits digits.length (by omega) atEnd recovered.source recovered.boundary
  have state := recovered.congr againInk
  obtain ⟨output, tail, returned, atAnchor, same⟩ :=
    backFromProduct_runs again _ width againPos
      (fun i hi => by simpa [hi] using state.headers i (by omega)) state.bottom
  obtain ⟨actions, ran⟩ := runs_then ⟨head,rewound⟩ (runs_then ⟨middle,ferried⟩
    (runs_then ⟨medial,reset⟩ ⟨tail,returned⟩))
  refine ⟨output,actions,ran,atAnchor,?_,?_⟩
  · intro i hi
    rw [same, againInk, recovered.dest i hi]
    by_cases inside : i < digits.length <;> simp [inside]
  · intro p safe
    rw [same, againInk, frame p safe, startInk]

end Grade4.InkExpr
