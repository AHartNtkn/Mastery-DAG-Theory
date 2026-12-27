import InkReductionSecondDivisor

/-! Route the original denominator to the second division's unread track. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs south)
open InkGcd (scan)

/-- The second dividend is copied from its most significant end to the west-facing track. -/
structure SecondDividendStage (board : Board limits) (top : Int) (digits : List Digit) (n : Nat) : Prop where
  cursor : board.pos = ((digits.length : Int)-1-(n : Int),top-5)
  original : BoundedDigitRow board 0 (top-5) digits
  guide : ∀ v, top-5 ≤ v → v ≤ top →
    (board.ink ((digits.length : Int)+3,v)).isSome = decide (v < top)
  ruler : SecondRuler board (3*(digits.length : Int)+11) top digits.length
  corridor : FirstCorridor board top digits.length
  progress : ∀ u, -1 ≤ u → u ≤ (digits.length : Int) →
    (board.ink (u,top-4)).isSome =
      decide ((digits.length : Int)-1-(n : Int) < u ∧ u < (digits.length : Int))
  unread : ∀ i ≤ digits.length,
    board.ink (4*(digits.length : Int)+14-(i : Int),top) =
      (digits.reverse.take n)[i]?.map digitGlyph
  unreadGap : board.ink (4*(digits.length : Int)+15,top) = none

private theorem decide_congr (p q : Prop) [Decidable p] [Decidable q] (equiv : p ↔ q) :
    decide p = decide q := by
  by_cases test : p
  · rw [decide_eq_true test, decide_eq_true (equiv.mp test)]
  · rw [decide_eq_false test, decide_eq_false (fun yes => test (equiv.mpr yes))]

private theorem absent {v : Option (Glyph limits)} (missing : v.isSome = false) : v = none := by
  cases v <;> simp_all

/-- Only the original progress cells and the unread destination are written. -/
def SecondDividendWrites (top : Int) (width : Nat) (u v : Int) : Prop :=
  (v = top-4 ∧ 0 ≤ u ∧ u < (width : Int)) ∨
  (v = top ∧ 3*(width : Int)+15 ≤ u ∧ u ≤ 4*(width : Int)+14)

theorem denominatorDigit_runs (input : Board limits) (top : Int) (digits : List Digit) (n : Nat)
    (inside : n < digits.length) (state : SecondDividendStage input top digits n) :
    ∃ out actions, Runs (denominatorDigit (digits.reverse[n]'(by simpa using inside))) input (out,true) actions ∧
      SecondDividendStage out top digits (n+1) ∧
      (∀ u v, ¬ SecondDividendWrites top digits.length u v → out.ink (u,v) = input.ink (u,v)) := by
  let w := (digits.length : Int)
  let source := w-1-(n : Int)
  let seam := w+3
  let seam₂ := 3*w+11
  let right := 4*w+14
  let base := top-5
  let digit := digits.reverse[n]'(by simpa using inside)
  have sourcePos : input.pos = (source,base) := state.cursor
  have markBlank : sample input (offset 0 1) = none := by
    apply absent
    change (input.ink (shift input.pos (0,1))).isSome = _
    rw [sourcePos,show shift (source,base) (0,1) = (source,top-4) by dsimp [base]; simp [shift] <;> omega,
      state.progress _ (by dsimp [source,w]; omega) (by dsimp [source]; omega)]
    simp [source,w]
  let marked := write input (offset 0 1) (digitGlyph 1)
  have markEffect (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,top-4) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,sourcePos,shift,base,show top-5+1=top-4 by omega]
  have awayMark (u v : Int) (off : v ≠ top-4) : marked.ink (u,v) = input.ink (u,v) := by
    rw [markEffect,ite_eq_right (fun h => off (congrArg Prod.snd h))]
  obtain ⟨edge,a,scanned,edgePos,edgeInk⟩ :=
    scanEast_runs marked source base (w-1) (offset 1 0) sourcePos (by dsimp [source]; omega)
      (fun u lo hi => by
        change (marked.ink (u+1,base+0)).isSome = _
        rw [Int.add_zero,awayMark _ _ (by dsimp [base]; omega)]
        by_cases last : u = w-1
        · have atPast : u+1=w := by omega
          rw [atPast,show input.ink (w,base)=none by simpa [w,base] using state.original.after]
          simp [last]
        · let i := (u+1).toNat
          have addr : u+1=(i : Int) := by dsimp [i,source,w] at *; omega
          have within : i < digits.length := by dsimp [i,source,w] at *; omega
          rw [addr,show input.ink ((i : Int),base) = _ from by simpa using state.original.cell i (by omega),
            List.getElem?_eq_getElem within]
          simp [show u < w-1 by omega])
  obtain ⟨rail,b,walked,railInk,railPos⟩ := walkBy_runs east 4 edge
  have railAt : rail.pos = (seam,base) := by simp [railPos,edgePos,shift,seam] <;> omega
  have railStable := railInk.trans edgeInk
  obtain ⟨high,c,risen,highPos,highInk⟩ := ascendGuide_runs rail seam base top (by dsimp [base]; omega)
    railAt (fun v lo hi => by
      rw [railStable,markEffect,ite_eq_right (by
        intro h
        have := congrArg Prod.fst h
        simp at this
        dsimp [seam,source] at this
        omega)]
      exact state.guide v lo hi)
  have topStable := highInk.trans railStable
  have firstWay := state.corridor.congr (fun u v h => by rw [topStable,awayMark _ _ (by omega)])
  obtain ⟨middle,d₁,across,middlePos,middleInk⟩ :=
    crossFirstStage_runs high top digits.length highPos firstWay
  have upperRuler : SecondRuler middle seam₂ top digits.length := by
    intro u lo hi
    rw [middleInk,topStable,awayMark _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨stage,d,entered,stagePos,stageInk⟩ :=
    toSecondStage_runs middle seam₂ top digits.length middlePos upperRuler
  have atHead : stage.pos = (right+2,top) := by rw [stagePos]; congr 1; dsimp [right,seam₂,w]; omega
  have stageStable := stageInk.trans (middleInk.trans topStable)
  have tested (u : Int) (lo : right-(n : Int) ≤ u) (hi : u ≤ right+1) :
      (stage.ink (u,top)).isSome = decide (right-(n : Int) < u ∧ u ≤ right) := by
    rw [stageStable,awayMark _ _ (by omega)]
    by_cases rightGap : u = right+1
    · subst u
      change (input.ink (4*w+14+1,top)).isSome = _
      rw [show 4*w+14+1=4*w+15 by omega,state.unreadGap]
      simp [right] <;> omega
    · let j := (right-u).toNat
      have addr : u = right-(j : Int) := by dsimp [j]; omega
      have bounded : j ≤ digits.length := by dsimp [j,w] at *; omega
      rw [addr,show input.ink (right-(j : Int),top) = _ from state.unread j bounded,List.getElem?_take]
      by_cases present : j < n
      · rw [ite_eq_left present,List.getElem?_eq_getElem (by simpa using Nat.lt_trans present inside)]
        simp [show right-(n : Int) < right-(j : Int) by omega,show right-(j : Int) ≤ right by omega]
      · rw [ite_eq_right present]
        simp [show ¬ right-(n : Int) < right-(j : Int) by omega]
  obtain ⟨placed,e,wrote,placedPos,placedInk⟩ :=
    placeFerryDigit_runs stage right top n digit atHead tested
  have landInk (u v : Int) : placed.ink (u,v) =
      if (u,v) = (right-(n : Int),top) then some (digitGlyph digit) else marked.ink (u,v) := by
    rw [placedInk, stageStable]
  have offLanding (u v : Int) (off : v ≠ top) : placed.ink (u,v) = marked.ink (u,v) := by
    rw [landInk,ite_eq_right (fun h => off (congrArg Prod.snd h))]
  have returnRuler : SecondRuler placed seam₂ top digits.length := by
    intro u lo hi
    rw [offLanding _ _ (by omega),awayMark _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨back₂,f,returned,back₂Pos,back₂Ink⟩ :=
    fromSecondStage_runs placed seam₂ top digits.length
      (by rw [placedPos]; congr 1; dsimp [right,seam₂,w]; omega) returnRuler
  have corridorSafe (u v : Int) (h : v = top ∨ v = top+3)
      (outside : u < 3*w+15) : placed.ink (u,v) = input.ink (u,v) := by
    rw [landInk,ite_eq_right,awayMark _ _ (by omega)]
    intro hit
    have equal := congrArg Prod.fst hit
    change u=right-(n : Int) at equal
    dsimp [right,w] at *
    omega
  have firstBack : FirstCorridor back₂ top digits.length := by
    refine ⟨?_,?_⟩
    · intro u lo hi
      rw [back₂Ink,corridorSafe _ _ (Or.inr rfl) (by simp [w] at *; omega)]
      exact state.corridor.ruler u lo hi
    · intro u lo hi
      rw [back₂Ink,corridorSafe _ _ (Or.inl rfl) (by simp [w] at *; omega)]
      exact state.corridor.span u lo hi
  obtain ⟨back,f₁,acrossBack,backPos,backInk⟩ :=
    returnAcrossFirstStage_runs back₂ top digits.length (by omega) back₂Pos firstBack
  obtain ⟨low,g,lowered,lowInk,lowPos⟩ := walkBy_runs south 5 back
  obtain ⟨first,h,leftMoves,firstInk,firstPos⟩ := walkBy_runs west 4 low
  have lands : first.pos = (w-1,base) := by simp [firstPos,lowPos,backPos,shift,base] <;> omega
  have stable := firstInk.trans (lowInk.trans (backInk.trans back₂Ink))
  have marks (u : Int) (lo : -1 ≤ u) (hi : u ≤ w) :
      (placed.ink (u,top-4)).isSome = decide (source-1 < u ∧ u < w) := by
    rw [offLanding _ _ (by omega),markEffect]
    by_cases same : u = source
    · rw [ite_eq_left (by rw [same]),decide_eq_true (by dsimp [source] at same; omega)]
      rfl
    · rw [ite_eq_right (fun h => same (congrArg Prod.fst h)),state.progress u lo hi]
      exact decide_congr _ _ (by dsimp [source] at same ⊢; omega)
  obtain ⟨out,j,skipped,outPos,outInk⟩ :=
    scanWest_runs first (w-1) base (source-1) (offset 0 1) lands (by dsimp [source]; omega)
      (fun u lo hi => by
        change (first.ink (u+0,base+1)).isSome = _
        rw [Int.add_zero,show base+1=top-4 by dsimp [base]; omega,stable,
          marks u (by dsimp [source,w] at *; omega) (by omega)]
        exact decide_congr _ _ (by omega))
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 1) 1 markBlank)
    (runs_then ⟨a,scanned⟩ (runs_then ⟨b,walked⟩ (runs_then ⟨c,risen⟩
      (runs_then ⟨d₁,across⟩ (runs_then ⟨d,entered⟩ (runs_then ⟨e,wrote⟩
        (runs_then ⟨f,returned⟩ (runs_then ⟨f₁,acrossBack⟩ (runs_then ⟨g,lowered⟩
          (runs_then ⟨h,leftMoves⟩ ⟨j,skipped⟩))))))))))
  have allInk := outInk.trans stable
  refine ⟨out,actions,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [denominatorDigit,rightEnd,InkGcd.seq,append_assoc,append_stop,append,digit] using ran
  · simpa [source,base,show w-1-(n : Int)-1=w-1-((n+1 : Nat) : Int) by omega] using outPos
  · exact state.original.congr (fun u _ => by rw [allInk,offLanding _ _ (by omega),awayMark _ _ (by omega)])
  · intro v lo hi
    rw [allInk,landInk,ite_eq_right,markEffect,ite_eq_right]
    · exact state.guide v lo hi
    · intro h
      have := congrArg Prod.fst h
      simp at this
      dsimp [source] at this
      omega
    · intro h
      have := congrArg Prod.fst h
      simp at this
      dsimp [right,w] at this
      omega
  · intro u lo hi
    rw [allInk,offLanding _ _ (by omega),awayMark _ _ (by omega)]
    exact state.ruler u lo hi
  · exact firstBack.congr (fun u v _ => (congrFun allInk _).trans (congrFun back₂Ink _).symm)
  · intro u lo hi
    rw [allInk,marks u lo hi]
    exact decide_congr _ _ (by dsimp [source,w]; omega)
  · intro i within
    change out.ink (right-(i : Int),top) = _
    rw [allInk,landInk,List.getElem?_take]
    by_cases here : i = n
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by omega),List.getElem?_eq_getElem (by simpa using inside)]
      rfl
    · rw [ite_eq_right (by intro eq; have := congrArg Prod.fst eq; simp at this; omega),
        awayMark _ _ (by omega),show input.ink (right-(i : Int),top) = _ from state.unread i within,List.getElem?_take]
      by_cases prior : i < n
      · rw [ite_eq_left prior,ite_eq_left (by omega)]
      · rw [ite_eq_right prior,ite_eq_right (by omega)]
  · rw [allInk,landInk,ite_eq_right,awayMark _ _ (by omega)]
    · exact state.unreadGap
    · intro h
      have := congrArg Prod.fst h
      simp at this
      dsimp [right,w] at this
      omega

  · intro u v outside
    rw [allInk,landInk,ite_eq_right,markEffect,ite_eq_right]
    · intro h
      have ⟨hx,hy⟩ := Prod.mk.inj h
      exact outside (.inl ⟨hy,by dsimp [source,w] at hx; omega,by dsimp [source,w] at hx; omega⟩)
    · intro h
      have ⟨hx,hy⟩ := Prod.mk.inj h
      exact outside (.inr ⟨hy,by dsimp [right,w] at hx; omega,by dsimp [right,w] at hx; omega⟩)

/-- Copy the original denominator to the unread track to the right of both guides. -/
def stageSecondDividend : Code limits :=
  InkGcd.seq [walkBy south 5,walkBy west 4,forDigits (offset 0 0) denominatorDigit,
    scan (offset 1 1) east,walkBy east 4,scan (offset 0 0) north]

theorem stageSecondDividend_runs (input : Board limits) (top : Int) (digits : List Digit)
    (atSeam : input.pos = ((digits.length : Int)+3,top))
    (ready : SecondDividendStage {input with pos := ((digits.length : Int)-1,top-5)} top digits 0) :
    ∃ out actions, Runs stageSecondDividend input (out,true) actions ∧
      out.pos = ((digits.length : Int)+3,top) ∧
      SecondDividendStage {out with pos := (-1,top-5)} top digits digits.length ∧
      ∀ u v, ¬ SecondDividendWrites top digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let seam := w+3
  let base := top-5
  obtain ⟨low,a,lowered,lowInk,lowPos⟩ := walkBy_runs south 5 input
  obtain ⟨first,b,crossed,firstInk,firstPos⟩ := walkBy_runs west 4 low
  have atFirst : first.pos = (w-1,base) := by
    simp [firstPos,lowPos,atSeam,shift,w,base] <;> omega
  have initialInk := firstInk.trans lowInk
  have repositioned : { input with pos := (w-1,base) } = first :=
    (Board.mk.injEq ..).mpr ⟨initialInk.symm,atFirst.symm⟩
  have initial : SecondDividendStage first top digits 0 := repositioned ▸ ready
  let invariant (n : Nat) (board : Board limits) :=
    SecondDividendStage board top digits n ∧
      ∀ u v, ¬ SecondDividendWrites top digits.length u v → board.ink (u,v) = input.ink (u,v)
  have visible (i : Nat) (_ : i ≤ digits.reverse.length) (board : Board limits)
      (state : invariant i board) :
      sample board (offset 0 0) = digits.reverse[i]?.map digitGlyph := by
    simpa [sample,shift,state.1.cursor] using state.1.original.reverseCell i
  have step (i : Nat) (inside : i < digits.reverse.length) (board : Board limits)
      (state : invariant i board) :
      ∃ out actions, Runs (denominatorDigit digits.reverse[i]) board (out,true) actions ∧
        invariant (i+1) out := by
    obtain ⟨out,actions,ran,next,frame⟩ := denominatorDigit_runs board top digits i
      (by simpa using inside) state.1
    exact ⟨out,actions,ran,next,fun u v h => (frame u v h).trans (state.2 u v h)⟩
  obtain ⟨last,c,copied,finished⟩ := forDigits_indexed_runs (offset 0 0) (denominatorDigit)
    digits.reverse invariant visible step first ⟨initial,fun u v _ => congrFun initialInk _⟩
  have atLast : last.pos = (-1,base) := by
    rw [finished.1.cursor]
    simp [base] <;> omega
  obtain ⟨right,d,rewound,rightPos,rightInk⟩ :=
    scanEast_runs last (-1) base (w-1) (offset 1 1) atLast (by dsimp [w]; omega)
      (fun u lo hi => by
        change (last.ink (u+1,base+1)).isSome = _
        rw [show base+1=top-4 by dsimp [base]; omega,finished.1.progress _ (by omega) (by omega)]
        exact decide_congr _ _ (by simp [w]; omega))
  obtain ⟨rail,e,moved,railInk,railPos⟩ := walkBy_runs east 4 right
  have atRail : rail.pos = (seam,base) := by simp [railPos,rightPos,shift,seam] <;> omega
  have stable := railInk.trans rightInk
  obtain ⟨out,f,risen,outPos,outInk⟩ :=
    ascendGuide_runs rail seam base top (by dsimp [base]; omega) atRail
      (fun v lo hi => by rw [stable]; exact finished.1.guide v lo hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,lowered⟩ (runs_then ⟨b,crossed⟩
    (runs_then ⟨c,copied⟩ (runs_then ⟨d,rewound⟩ (runs_then ⟨e,moved⟩ ⟨f,risen⟩))))
  have finalInk := outInk.trans stable
  have same : {out with pos := (-1,base)} = last :=
    (Board.mk.injEq ..).mpr ⟨finalInk,atLast.symm⟩
  refine ⟨out,actions,ran,outPos,?_,?_⟩
  · rw [show {out with pos := (-1,top-5)} = last from same]
    simpa using finished.1
  · intro u v h
    rw [finalInk]
    exact finished.2 u v h


end Grade4.InkReduction
