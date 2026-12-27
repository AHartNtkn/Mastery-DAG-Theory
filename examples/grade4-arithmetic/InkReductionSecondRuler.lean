import InkReductionSave

/-! Counting workspace width by marking one cell for each operand digit. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs)
open InkGcd (scan)

private theorem decide_congr (p q : Prop) [Decidable p] [Decidable q] (equiv : p ↔ q) :
    decide p = decide q := by
  by_cases test : p
  · rw [decide_eq_true test, decide_eq_true (equiv.mp test)]
  · rw [decide_eq_false test, decide_eq_false (fun yes => test (equiv.mpr yes))]

private theorem absent {bound : Limits} {v : Option (Glyph bound)}
    (missing : v.isSome = false) : v = none := by cases v <;> simp_all

/-- The operand, the progress row, and the measured staging width. -/
structure SecondRulerState (board : Board limits) (y right width : Int) (count : Nat) : Prop where
  cursor : board.pos = (right-(count : Int),y)
  source : ∀ u, right-width ≤ u → u ≤ right+1 →
    (board.ink (u,y)).isSome = decide (right-width < u ∧ u ≤ right)
  progress : ∀ u, right-width ≤ u → u ≤ right+1 →
    (board.ink (u,y+2)).isSome = decide (right-(count : Int) < u ∧ u ≤ right)
  ruler : ∀ u, right+3 ≤ u → u ≤ right+width+5 →
    (board.ink (u,y+3)).isSome = decide (right+4 ≤ u ∧ u < right+5+(count : Int))

/-- The progress and ruler cells addressed by the width sweep. -/
def SecondRulerWrites (y right width u v : Int) : Prop :=
  (v = y+2 ∧ right-width < u ∧ u ≤ right) ∨
  (v = y+3 ∧ right+5 ≤ u ∧ u < right+width+5)

/-- One counted digit advances the ruler and the progress row by one site. -/
theorem extendSecondRuler_runs (input : Board limits) (y r w : Int) (n : Nat)
    (inside : (n : Int) < w) (state : SecondRulerState input y r w n) :
    ∃ out actions, Runs extendSecondRuler input (out,true) actions ∧ SecondRulerState out y r w (n+1) ∧
      (∀ u v, ¬ SecondRulerWrites y r w u v → out.ink (u,v) = input.ink (u,v)) := by
  let source := r-(n : Int)
  let target := r+5+(n : Int)
  have sourcePos : input.pos = (source,y) := state.cursor
  have sourceBlank : sample input (offset 0 2) = none := by
    apply absent
    change (input.ink (shift input.pos (0,2))).isSome = _
    rw [sourcePos, show shift (source,y) (0,2) = (source,y+2) by simp [shift],
      state.progress _ (by dsimp [source]; omega) (by dsimp [source]; omega)]
    simp [source]
  let marked := write input (offset 0 2) (digitGlyph 1)
  have sourceWrite (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,y+2) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,sourcePos,shift]
  obtain ⟨edge,a,swept,edgePos,edgeInk⟩ := scanEast_runs marked source y (r) (offset 1 0)
    sourcePos (by dsimp [source]; omega) (fun u lo hi => by
      change (marked.ink (u+1,y+0)).isSome = _
      rw [Int.add_zero,sourceWrite,ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this <;> omega),
        state.source _ (by dsimp [source] at lo; omega) (by omega)]
      exact decide_congr _ _ (by dsimp [source] at lo; omega))
  obtain ⟨rulerStart,b,crossed,rulerInk,rulerPos⟩ := walkBy_runs east 5 edge
  have atStart : rulerStart.pos = (r+5,y) := by simp [rulerPos,edgePos,shift] <;> omega
  have rulerUnchanged := rulerInk.trans edgeInk
  obtain ⟨empty,c,counted,emptyPos,emptyInk⟩ :=
    scanEast_runs rulerStart (r+5) y target (offset 0 3) atStart (by dsimp [target]; omega)
      (fun u lo hi => by
        change (rulerStart.ink (u+0,y+3)).isSome = _
        rw [Int.add_zero,rulerUnchanged,sourceWrite,ite_eq_right (by
          intro h; have := congrArg Prod.snd h; simp at this <;> omega),
          state.ruler _ (by omega) (by dsimp [target] at hi; omega)]
        exact decide_congr _ _ (by dsimp [target]; omega))
  have targetBlank : sample empty (offset 0 3) = none := by
    apply absent
    change (empty.ink (shift empty.pos (0,3))).isSome = _
    rw [emptyPos,show shift (target,y) (0,3) = (target,y+3) by simp [shift],emptyInk,rulerUnchanged,
      sourceWrite,ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this <;> omega),
      state.ruler _ (by dsimp [target]; omega) (by dsimp [target]; omega)]
    simp [target]
  let written := write empty (offset 0 3) (digitGlyph 1)
  have writtenInk (u v : Int) : written.ink (u,v) =
      if (u,v) = (target,y+3) then some (digitGlyph 1) else marked.ink (u,v) := by
    simp [written,write,emptyPos,shift,emptyInk,rulerUnchanged]
  have longer (u : Int) (lo : r+3 ≤ u) (hi : u ≤ r+w+5) :
      (written.ink (u,y+3)).isSome = decide (r+4 ≤ u ∧ u < r+5+((n+1 : Nat) : Int)) := by
    rw [writtenInk]
    by_cases same : u = target
    · rw [ite_eq_left (by rw [same]),decide_eq_true (by dsimp [target] at same; omega)]
      rfl
    · rw [ite_eq_right (fun h => same (congrArg Prod.fst h)),sourceWrite,ite_eq_right (by
        intro h; have := congrArg Prod.snd h; simp at this <;> omega),state.ruler u lo hi]
      exact decide_congr _ _ (by dsimp [target] at same; omega)
  obtain ⟨rulerHead,d,reversed,returnedPos,returnedInk⟩ :=
    scanWest_runs written target y (r+4) (offset (-1) 3) emptyPos (by dsimp [target]; omega)
      (fun u lo hi => by
        change (written.ink (u+(-1),y+3)).isSome = _
        rw [longer _ (by omega) (by dsimp [target] at hi; omega)]
        exact decide_congr _ _ (by dsimp [target] at hi; omega))
  obtain ⟨last,e,wentBack,lastInk,lastPos⟩ := walkBy_runs west 5 rulerHead
  have atLast : last.pos = (r-1,y) := by simp [lastPos,returnedPos,shift] <;> omega
  have afterWrite := lastInk.trans returnedInk
  have extended (u : Int) (lo : r-w ≤ u) (hi : u ≤ r+1) :
      (written.ink (u,y+2)).isSome = decide (r-((n+1 : Nat) : Int) < u ∧ u ≤ r) := by
    rw [writtenInk,ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this <;> omega),sourceWrite]
    by_cases same : u = source
    · rw [ite_eq_left (by rw [same]),decide_eq_true (by dsimp [source] at same; omega)]
      rfl
    · rw [ite_eq_right (fun h => same (congrArg Prod.fst h)),state.progress u lo hi]
      exact decide_congr _ _ (by dsimp [source] at same; omega)
  obtain ⟨out,f,skipped,outPos,outInk⟩ :=
    scanWest_runs last (r-1) y (source-1) (offset 0 2) atLast (by dsimp [source]; omega)
      (fun u lo hi => by
        change (last.ink (u+0,y+2)).isSome = _
        rw [Int.add_zero,afterWrite,extended u (by dsimp [source] at lo; omega) (by omega)]
        exact decide_congr _ _ (by dsimp [source] at lo ⊢; omega))
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 2) 1 sourceBlank)
    (runs_then ⟨a,swept⟩ (runs_then ⟨b,crossed⟩ (runs_then ⟨c,counted⟩
      (runs_then (stampAt_runs empty (offset 0 3) 1 targetBlank)
        (runs_then ⟨d,reversed⟩ (runs_then ⟨e,wentBack⟩ ⟨f,skipped⟩))))))
  refine ⟨out,actions,?_,⟨by simpa [source,show r-(n : Int)-1=r-((n+1 : Nat) : Int) by omega] using outPos,?_,?_,?_⟩,?_⟩
  · simpa [extendSecondRuler,rightEnd,InkGcd.seq,append_assoc,append_stop,append] using ran
  · intro u lo hi
    rw [outInk,afterWrite,writtenInk,ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this <;> omega),
      sourceWrite,ite_eq_right (by intro h; have := congrArg Prod.snd h; simp at this <;> omega)]
    exact state.source u lo hi
  · intro u lo hi
    rw [outInk,afterWrite]
    exact extended u lo hi
  · intro u lo hi
    rw [outInk,afterWrite]
    exact longer u lo hi

  · intro u v outside
    rw [outInk,afterWrite,writtenInk,ite_eq_right,sourceWrite,ite_eq_right]
    · intro h
      have ⟨hx,hy⟩ := Prod.mk.inj h
      exact outside (.inl ⟨hy,by dsimp [source] at hx; omega,by dsimp [source] at hx; omega⟩)
    · intro h
      have ⟨hx,hy⟩ := Prod.mk.inj h
      exact outside (.inr ⟨hy,by dsimp [target] at hx; omega,by dsimp [target] at hx; omega⟩)


/-- Unlike the first seam, this seam has a guide token at ruler height. -/
def SecondRuler (board : Board limits) (seam y : Int) (width : Nat) : Prop :=
  ∀ u, seam-1 ≤ u → u ≤ seam+(width : Int)+1 →
    (board.ink (u,y+3)).isSome = decide (seam ≤ u ∧ u ≤ seam+(width : Int))

theorem measureSecondStage_runs (input : Board limits) (y r : Int) (width : Nat)
    (cursor : input.pos = (r+4,y))
    (source : ∀ u, r-(width : Int) ≤ u → u ≤ r+1 →
      (input.ink (u,y)).isSome = decide (r-(width : Int) < u ∧ u ≤ r))
    (progress : ∀ u, r-(width : Int) ≤ u → u ≤ r+1 → input.ink (u,y+2) = none)
    (emptyRuler : ∀ u, r+3 ≤ u → u ≤ r+(width : Int)+5 →
      (input.ink (u,y+3)).isSome = decide (u = r+4)) :
    ∃ out actions, Runs measureSecondStage input (out,true) actions ∧ out.pos = (r+4,y) ∧
      SecondRuler out (r+4) y width ∧
      ∀ u v, ¬ SecondRulerWrites y r width u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (width : Int)
  let invariant (n : Nat) (board : Board limits) :=
    SecondRulerState board y r w n ∧
      ∀ u v, ¬ SecondRulerWrites y r w u v → board.ink (u,v) = input.ink (u,v)
  obtain ⟨start,a,walked,startInk,startPos⟩ := walkBy_runs west 4 input
  have initial : invariant 0 start := by
    refine ⟨⟨?_,?_ ,?_ ,?_⟩,?_⟩
    · simp [startPos,cursor,shift]; omega
    · intro u lo hi
      rw [startInk]
      exact source u lo hi
    · intro u lo hi
      simp [startInk,progress u lo hi,show ¬ (r < u ∧ u ≤ r) by omega]
    · intro u lo hi
      rw [startInk,emptyRuler u lo hi]
      exact decide_congr _ _ (by omega)
    · intro u v _
      exact congrFun startInk (u,v)
  have advance (i : Nat) (inside : i < width) (board : Board limits) (ready : invariant i board) :
      sees board (.occupied (offset 0 0)) = true ∧
      ∃ out actions, Runs extendSecondRuler board (out,true) actions ∧ invariant (i+1) out := by
    have yes : sees board (.occupied (offset 0 0)) = true := by
      change (board.ink (shift board.pos (0,0))).isSome = true
      rw [ready.1.cursor,show shift (r-(i : Int),y) (0,0) = (r-(i : Int),y) by simp [shift],
        ready.1.source _ (by dsimp [w]; omega) (by omega)]
      exact decide_eq_true (by dsimp [w]; omega)
    obtain ⟨out,actions,ran,next,frame⟩ := extendSecondRuler_runs board y r w i (by dsimp [w]; omega) ready.1
    exact ⟨yes,out,actions,ran,next,fun u v h => (frame u v h).trans (ready.2 u v h)⟩
  have halt (board : Board limits) (ready : invariant width board) :
      sees board (.occupied (offset 0 0)) = false := by
    change (board.ink (shift board.pos (0,0))).isSome = false
    rw [show board.pos = (r-w,y) from ready.1.cursor,
      show shift (r-w,y) (0,0) = (r-w,y) by simp [shift]]
    rw [ready.1.source _ (by omega) (by dsimp [w]; omega)]
    exact decide_eq_false (by omega)
  obtain ⟨endScan,b,measured,finished⟩ := sweep_runs _ _ invariant width advance halt start initial
  have startRewind : endScan.pos = (r-w,y) := finished.1.cursor
  obtain ⟨right,c,scanned,rightPos,rightInk⟩ :=
    scanEast_runs endScan (r-w) y r (offset 1 2) startRewind (by dsimp [w]; omega)
      (fun u lo hi => by
        change (endScan.ink (u+1,y+2)).isSome = _
        rw [finished.1.progress _ (by omega) (by omega)]
        exact decide_congr _ _ (by omega))
  obtain ⟨out,d,returned,outInk,outPos⟩ := walkBy_runs east 4 right
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,measured⟩
    (runs_then ⟨c,scanned⟩ ⟨d,returned⟩))
  refine ⟨out,actions,ran,by simp [outPos,rightPos,shift],?_,?_⟩
  · intro u lo hi
    rw [outInk,rightInk,finished.1.ruler u (by omega) (by omega)]
    exact decide_congr _ _ (by omega)
  · intro u v h
    rw [outInk,rightInk]
    exact finished.2 u v h

theorem toSecondStage_runs (input : Board limits) (seam y : Int) (width : Nat)
    (cursor : input.pos = (seam,y)) (ruler : SecondRuler input seam y width) :
    ∃ out actions, Runs toStage input (out,true) actions ∧
      out.pos = (seam+(width : Int)+5,y) ∧ out.ink = input.ink := by
  obtain ⟨start,a,moved,inkA,posA⟩ := walkBy_runs east 1 input
  have startAt : start.pos = (seam+1,y) := by simp [posA,cursor,shift]
  obtain ⟨edge,b,scanned,atEdge,inkB⟩ :=
    scanEast_runs start (seam+1) y (seam+(width : Int)+1) (offset 0 3)
      startAt (by omega) (fun u lo hi => by
        change (start.ink (u+0,y+3)).isSome = _
        rw [Int.add_zero,inkA,ruler _ (by omega) hi]
        exact decide_congr _ _ (by omega))
  obtain ⟨out,c,walked,inkC,posC⟩ := walkBy_runs east 4 edge
  obtain ⟨actions,ran⟩ := runs_then ⟨a,moved⟩ (runs_then ⟨b,scanned⟩ ⟨c,walked⟩)
  exact ⟨out,actions,ran,by simp [posC,atEdge,shift] <;> omega,inkC.trans (inkB.trans inkA)⟩

theorem fromSecondStage_runs (input : Board limits) (seam y : Int) (width : Nat)
    (cursor : input.pos = (seam+(width : Int)+5,y)) (ruler : SecondRuler input seam y width) :
    ∃ out actions, Runs fromSecondStage input (out,true) actions ∧
      out.pos = (seam,y) ∧ out.ink = input.ink := by
  obtain ⟨start,a,moved,inkA,posA⟩ := walkBy_runs west 5 input
  have startAt : start.pos = (seam+(width : Int),y) := by simp [posA,cursor,shift] <;> omega
  obtain ⟨out,b,scanned,atEdge,inkB⟩ :=
    scanWest_runs start (seam+(width : Int)) y seam (offset (-1) 3)
      startAt (by omega) (fun u lo hi => by
        change (start.ink (u+(-1),y+3)).isSome = _
        rw [inkA,ruler _ (by omega) (by omega)]
        exact decide_congr _ _ (by omega))
  obtain ⟨actions,ran⟩ := runs_then ⟨a,moved⟩ ⟨b,scanned⟩
  refine ⟨out,actions,?_,atEdge,inkB.trans inkA⟩
  simpa [fromSecondStage,InkGcd.seq,append_stop] using ran

end Grade4.InkReduction
