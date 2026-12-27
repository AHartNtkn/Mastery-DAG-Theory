import InkReductionSecondStage

/-! Copy the recovered GCD into the first quotient's divisor row. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs)
open InkGcd (scan)

private theorem decide_congr (p q : Prop) [Decidable p] [Decidable q] (equiv : p ↔ q) :
    decide p = decide q := by
  by_cases test : p
  · rw [decide_eq_true test, decide_eq_true (equiv.mp test)]
  · rw [decide_eq_false test, decide_eq_false (fun yes => test (equiv.mpr yes))]

/-- Digit copying spans two horizontally separated tracks on the top landing. -/
structure SecondDivisorStage (board : Board limits) (y : Int) (digits : List Digit) (n : Nat) : Prop where
  cursor : board.pos = (2+(n : Int),y)
  gcd : ∀ i ≤ digits.length, board.ink (2+(i : Int),y) = digits[i]?.map digitGlyph
  gap : board.ink (1,y) = none
  ruler : SecondRuler board (3*(digits.length : Int)+11) y digits.length
  corridor : FirstCorridor board y digits.length
  progress : ∀ u, 2 ≤ u → u ≤ (digits.length : Int)+2 →
    (board.ink (u,y-1)).isSome = decide (u < 2+(n : Int))
  progressGap : board.ink (1,y-1) = none
  divisor : ∀ i ≤ digits.length,
    board.ink (4*(digits.length : Int)+16+(i : Int),y-2) = (digits.take n)[i]?.map digitGlyph
  divisorGap : board.ink (4*(digits.length : Int)+15,y-2) = none

private theorem absent {v : Option (Glyph limits)} (missing : v.isSome = false) : v = none := by
  cases v <;> simp_all

private theorem sourceOccupied {board : Board limits} {y : Int} {digits : List Digit}
    {n : Nat} (ready : SecondDivisorStage board y digits n)
    (u : Int) (lo : 1 ≤ u) (hi : u ≤ (digits.length : Int)+2) :
    (board.ink (u,y)).isSome = decide (2 ≤ u ∧ u ≤ (digits.length : Int)+1) := by
  by_cases before : u = 1
  · subst u
    simp [ready.gap]
  · let i := (u-2).toNat
    have addr : u = 2+(i : Int) := by dsimp [i]; omega
    rw [addr,ready.gcd i (by dsimp [i]; omega)]
    by_cases within : i < digits.length
    · rw [List.getElem?_eq_getElem within,decide_eq_true (by omega)]
      rfl
    · rw [List.getElem?_eq_none (by omega),decide_eq_false (by omega)]
      rfl

/-- Fresh cells in the first divisor placement, including the return marks. -/
def SecondDivisorWrites (y : Int) (width : Nat) (u v : Int) : Prop :=
  (v = y-1 ∧ 2 ≤ u ∧ u ≤ (width : Int)+1) ∨
  (v = y-2 ∧ 4*(width : Int)+16 ≤ u ∧ u < 5*(width : Int)+16)

/-- One observed GCD digit is copied to the first division's divisor, and the
cursor is returned to the next unread GCD digit. -/
theorem secondDivisorDigit_runs (input : Board limits) (y : Int) (digits : List Digit) (n : Nat)
    (inside : n < digits.length) (state : SecondDivisorStage input y digits n) :
    ∃ out actions, Runs (secondDivisorDigit digits[n]) input (out,true) actions ∧
      SecondDivisorStage out y digits (n+1) ∧
      ∀ u v, ¬ SecondDivisorWrites y digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let seam := w+3
  let seam₂ := 3*w+11
  let head := 4*w+16
  let source := 2+(n : Int)
  let target := head+(n : Int)
  have sourcePos : input.pos = (source,y) := state.cursor
  have markBlank : sample input (offset 0 (-1)) = none := by
    apply absent
    change (input.ink (shift input.pos (0,-1))).isSome = _
    rw [sourcePos,show shift (source,y) (0,-1) = (source,y-1) by simp [shift,Int.sub_eq_add_neg],
      state.progress _ (by dsimp [source]; omega) (by dsimp [source,w]; omega)]
    simp [source]
  let marked := write input (offset 0 (-1)) (digitGlyph 1)
  have writtenMark (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,y-1) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,sourcePos,shift,Int.sub_eq_add_neg]
  have awaySource (u v : Int) (off : v ≠ y-1) : marked.ink (u,v) = input.ink (u,v) := by
    rw [writtenMark,ite_eq_right (fun h => off (congrArg Prod.snd h))]
  obtain ⟨edge,a,toEdge,edgePos,edgeInk⟩ := scanEast_runs marked source y (w+1) (offset 1 0)
    sourcePos (by dsimp [w,source]; omega) (fun u lo hi => by
      change (marked.ink (u+1,y+0)).isSome = _
      rw [Int.add_zero,awaySource _ _ (by omega),sourceOccupied state _ (by dsimp [source] at lo; omega) (by omega)]
      exact decide_congr _ _ (by dsimp [source] at lo; omega))
  obtain ⟨near,b,crossed,nearInk,nearPos⟩ := walkBy_runs east 2 edge
  have atSeam : near.pos = (seam,y) := by simp [nearPos,edgePos,shift,seam] <;> omega
  have runsInk := nearInk.trans edgeInk
  have firstWay := state.corridor.congr (fun u v h => by rw [runsInk,awaySource _ _ (by omega)])
  obtain ⟨middle,b₂,across,middlePos,middleInk⟩ :=
    crossFirstStage_runs near y digits.length atSeam firstWay
  have stageRuler : SecondRuler middle seam₂ y digits.length := by
    intro u lo hi
    rw [middleInk,runsInk,awaySource _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨stage,c,entered,stagePos,stageInk⟩ :=
    toSecondStage_runs middle seam₂ y digits.length middlePos stageRuler
  have atHead : stage.pos = (head,y) := by simp [stagePos,seam₂,head,w] <;> omega
  have stageStable := stageInk.trans (middleInk.trans runsInk)
  have divisorMark (u : Int) (lo : head ≤ u) (hi : u ≤ head+w) :
      (marked.ink (u,y-2)).isSome = decide (u < target) := by
    let j := (u-head).toNat
    have addr : u = head+(j : Int) := by dsimp [j]; omega
    have bound : j ≤ digits.length := by dsimp [j,w] at *; omega
    rw [awaySource _ _ (by omega),addr,show input.ink (head+(j : Int),y-2) = _ from state.divisor j bound,
      List.getElem?_take]
    by_cases earlier : j < n
    · rw [ite_eq_left earlier, List.getElem?_eq_getElem (by omega)]
      simp [show head+(j : Int) < target by dsimp [target]; omega]
    · rw [ite_eq_right earlier]
      simp [show ¬ head+(j : Int) < target by dsimp [target]; omega]
  obtain ⟨empty,d,located,emptyPos,emptyInk⟩ :=
    scanEast_runs stage head y target (offset 0 (-2)) atHead (by dsimp [target]; omega)
      (fun u lo hi => by
        change (stage.ink (u+0,y+(-2))).isSome = _
        rw [Int.add_zero,show y+(-2)=y-2 by omega,stageStable]
        exact divisorMark u lo (by dsimp [target,w] at *; omega))
  have destinationBlank : sample empty (offset 0 (-2)) = none := by
    apply absent
    change (empty.ink (shift empty.pos (0,-2))).isSome = _
    rw [emptyPos,show shift (target,y) (0,-2) = (target,y-2) by simp [shift,Int.sub_eq_add_neg],
      emptyInk,stageStable,divisorMark _ (by dsimp [target]; omega) (by dsimp [target,w]; omega)]
    simp
  let placed := write empty (offset 0 (-2)) (digitGlyph digits[n])
  have placedInk (u v : Int) : placed.ink (u,v) =
      if (u,v) = (target,y-2) then some (digitGlyph digits[n]) else marked.ink (u,v) := by
    simp [placed,write,emptyPos,shift,Int.sub_eq_add_neg,emptyInk,stageStable]
  have awayTarget (u v : Int) (off : v ≠ y-2) :
      placed.ink (u,v) = marked.ink (u,v) := by rw [placedInk,ite_eq_right (fun h => off (congrArg Prod.snd h))]
  obtain ⟨start,e,rewound,startPos,startInk⟩ := scanWest_runs placed target y head (offset (-1) (-2))
    emptyPos (by dsimp [target]; omega) (fun u lo hi => by
      change (placed.ink (u+(-1),y+(-2))).isSome = _
      rw [show y+(-2)=y-2 by omega,placedInk,ite_eq_right (by
        intro h; have := congrArg Prod.fst h; simp at this; omega)]
      by_cases stop : u = head
      · subst u
        rw [awaySource _ _ (by omega),show head+(-1)=4*w+15 by dsimp [head]; omega,state.divisorGap]
        simp
      · rw [divisorMark _ (by omega) (by dsimp [target,w] at *; omega)]
        simp [show u+(-1) < target by omega,show head < u by omega])
  have returnRuler : SecondRuler start seam₂ y digits.length := by
    intro u lo hi
    rw [startInk,awayTarget _ _ (by omega),awaySource _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨back₂,f,returned,back₂Pos,back₂Ink⟩ :=
    fromSecondStage_runs start seam₂ y digits.length
      (by rw [startPos]; congr 1; dsimp [head,seam₂,w]; omega) returnRuler
  have firstBack := state.corridor.congr (fun u v h => by
    rw [back₂Ink,startInk,awayTarget _ _ (by omega),awaySource _ _ (by omega)])
  obtain ⟨back,f₂,crossedBack,backPos,backInk⟩ :=
    returnAcrossFirstStage_runs back₂ y digits.length (by omega) back₂Pos firstBack
  obtain ⟨startRow,g,moved,startRowInk,startRowPos⟩ := walkBy_runs west 2 back
  have atRight : startRow.pos = (w+1,y) := by simp [startRowPos,backPos,shift] <;> omega
  have toPlaced := startRowInk.trans (backInk.trans (back₂Ink.trans startInk))
  obtain ⟨first,h,scanned,firstPos,firstInk⟩ :=
    scanWest_runs startRow (w+1) y 2 (offset (-1) 0) atRight (by dsimp [w]; omega)
      (fun u lo hi => by
        change (startRow.ink (u+(-1),y+0)).isSome = _
        rw [Int.add_zero,toPlaced,awayTarget _ _ (by omega),awaySource _ _ (by omega),
          sourceOccupied state _ (by omega) (by omega)]
        exact decide_congr _ _ (by omega))
  have firstStable := firstInk.trans toPlaced
  have longerMarks (u : Int) (lo : 2 ≤ u) (hi : u ≤ w+2) :
      (placed.ink (u,y-1)).isSome = decide (u < 2+((n+1 : Nat) : Int)) := by
    rw [awayTarget _ _ (by omega),writtenMark]
    by_cases here : u = source
    · rw [ite_eq_left (by rw [here]),decide_eq_true (by dsimp [source] at here; omega)]
      rfl
    · rw [ite_eq_right (fun h => here (congrArg Prod.fst h)),state.progress u lo hi]
      exact decide_congr _ _ (by dsimp [source] at here; omega)
  obtain ⟨out,j,skipped,outPos,outInk⟩ :=
    scanEast_runs first 2 y (source+1) (offset 0 (-1)) firstPos (by dsimp [source]; omega)
      (fun u lo hi => by
        change (first.ink (u+0,y-1)).isSome = _
        rw [Int.add_zero,firstStable,longerMarks u lo (by dsimp [source,w] at *; omega)]
        exact decide_congr _ _ (by dsimp [source]; omega))
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 (-1)) 1 markBlank)
    (runs_then ⟨a,toEdge⟩ (runs_then ⟨b,crossed⟩ (runs_then ⟨b₂,across⟩ (runs_then ⟨c,entered⟩
      (runs_then ⟨d,located⟩ (runs_then (stampAt_runs empty (offset 0 (-2)) _ destinationBlank)
        (runs_then ⟨e,rewound⟩ (runs_then ⟨f,returned⟩ (runs_then ⟨f₂,crossedBack⟩ (runs_then ⟨g,moved⟩
          (runs_then ⟨h,scanned⟩ ⟨j,skipped⟩)))))))))))
  have stable := outInk.trans firstStable
  refine ⟨out,actions,?_,⟨by simp [outPos,source,Int.add_assoc],?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [secondDivisorDigit,rightEnd,leftEnd,InkGcd.seq,append_assoc,append_stop,append] using ran
  · intro i within
    rw [stable,awayTarget _ _ (by omega),awaySource _ _ (by omega)]
    exact state.gcd i within
  · rw [stable,awayTarget _ _ (by omega),awaySource _ _ (by omega)]
    exact state.gap
  · intro u lo hi
    rw [stable,awayTarget _ _ (by omega),awaySource _ _ (by omega)]
    exact state.ruler u lo hi
  · exact state.corridor.congr (fun u v h => by
      rw [stable,awayTarget _ _ (by omega),awaySource _ _ (by omega)])
  · intro u lo hi
    rw [stable]
    exact longerMarks u lo hi
  · rw [stable,awayTarget _ _ (by omega),writtenMark,ite_eq_right (by
      intro eq
      have := congrArg Prod.fst eq
      simp at this
      dsimp [source] at this
      omega)]
    exact state.progressGap
  · intro i within
    change out.ink (head+(i : Int),y-2) = _
    rw [stable,placedInk,List.getElem?_take]
    by_cases here : i = n
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by omega),List.getElem?_eq_getElem inside]
      rfl
    · rw [ite_eq_right (by intro eq; have := congrArg Prod.fst eq; simp at this; dsimp [target] at this; omega),
        awaySource _ _ (by omega)]
      change input.ink (4*(digits.length : Int)+16+(i : Int),y-2) = _
      rw [state.divisor i within,List.getElem?_take]
      by_cases prior : i < n
      · rw [ite_eq_left prior,ite_eq_left (by omega)]
      · rw [ite_eq_right prior,ite_eq_right (by omega)]
  · rw [stable,placedInk,ite_eq_right (by intro h; have := congrArg Prod.fst h; simp at this; dsimp [target,head,w] at this; omega),
      awaySource _ _ (by omega)]
    exact state.divisorGap

  · intro u v outside
    rw [stable,placedInk,ite_eq_right, writtenMark, ite_eq_right]
    · intro here
      have ⟨hx,hy⟩ := Prod.mk.inj here
      exact outside (.inl ⟨hy,by dsimp [source,w] at hx; omega,by dsimp [source,w] at hx; omega⟩)
    · intro here
      have ⟨hx,hy⟩ := Prod.mk.inj here
      exact outside (.inr ⟨hy,by dsimp [target,head,w] at hx; omega,by dsimp [target,head,w] at hx; omega⟩)


/-- Start at the first seam and copy the GCD into the second divisor track. -/
def loadSecondDivisor : Code limits :=
  InkGcd.seq [walkBy west 2,leftEnd,forDigits (offset 0 0) secondDivisorDigit,
    scan (offset (-1) (-1)) west,rightEnd,walkBy east 2]

/-- Prepare the full second divisor track, returning to the first seam. -/
theorem loadSecondDivisor_runs (input : Board limits) (y : Int) (digits : List Digit)
    (positive : 0 < digits.length) (atSeam : input.pos = ((digits.length : Int)+3,y))
    (ready : SecondDivisorStage {input with pos := (2,y)} y digits 0) :
    ∃ out actions, Runs loadSecondDivisor input (out,true) actions ∧
      out.pos = ((digits.length : Int)+3,y) ∧
      SecondDivisorStage {out with pos := (2+(digits.length : Int),y)} y digits digits.length ∧
      ∀ u v, ¬ SecondDivisorWrites y digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  obtain ⟨edge,a,moved,edgeInk,edgePos⟩ := walkBy_runs west 2 input
  have atEdge : edge.pos = (w+1,y) := by simp [edgePos,atSeam,shift,w] <;> omega
  obtain ⟨first,b,scanned,firstPos,firstInk⟩ := scanWest_runs edge (w+1) y 2 (offset (-1) 0)
    atEdge (by dsimp [w]; omega) (fun u lo hi => by
      change (edge.ink (u+(-1),y+0)).isSome = _
      rw [Int.add_zero,edgeInk]
      have seen := sourceOccupied ready (u+(-1)) (by omega) (by omega)
      change (input.ink (u+(-1),y)).isSome = _ at seen
      rw [seen]
      exact decide_congr _ _ (by omega))
  have startInk := firstInk.trans edgeInk
  have initial : SecondDivisorStage first y digits 0 := by
    refine ⟨by simpa using firstPos,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i inside
      rw [startInk]
      exact ready.gcd i inside
    · rw [startInk]
      exact ready.gap
    · intro u lo hi
      rw [startInk]
      exact ready.ruler u lo hi
    · exact ready.corridor.congr (fun _ _ _ => congrFun startInk _)
    · intro u lo hi
      rw [startInk]
      exact ready.progress u lo hi
    · rw [startInk]
      exact ready.progressGap
    · intro i inside
      rw [startInk]
      exact ready.divisor i inside
    · rw [startInk]
      exact ready.divisorGap
  let invariant (i : Nat) (board : Board limits) :=
    SecondDivisorStage board y digits i ∧
      ∀ u v, ¬ SecondDivisorWrites y digits.length u v → board.ink (u,v) = input.ink (u,v)
  have visible (i : Nat) (inside : i ≤ digits.length) (board : Board limits)
      (state : invariant i board) :
      sample board (offset 0 0) = digits[i]?.map digitGlyph := by
    simpa [sample,shift,state.1.cursor] using state.1.gcd i inside
  have step (i : Nat) (inside : i < digits.length) (board : Board limits)
      (state : invariant i board) :
      ∃ out actions, Runs (secondDivisorDigit digits[i]) board (out,true) actions ∧ invariant (i+1) out := by
    obtain ⟨out,actions,ran,next,frame⟩ := secondDivisorDigit_runs board y digits i inside state.1
    exact ⟨out,actions,ran,next,fun u v h => (frame u v h).trans (state.2 u v h)⟩
  obtain ⟨last,c,copied,finished,frame⟩ := forDigits_indexed_runs (offset 0 0) secondDivisorDigit digits
    invariant visible step first ⟨initial,fun u v _ => congrFun startInk _⟩
  obtain ⟨left,d,rewound,leftPos,leftInk⟩ :=
    scanWest_runs last (2+w) y 2 (offset (-1) (-1)) finished.cursor (by dsimp [w]; omega)
      (fun u lo hi => by
        change (last.ink (u+(-1),y-1)).isSome = _
        by_cases stop : u = 2
        · subst u
          simpa using congrArg Option.isSome finished.progressGap
        · rw [finished.progress _ (by omega) (by omega)]
          simp [show u+(-1) < 2+(digits.length : Int) by dsimp [w] at hi; omega,show 2 < u by omega])
  obtain ⟨right,e,found,rightPos,rightInk⟩ := scanEast_runs left 2 y (w+1) (offset 1 0)
    leftPos (by dsimp [w]; omega) (fun u lo hi => by
      change (left.ink (u+1,y+0)).isSome = _
      rw [Int.add_zero,leftInk,sourceOccupied finished _ (by omega) (by omega)]
      exact decide_congr _ _ (by omega))
  obtain ⟨out,f,arrived,outInk,outPos⟩ := walkBy_runs east 2 right
  obtain ⟨actions,ran⟩ := runs_then ⟨a,moved⟩ (runs_then ⟨b,scanned⟩
    (runs_then ⟨c,copied⟩ (runs_then ⟨d,rewound⟩ (runs_then ⟨e,found⟩ ⟨f,arrived⟩))))
  have ink := outInk.trans (rightInk.trans leftInk)
  have same : {out with pos := (2+(digits.length : Int),y)} = last := by
    exact (Board.mk.injEq ..).mpr ⟨ink,finished.cursor.symm⟩
  exact ⟨out,actions,by simpa [loadSecondDivisor,rightEnd,leftEnd,InkGcd.seq,append_stop] using ran,by simp [outPos,rightPos,shift,w] <;> omega,
    by simpa [same] using finished,fun u v h => (congrFun ink _).trans (frame u v h)⟩

end Grade4.InkReduction
