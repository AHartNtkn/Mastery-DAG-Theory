import InkReductionStageProof
import InkReductionFerryProof

/-! Route the original numerator to the first division's unread track. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs south)
open InkGcd (scan)

/-- The first dividend is copied from its most significant end to the west-facing track. -/
structure DividendStage (board : Board limits) (top : Int) (digits : List Digit) (n : Nat) : Prop where
  cursor : board.pos = ((digits.length : Int)-1-(n : Int),top-7)
  original : BoundedDigitRow board 0 (top-7) digits
  guide : ∀ v, top-7 ≤ v → v ≤ top →
    (board.ink ((digits.length : Int)+3,v)).isSome = decide (v < top)
  ruler : StageRuler board ((digits.length : Int)+3) top digits.length
  progress : ∀ u, -1 ≤ u → u ≤ (digits.length : Int) →
    (board.ink (u,top-6)).isSome =
      decide ((digits.length : Int)-1-(n : Int) < u ∧ u < (digits.length : Int))
  unread : ∀ i ≤ digits.length,
    board.ink (2*(digits.length : Int)+6-(i : Int),top) =
      (digits.reverse.take n)[i]?.map digitGlyph
  unreadGap : board.ink (2*(digits.length : Int)+7,top) = none

private theorem decide_congr (p q : Prop) [Decidable p] [Decidable q] (equiv : p ↔ q) :
    decide p = decide q := by
  by_cases test : p
  · rw [decide_eq_true test, decide_eq_true (equiv.mp test)]
  · rw [decide_eq_false test, decide_eq_false (fun yes => test (equiv.mpr yes))]

private theorem absent {v : Option (Glyph limits)} (missing : v.isSome = false) : v = none := by
  cases v <;> simp_all

/-- Only the original progress cells and the unread destination are written. -/
def DividendWrites (top : Int) (width : Nat) (u v : Int) : Prop :=
  (v = top-6 ∧ 0 ≤ u ∧ u < (width : Int)) ∨
  (v = top ∧ (width : Int)+7 ≤ u ∧ u ≤ 2*(width : Int)+6)

theorem dividendDigit_runs (input : Board limits) (top : Int) (digits : List Digit) (n : Nat)
    (inside : n < digits.length) (state : DividendStage input top digits n) :
    ∃ out actions, Runs (dividendDigit 7 (digits.reverse[n]'(by simpa using inside))) input (out,true) actions ∧
      DividendStage out top digits (n+1) ∧
      (∀ u v, ¬ DividendWrites top digits.length u v → out.ink (u,v) = input.ink (u,v)) := by
  let w := (digits.length : Int)
  let source := w-1-(n : Int)
  let seam := w+3
  let right := 2*w+6
  let base := top-7
  let digit := digits.reverse[n]'(by simpa using inside)
  have sourcePos : input.pos = (source,base) := state.cursor
  have markBlank : sample input (offset 0 1) = none := by
    apply absent
    change (input.ink (shift input.pos (0,1))).isSome = _
    rw [sourcePos,show shift (source,base) (0,1) = (source,top-6) by dsimp [base]; simp [shift] <;> omega,
      state.progress _ (by dsimp [source,w]; omega) (by dsimp [source]; omega)]
    simp [source,w]
  let marked := write input (offset 0 1) (digitGlyph 1)
  have markEffect (u v : Int) : marked.ink (u,v) =
      if (u,v) = (source,top-6) then some (digitGlyph 1) else input.ink (u,v) := by
    simp [marked,write,sourcePos,shift,base,show top-7+1=top-6 by omega]
  have awayMark (u v : Int) (off : v ≠ top-6) : marked.ink (u,v) = input.ink (u,v) := by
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
  have upperRuler : StageRuler high seam top digits.length := by
    intro u lo hi
    rw [topStable,awayMark _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨stage,d,entered,stagePos,stageInk⟩ := toStage_runs high seam top digits.length highPos upperRuler
  have atHead : stage.pos = (right+2,top) := by rw [stagePos]; congr 1; dsimp [right,seam,w]; omega
  have stageStable := stageInk.trans topStable
  have tested (u : Int) (lo : right-(n : Int) ≤ u) (hi : u ≤ right+1) :
      (stage.ink (u,top)).isSome = decide (right-(n : Int) < u ∧ u ≤ right) := by
    rw [stageStable,awayMark _ _ (by omega)]
    by_cases rightGap : u = right+1
    · subst u
      change (input.ink (2*w+6+1,top)).isSome = _
      rw [show 2*w+6+1=2*w+7 by omega,state.unreadGap]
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
  have returnRuler : StageRuler placed seam top digits.length := by
    intro u lo hi
    rw [offLanding _ _ (by omega),awayMark _ _ (by omega)]
    exact state.ruler u lo hi
  obtain ⟨back,f,returned,backPos,backInk⟩ :=
    fromStage_runs placed seam top digits.length (by omega)
      (by rw [placedPos]; congr 1; dsimp [right,seam,w]; omega) returnRuler
  obtain ⟨low,g,lowered,lowInk,lowPos⟩ := walkBy_runs south 7 back
  obtain ⟨first,h,leftMoves,firstInk,firstPos⟩ := walkBy_runs west 4 low
  have lands : first.pos = (w-1,base) := by simp [firstPos,lowPos,backPos,shift,seam,base] <;> omega
  have stable := firstInk.trans (lowInk.trans backInk)
  have marks (u : Int) (lo : -1 ≤ u) (hi : u ≤ w) :
      (placed.ink (u,top-6)).isSome = decide (source-1 < u ∧ u < w) := by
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
        rw [Int.add_zero,show base+1=top-6 by dsimp [base]; omega,stable,
          marks u (by dsimp [source,w] at *; omega) (by omega)]
        exact decide_congr _ _ (by omega))
  obtain ⟨actions,ran⟩ := runs_then (stampAt_runs input (offset 0 1) 1 markBlank)
    (runs_then ⟨a,scanned⟩ (runs_then ⟨b,walked⟩ (runs_then ⟨c,risen⟩ (runs_then ⟨d,entered⟩
      (runs_then ⟨e,wrote⟩ (runs_then ⟨f,returned⟩ (runs_then ⟨g,lowered⟩
        (runs_then ⟨h,leftMoves⟩ ⟨j,skipped⟩))))))))
  have allInk := outInk.trans stable
  refine ⟨out,actions,ran,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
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

theorem stageDividend_runs (input : Board limits) (top : Int) (digits : List Digit)
    (atSeam : input.pos = ((digits.length : Int)+3,top))
    (ready : DividendStage {input with pos := ((digits.length : Int)-1,top-7)} top digits 0) :
    ∃ out actions, Runs stageDividend input (out,true) actions ∧
      out.pos = ((digits.length : Int)+3,top) ∧
      DividendStage {out with pos := (-1,top-7)} top digits digits.length ∧
      ∀ u v, ¬ DividendWrites top digits.length u v → out.ink (u,v) = input.ink (u,v) := by
  let w := (digits.length : Int)
  let seam := w+3
  let base := top-7
  obtain ⟨low,a,lowered,lowInk,lowPos⟩ := walkBy_runs south 7 input
  obtain ⟨first,b,crossed,firstInk,firstPos⟩ := walkBy_runs west 4 low
  have atFirst : first.pos = (w-1,base) := by
    simp [firstPos,lowPos,atSeam,shift,w,base] <;> omega
  have initialInk := firstInk.trans lowInk
  have repositioned : { input with pos := (w-1,base) } = first :=
    (Board.mk.injEq ..).mpr ⟨initialInk.symm,atFirst.symm⟩
  have initial : DividendStage first top digits 0 := repositioned ▸ ready
  let invariant (n : Nat) (board : Board limits) :=
    DividendStage board top digits n ∧
      ∀ u v, ¬ DividendWrites top digits.length u v → board.ink (u,v) = input.ink (u,v)
  have visible (i : Nat) (_ : i ≤ digits.reverse.length) (board : Board limits)
      (state : invariant i board) :
      sample board (offset 0 0) = digits.reverse[i]?.map digitGlyph := by
    simpa [sample,shift,state.1.cursor] using state.1.original.reverseCell i
  have step (i : Nat) (inside : i < digits.reverse.length) (board : Board limits)
      (state : invariant i board) :
      ∃ out actions, Runs (dividendDigit 7 digits.reverse[i]) board (out,true) actions ∧
        invariant (i+1) out := by
    obtain ⟨out,actions,ran,next,frame⟩ := dividendDigit_runs board top digits i
      (by simpa using inside) state.1
    exact ⟨out,actions,ran,next,fun u v h => (frame u v h).trans (state.2 u v h)⟩
  obtain ⟨last,c,copied,finished⟩ := forDigits_indexed_runs (offset 0 0) (dividendDigit 7)
    digits.reverse invariant visible step first ⟨initial,fun u v _ => congrFun initialInk _⟩
  have atLast : last.pos = (-1,base) := by
    rw [finished.1.cursor]
    simp [base] <;> omega
  obtain ⟨right,d,rewound,rightPos,rightInk⟩ :=
    scanEast_runs last (-1) base (w-1) (offset 1 1) atLast (by dsimp [w]; omega)
      (fun u lo hi => by
        change (last.ink (u+1,base+1)).isSome = _
        rw [show base+1=top-6 by dsimp [base]; omega,finished.1.progress _ (by omega) (by omega)]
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
  · rw [show {out with pos := (-1,top-7)} = last from same]
    simpa using finished.1
  · intro u v h
    rw [finalInk]
    exact finished.2 u v h

/-- Seed the next remainder with actual zero writes while leaving its dividend
and divisor tracks untouched. -/
theorem stageFinal_runs (input : Board limits) (seam top : Int) (digits : List Digit)
    (cursor : input.pos = (seam,top)) (ruler : StageRuler input seam top digits.length)
    (loaded : LocalDigitRow input (seam+(digits.length : Int)+5) (top-2) digits)
    (blank : ∀ i ≤ digits.length, input.ink (seam+(digits.length : Int)+5+(i : Int),top) = none) :
    ∃ out actions, Runs stageFinal input (out,true) actions ∧
      out.pos = (seam+(digits.length : Int)+5,top) ∧
      (∀ i ≤ digits.length, out.ink (seam+(digits.length : Int)+5+(i : Int),top) =
         digits[i]?.map (fun _ => digitGlyph 0)) ∧
      ∀ u v, v ≠ top ∨ u < seam+(digits.length : Int)+5 ∨
          seam+2*(digits.length : Int)+5 ≤ u →
        out.ink (u,v) = input.ink (u,v) := by
  let head := seam+(digits.length : Int)+5
  obtain ⟨stage,a,entered,stagePos,stageInk⟩ := toStage_runs input seam top digits.length cursor ruler
  have row : LocalDigitRow stage head (top+(offset 0 (-2)).val.2) digits := by
    rw [show top+(offset 0 (-2)).val.2=top-2 by rfl]
    refine ⟨fun i => ?_,?_⟩
    · rw [stageInk]
      exact loaded.cells i
    · rw [stageInk]
      exact loaded.before
  obtain ⟨out,b,seeded,pos,written,frame⟩ :=
    copyLocalRow_runs stage head top digits (offset 0 (-2)) (offset 0 0) (by decide)
      ⟨rfl,rfl⟩ (by decide) (fun _ => 0) stagePos row
      (fun i hi => by simpa [stageInk] using blank i hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,entered⟩ ⟨b,seeded⟩
  exact ⟨out,actions,ran,pos,by simpa [head,Function.comp_def] using written,
    fun u v off => by
      rw [frame u v (by
        have zero : (offset 0 0).val.2 = 0 := rfl
        rw [zero,Int.add_zero]
        dsimp [head]
        omega),stageInk]⟩

end Grade4.InkReduction
