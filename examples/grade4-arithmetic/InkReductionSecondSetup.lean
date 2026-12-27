import InkReductionAlign

/-! Assemble the second loaded division band and its paired answer row. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (Band BandSlots)

structure SecondSetupEntry (input : Board limits) (top : Int)
    (denominator gcd quotient : List Digit) : Prop where
  first : SavedFirst input top gcd quotient
  positiveWidth : 0 < gcd.length
  denominatorWidth : denominator.length = gcd.length
  quotientWidth : quotient.length = gcd.length
  denominatorRow : BoundedDigitRow input 0 (top-5) denominator
  olderGuide : ∀ v, top-5 ≤ v → v ≤ top →
    (input.ink ((gcd.length : Int)+3,v)).isSome = decide (v < top)
  denominatorProgress : ∀ u, -1 ≤ u → u ≤ (gcd.length : Int) →
    input.ink (u,top-4) = none
  gcdProgress : ∀ u, 1 ≤ u → u ≤ (gcd.length : Int)+2 →
    input.ink (u,top-1) = none
  firstProgress : ∀ u, 2*(gcd.length : Int)+7 ≤ u → u ≤ 3*(gcd.length : Int)+8 →
    input.ink (u,top+2) = none
  east : ∀ u v, 3*(gcd.length : Int)+9 ≤ u → v ≤ top+9 →
    u ≠ 3*(gcd.length : Int)+11 →
    (v ≠ top+5 ∨ u < 3*(gcd.length : Int)+13 ∨ 4*(gcd.length : Int)+13 ≤ u) →
    input.ink (u,v) = none

private def SecondPrepareWrites (top : Int) (width : Nat) (u v : Int) : Prop :=
  SecondRulerWrites top (3*(width : Int)+7) width u v ∨
    SecondDivisorWrites top width u v ∨ SecondDividendWrites top width u v ∨
    (v = top ∧ 4*(width : Int)+16 ≤ u ∧ u < 5*(width : Int)+16)

/-- The numerator remains alongside the answer landing while the second band is used. -/
structure SecondReady (board : Board limits) (top : Int) (gcd denominator quotient : List Digit) : Prop where
  cursor : board.pos = (4*(gcd.length : Int)+16,top)
  loaded : Band (stageReference board (4*(gcd.length : Int)+16) top gcd.length) 0
    (gcd.map (fun d => (0,d))) denominator.reverse [] false
  margin : QuotientMargin board (4*(gcd.length : Int)+16) top gcd.length
  upper : ∀ i ≤ gcd.length, board.ink (5*(gcd.length : Int)+21+(i : Int),top+6) = quotient[i]?.map digitGlyph
  upperGap : board.ink (5*(gcd.length : Int)+20,top+6) = none

theorem stageDenominator_runs (input : Board limits) (top : Int) (denominator gcd quotient : List Digit)
    (entry : SecondSetupEntry input top denominator gcd quotient) :
    ∃ out actions, Runs stageDenominator input (out,true) actions ∧
      SecondReady out top gcd denominator quotient := by
  let w := (gcd.length : Int)
  let seam₂ := 3*w+11
  let head := 4*w+16
  have old := entry.first.corridor
  have blankRuler (u : Int) (lo : 3*w+7+3 ≤ u) (hi : u ≤ 3*w+7+w+5) :
      (input.ink (u,top+3)).isSome = decide (u = 3*w+7+4) := by
    by_cases atGuide : u = seam₂
    · subst u
      have guide := entry.first.guide (top+3) (by omega) (by omega)
      have address : seam₂ = 3*w+7+4 := by dsimp [seam₂]; omega
      rw [address]
      simp [w] at guide ⊢
      exact guide
    · rw [entry.east _ _ (by dsimp [w] at *; omega) (by omega) (by simpa [seam₂,w] using atGuide)
        (Or.inl (by omega))]
      simp [show u ≠ 3*w+7+4 by dsimp [seam₂] at atGuide; omega]
  obtain ⟨measured,a,measuredRun,measurePos,ruler,measureFrame⟩ :=
    measureSecondStage_runs input top (3*w+7) gcd.length
      (by simpa [w,show 3*w+7+4=3*w+11 by omega] using entry.first.cursor)
      (fun u lo hi => by
        have row := old.span u (by dsimp [w] at *; omega) (by dsimp [w] at *; omega)
        rw [row]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        dsimp [w] at *
        omega)
      (fun u lo hi => entry.firstProgress _ (by dsimp [w] at *; omega) (by dsimp [w] at *; omega))
      (by simpa [w] using blankRuler)
  have measureFixed (u v : Int) (outside : v ≠ top+2 ∧ v ≠ top+3) :
      measured.ink (u,v) = input.ink (u,v) :=
    measureFrame u v (by unfold SecondRulerWrites; omega)
  have measuredOld : FirstCorridor measured top gcd.length := by
    refine ⟨?_,?_⟩
    · intro u lo hi
      rw [measureFrame _ _ (by unfold SecondRulerWrites; dsimp [w] at *; omega)]
      exact old.ruler u lo hi
    · intro u lo hi
      rw [measureFixed _ _ (by omega)]
      exact old.span u lo hi
  obtain ⟨atSeam,b,returned,seamPos,inkB⟩ :=
    returnAcrossFirstStage_runs measured top gcd.length entry.positiveWidth
      (by simpa [w,show 3*w+7+4=3*w+11 by omega] using measurePos) measuredOld
  have rightRuler : SecondRuler atSeam seam₂ top gcd.length := by
    intro u lo hi
    rw [inkB]
    have atSeam₂ : 3*w+7+4=seam₂ := by dsimp [seam₂]; omega
    rw [atSeam₂] at ruler
    exact ruler u lo hi
  have blankDivisor (i : Nat) (bound : i ≤ gcd.length) :
      atSeam.ink (head+(i : Int),top-2) = none := by
    rw [inkB,measureFixed _ _ (by omega)]
    exact entry.east _ _ (by dsimp [head,w]; omega) (by omega) (by dsimp [head,w]; omega) (Or.inl (by omega))
  have divisorReady : SecondDivisorStage {atSeam with pos := (2,top)} top gcd 0 := by
    refine ⟨rfl,?_,?_,rightRuler,?_,?_,?_,?_,?_⟩
    · intro i hi
      change atSeam.ink _ = _
      rw [inkB,measureFixed _ _ (by omega)]
      exact entry.first.gcdRow i hi
    · change atSeam.ink (1,top) = _
      rw [inkB,measureFixed _ _ (by omega)]
      exact entry.first.gcdGap
    · exact measuredOld.congr (fun _ _ _ => congrFun inkB _)
    · intro u lo hi
      change (atSeam.ink (u,top-1)).isSome = _
      rw [inkB,measureFixed _ _ (by omega),entry.gcdProgress _ (by omega) hi]
      simp [show ¬ u < 2 by omega]
    · change atSeam.ink (1,top-1) = _
      rw [inkB,measureFixed _ _ (by omega)]
      exact entry.gcdProgress _ (by omega) (by omega)
    · intro i hi
      change atSeam.ink (head+(i : Int),top-2) = _
      simp [blankDivisor i hi]
    · change atSeam.ink (4*w+15,top-2) = _
      rw [inkB,measureFixed _ _ (by omega)]
      exact entry.east _ _ (by dsimp [w]; omega) (by omega) (by dsimp [w]; omega) (Or.inl (by omega))
  obtain ⟨withDiv,c,copiedDiv,divPos,div,divFrame⟩ :=
    loadSecondDivisor_runs atSeam top gcd entry.positiveWidth seamPos divisorReady
  have afterDiv (u v : Int) (offR : ¬ SecondRulerWrites top (3*w+7) gcd.length u v)
      (offD : ¬ SecondDivisorWrites top gcd.length u v) : withDiv.ink (u,v) = input.ink (u,v) := by
    rw [divFrame _ _ offD,inkB,measureFrame _ _ offR]
  have denomReady : SecondDividendStage {withDiv with pos := ((denominator.length : Int)-1,top-5)}
      top denominator 0 := by
    refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_⟩
    · exact entry.denominatorRow.congr (fun u _ => afterDiv _ _ (by unfold SecondRulerWrites; omega)
        (by unfold SecondDivisorWrites; omega))
    · intro v lo hi
      change (withDiv.ink ((denominator.length : Int)+3,v)).isSome = _
      rw [entry.denominatorWidth,afterDiv _ _ (by unfold SecondRulerWrites; omega)
        (by unfold SecondDivisorWrites; omega)]
      exact entry.olderGuide v lo hi
    · rw [entry.denominatorWidth]
      exact div.ruler
    · rw [entry.denominatorWidth]
      exact div.corridor.congr (fun _ _ _ => rfl)
    · intro u lo hi
      change (withDiv.ink (u,top-4)).isSome = _
      rw [afterDiv _ _ (by unfold SecondRulerWrites; omega) (by unfold SecondDivisorWrites; omega),
        entry.denominatorProgress _ lo (by simpa [entry.denominatorWidth] using hi)]
      simp [show ¬ (↑denominator.length-1 < u ∧ u < (denominator.length : Int)) by omega]
    · intro i within
      change withDiv.ink (4*(denominator.length : Int)+14-(i : Int),top) = _
      rw [entry.denominatorWidth,afterDiv _ _ (by unfold SecondRulerWrites; omega) (by unfold SecondDivisorWrites; omega),
        entry.east _ _ (by rw [entry.denominatorWidth] at within; omega) (by omega)
          (by rw [entry.denominatorWidth] at within; omega) (Or.inl (by omega))]
      simp
    · change withDiv.ink (4*(denominator.length : Int)+15,top) = _
      rw [entry.denominatorWidth,afterDiv _ _ (by unfold SecondRulerWrites; omega) (by unfold SecondDivisorWrites; omega)]
      exact entry.east _ _ (by omega) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨both,d,copiedDen,bothPos,den,denFrame⟩ :=
    stageSecondDividend_runs withDiv top denominator (by simpa [entry.denominatorWidth] using divPos) denomReady
  have afterDen (u v : Int) (offR : ¬ SecondRulerWrites top (3*w+7) gcd.length u v)
      (offD : ¬ SecondDivisorWrites top gcd.length u v)
      (offN : ¬ SecondDividendWrites top gcd.length u v) : both.ink (u,v) = input.ink (u,v) := by
    rw [denFrame _ _ (by simpa [entry.denominatorWidth] using offN), afterDiv _ _ offR offD]
  obtain ⟨seamBoard,e,crossed,seam₂Pos,seam₂Ink⟩ :=
    crossFirstStage_runs both top gcd.length
      (by simpa [entry.denominatorWidth] using bothPos)
      (by rw [← entry.denominatorWidth]; exact den.corridor.congr (fun _ _ _ => rfl))
  have bothRuler : SecondRuler both seam₂ top gcd.length := by
    intro u lo hi
    simpa [entry.denominatorWidth,seam₂,w] using den.ruler u
      (by simpa [entry.denominatorWidth,seam₂,w] using lo)
      (by simpa [entry.denominatorWidth,seam₂,w] using hi)
  obtain ⟨headBoard,f,entered,headPos,headInk⟩ :=
    toSecondStage_runs seamBoard seam₂ top gcd.length seam₂Pos
      (fun u lo hi => by rw [seam₂Ink]; exact bothRuler u lo hi)
  have atHead : headBoard.pos = (head,top) := by rw [headPos]; congr 1; dsimp [head,seam₂,w]; omega
  have stable := headInk.trans seam₂Ink
  have divisorRow : LocalDigitRow headBoard head (top+(offset 0 (-2)).val.2) gcd := by
    have within (i : Nat) (hi : i ≤ gcd.length) :
        headBoard.ink (head+(i : Int),top-2) = gcd[i]?.map digitGlyph := by
      rw [stable,denFrame _ _ (by unfold SecondDividendWrites; omega)]
      simpa [head,w,List.take_length] using div.divisor i hi
    refine ⟨?_,?_⟩
    · intro i
      by_cases hi : i ≤ gcd.length
      · exact within i hi
      · change headBoard.ink (head+(i : Int),top-2) = _
        rw [stable,afterDen _ _ (by unfold SecondRulerWrites; omega)
          (by unfold SecondDivisorWrites; dsimp [head,w]; omega) (by unfold SecondDividendWrites; omega),
          entry.east _ _ (by dsimp [head,w]; omega) (by omega) (by dsimp [head,w]; omega) (Or.inl (by omega)),
          List.getElem?_eq_none (by omega)]
        rfl
    · change headBoard.ink (head-1,top-2) = _
      rw [stable,denFrame _ _ (by unfold SecondDividendWrites; omega)]
      simpa [head,w,show 4*w+16-1=4*w+15 by omega] using div.divisorGap
  obtain ⟨seeded,g,seededRun,seededPos,zeros,seedFrame⟩ :=
    copyLocalRow_runs headBoard head top gcd (offset 0 (-2)) (offset 0 0) (by decide)
      ⟨rfl,rfl⟩ (by decide) (fun _ => 0) atHead divisorRow (fun i hi => by
        simp only [show (offset 0 0 : Offset limits).val.2 = 0 by rfl,Int.add_zero]
        rw [stable,afterDen _ _ (by unfold SecondRulerWrites; omega) (by unfold SecondDivisorWrites; omega)
          (by unfold SecondDividendWrites; dsimp [head,w]; omega)]
        exact entry.east _ _ (by dsimp [head,w]; omega) (by omega) (by dsimp [head,w]; omega) (Or.inl (by omega)))
  simp only [show (offset 0 0 : Offset limits).val.2 = 0 by rfl,Int.add_zero] at zeros seedFrame
  have afterSeed (u v : Int) (off : ¬ SecondPrepareWrites top gcd.length u v) :
      seeded.ink (u,v) = input.ink (u,v) := by
    simp only [SecondPrepareWrites,not_or] at off
    have clearSeed : v ≠ top ∨ u < head ∨ head+(gcd.length : Int) ≤ u := by
      dsimp [head,w]
      omega
    rw [seedFrame _ _ clearSeed,stable,afterDen _ _ off.1 off.2.1 off.2.2.1]
  have seededCorridor : SecondCorridor seeded seam₂ top gcd.length := by
    refine ⟨?_,?_⟩
    · intro u lo hi
      rw [seedFrame _ _ (.inl (by omega)),stable]
      exact bothRuler u lo hi
    · intro u lo hi
      have row : seam₂+w+5=head := by dsimp [seam₂,head]; omega
      by_cases gap : u = head-1
      · subst u
        rw [afterSeed _ _ (by
          unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
          dsimp [head,w]
          omega)]
        rw [entry.east _ _ (by dsimp [head,w]; omega) (by omega) (by dsimp [head,w]; omega) (Or.inl (by omega))]
        simp [show ¬ seam₂+(gcd.length : Int)+5 ≤ head-1 by dsimp [head,seam₂,w]; omega]
      · let i := (u-head).toNat
        have address : u=head+(i : Int) := by dsimp [i] at *; omega
        have within : i ≤ gcd.length := by dsimp [i,head,seam₂,w] at *; omega
        have glyph := zeros i within
        change seeded.ink (head+(i : Int),top) = _ at glyph
        rw [← address] at glyph
        rw [glyph]
        by_cases live : i < gcd.length
        · rw [List.getElem?_eq_getElem live]
          simp [show seam₂+(gcd.length : Int)+5 ≤ u by dsimp [seam₂,head,w] at *; omega,show u < seam₂+2*(gcd.length : Int)+5 by dsimp [seam₂,head,w] at *; omega]
        · rw [List.getElem?_eq_none (by omega)]
          simp [show ¬ u < seam₂+2*(gcd.length : Int)+5 by dsimp [seam₂,head,w] at *; omega]
  have alignReady : AlignState {seeded with pos := (seam₂+2,top+5)} seam₂ top quotient 0 := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      change seeded.ink (seam₂+2+(i : Int),top+5) = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega)]
      simpa [seam₂,w,show 3*w+11+2=3*w+13 by omega] using entry.first.saved i (by simpa [entry.quotientWidth] using hi)
    · change seeded.ink (seam₂+1,top+5) = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega)]
      simpa [seam₂,w,show 3*w+11+1=3*w+12 by omega] using entry.first.savedGap
    · intro i hi
      change (seeded.ink (seam₂+2+(i : Int),top+6)).isSome = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega),
        entry.east _ _ (by dsimp [seam₂,w]; omega) (by omega) (by dsimp [seam₂,w]; omega) (Or.inl (by omega))]
      simp
    · change seeded.ink (seam₂+1,top+6) = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega)]
      exact entry.east _ _ (by dsimp [seam₂,w]; omega) (by omega) (by dsimp [seam₂,w]; omega) (Or.inl (by omega))
    · rw [entry.quotientWidth]
      exact seededCorridor.congr (fun _ _ _ => rfl)
    · intro i hi
      change seeded.ink (seam₂+2*(quotient.length : Int)+10+(i : Int),top+6) = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega),
        entry.east _ _ (by dsimp [seam₂,w]; omega) (by omega) (by dsimp [seam₂,w]; omega) (Or.inl (by omega))]
      simp
    · change seeded.ink (seam₂+2*(quotient.length : Int)+9,top+6) = _
      rw [afterSeed _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega)]
      exact entry.east _ _ (by dsimp [seam₂,w]; omega) (by omega) (by dsimp [seam₂,w]; omega) (Or.inl (by omega))
  obtain ⟨out,h,aligned,pos,upper,upperGap,alignFrame⟩ :=
    alignNumerator_runs seeded seam₂ top quotient
      (by rw [seededPos,entry.quotientWidth]; congr 1; dsimp [head,seam₂,w]; omega) alignReady
  obtain ⟨actions,all⟩ := runs_then ⟨a,measuredRun⟩ (runs_then ⟨b,returned⟩
    (runs_then ⟨c,copiedDiv⟩ (runs_then ⟨d,copiedDen⟩ (runs_then ⟨e,crossed⟩
      (runs_then ⟨f,entered⟩ (runs_then ⟨g,seededRun⟩ ⟨h,aligned⟩))))))
  have run : Runs stageDenominator input (out,true) actions := by
    simpa [stageDenominator,loadSecondDivisor,stageSecondDividend,stageFinal,InkGcd.seq,append_assoc,append_stop,append] using all
  have completeFrame (u v : Int) (off : ¬ SecondPrepareWrites top gcd.length u v)
      (offAlign : ¬ AlignWrites seam₂ top gcd.length u v) :
      out.ink (u,v) = input.ink (u,v) := by
    rw [alignFrame _ _ (by simpa [entry.quotientWidth] using offAlign),afterSeed _ _ off]
  have rightClear (u v : Int) (right : head+w < u) (below : v ≤ top+9)
      (off : v ≠ top+6 ∨ u < head+w+5) : out.ink (u,v) = none := by
    rw [completeFrame _ _ (by
      unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
      dsimp [head,w] at *
      omega) (by unfold AlignWrites; dsimp [seam₂,head,w] at *; omega)]
    exact entry.east _ _ (by dsimp [head,w] at *; omega) below (by dsimp [head,w] at *; omega)
      (.inr (.inr (by dsimp [head,w] at *; omega)))
  have highClear (v : Int) (above : top < v) (below : v ≤ top+9) : out.ink (head+w-1,v) = none := by
    rw [completeFrame _ _ (by
      unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
      dsimp [head,w] at *
      omega) (by unfold AlignWrites; dsimp [seam₂,head,w] at *; omega)]
    exact entry.east _ _ (by dsimp [head,w]; omega) below (by dsimp [head,w]; omega)
      (.inr (.inr (by dsimp [head,w]; omega)))
  refine ⟨out,actions,run,⟨pos.trans seededPos,?_,⟨highClear,rightClear⟩,?_,?_⟩⟩
  · let view := stageReference out head top gcd.length
    have clean (u v : Int) (inside : quotientRegion gcd.length (u,v))
        (below : v ≤ 4) (outside : ¬ BandSlots 0 gcd.length u v) :
        out.ink (head+u,top+v) = none := by
      have left : 3*w+13 ≤ head+u := by unfold quotientRegion at inside; dsimp [head,w] at *; omega
      apply Eq.trans (completeFrame _ _ ?_ (by unfold AlignWrites; omega))
        (entry.east _ _ (by omega) (by omega) (by dsimp [w]; omega) (Or.inl (by omega)))
      unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
      unfold BandSlots at outside
      unfold quotientRegion at inside
      dsimp [head,w] at *
      omega
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · intro i
      change view.ink ((i : Int),0) = _
      have accepts : quotientRegion gcd.length ((i : Int),0) := Or.inl (by omega)
      change (if quotientRegion gcd.length ((i : Int),0) then out.ink ((i : Int)+head,0+top) else none) = _
      rw [ite_eq_left accepts,Int.zero_add,Int.add_comm]
      by_cases within : i ≤ gcd.length
      · rw [alignFrame _ _ (by unfold AlignWrites; omega)]
        simpa [List.getElem?_map,Option.map_map,Function.comp_def] using zeros i within
      · rw [show top=top+0 by omega,clean i 0 accepts (by omega) (by unfold BandSlots; omega),
          List.getElem?_eq_none (by simp; omega)]
        rfl
    · intro i
      change view.ink ((i : Int),0-2) = _
      have accepts : quotientRegion gcd.length ((i : Int),-2) := Or.inl (by omega)
      change (if quotientRegion gcd.length ((i : Int),-2) then out.ink ((i : Int)+head,-2+top) else none) = _
      rw [ite_eq_left accepts,show (-2 : Int)+top=top-2 by omega,Int.add_comm]
      by_cases within : i ≤ gcd.length
      · rw [alignFrame _ _ (by unfold AlignWrites; omega),seedFrame _ _ (Or.inl (by omega))]
        simpa [List.getElem?_map,Option.map_map,Function.comp_def,Int.sub_eq_add_neg] using divisorRow.cells i
      · rw [show top-2=top+(-2) by omega,clean i (-2) accepts (by omega) (by unfold BandSlots; omega),
          List.getElem?_eq_none (by simp; omega)]
        rfl
    · intro i
      change view.ink (-2-(i : Int),0) = _
      change (if quotientRegion gcd.length (-2-(i : Int),0) then out.ink (-2-(i : Int)+head,0+top) else none) = _
      by_cases accept : quotientRegion gcd.length (-2-(i : Int),0)
      · rw [ite_eq_left accept,Int.zero_add]
        by_cases within : i ≤ denominator.length
        · rw [alignFrame _ _ (by unfold AlignWrites; omega),seedFrame _ _ (Or.inr (.inl (by omega))),stable]
          have addr : -2-(i : Int)+head=4*(denominator.length : Int)+14-(i : Int) := by
            rw [entry.denominatorWidth]; dsimp [head,w]; omega
          have seen := den.unread i within
          rw [show denominator.length=denominator.reverse.length by simp,List.take_length] at seen
          simpa [addr] using seen
        · have left : 3*w+13 ≤ -2-(i : Int)+head := by
            unfold quotientRegion at accept
            dsimp [head,w]
            omega
          have far : -2-(i : Int)+head < 3*w+15 := by
            rw [entry.denominatorWidth] at within
            dsimp [head,w]
            omega
          rw [completeFrame _ _ (by
              unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
              dsimp [head,w] at *
              omega) (by unfold AlignWrites; omega),
            entry.east _ _ (by dsimp [w] at *; omega) (by omega) (by dsimp [w] at *; omega) (Or.inl (by omega)),
            List.getElem?_eq_none (by simp; omega)]
          rfl
      · rw [ite_eq_right accept,List.getElem?_eq_none]
        · rfl
        · simp
          unfold quotientRegion at accept
          rw [entry.denominatorWidth]
          omega
    · intro i
      change (if quotientRegion gcd.length (-2-(i : Int),1) then out.ink (-2-(i : Int)+head,1+top) else none) = none
      by_cases accept : quotientRegion gcd.length (-2-(i : Int),1)
      · rw [ite_eq_left accept,Int.add_comm _ head,Int.add_comm 1 top]
        have left : 3*w+13 ≤ head+(-2-(i : Int)) := by unfold quotientRegion at accept; dsimp [head,w]; omega
        rw [completeFrame _ _ (by unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites; omega)
          (by unfold AlignWrites; omega)]
        exact entry.east _ _ (by dsimp [w] at *; omega) (by omega) (by dsimp [w] at *; omega) (Or.inl (by omega))
      · exact ite_eq_right accept
    · change (if quotientRegion gcd.length (-1,0) then out.ink (-1+head,0+top) else none) = none
      have accept : quotientRegion gcd.length (-1,0) := .inr ⟨by omega,by omega⟩
      rw [ite_eq_left accept,Int.add_comm _ head,show 0+top=top+0 by omega]
      rw [completeFrame _ _ (by
        unfold SecondPrepareWrites SecondRulerWrites SecondDivisorWrites SecondDividendWrites
        dsimp [head,w]
        omega) (by unfold AlignWrites; omega)]
      exact entry.east _ _ (by dsimp [head,w]; omega) (by omega) (by dsimp [head,w]; omega) (Or.inl (by omega))
    · intro u v below outside
      change (if quotientRegion gcd.length (u,v) then out.ink (u+head,v+top) else none) = none
      by_cases accept : quotientRegion gcd.length (u,v)
      · rw [ite_eq_left accept,Int.add_comm u head,Int.add_comm v top]
        exact clean _ _ accept below (by simpa using outside)
      · exact ite_eq_right accept
  · intro i hi
    have bound : i ≤ quotient.length := by simpa [entry.quotientWidth] using hi
    have address : seam₂+2*(quotient.length : Int)+10=5*w+21 := by
      rw [entry.quotientWidth]; dsimp [seam₂,w]; omega
    simpa only [address] using upper i bound
  · have address : seam₂+2*(quotient.length : Int)+9=5*w+20 := by
      rw [entry.quotientWidth]; dsimp [seam₂,w]; omega
    simpa only [address] using upperGap

end Grade4.InkReduction
