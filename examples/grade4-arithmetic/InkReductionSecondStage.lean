import InkReductionSecondRuler

/-! Navigation between the two quotient worksheets. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy walkBy_runs)
open InkGcd (seq scan)

/-- The first ruler and the rightward track at the top of the first division. -/
structure FirstCorridor (board : Board limits) (y : Int) (width : Nat) : Prop where
  ruler : StageRuler board ((width : Int)+3) y width
  span : ∀ u : Int, 2*(width : Int)+7 ≤ u → u ≤ 3*(width : Int)+8 →
    (board.ink (u,y)).isSome = decide (2*(width : Int)+8 ≤ u ∧ u < 3*(width : Int)+8)

theorem SavedFirst.corridor {board : Board limits} {y : Int} {gcd quotient : List Digit}
    (saved : SavedFirst board y gcd quotient) : FirstCorridor board y gcd.length := by
  refine ⟨saved.ruler,?_⟩
  intro u lo hi
  by_cases gap : u = 2*(gcd.length : Int)+7
  · subst u
    rw [saved.firstGap]
    simp [show ¬ 2*(gcd.length : Int)+8 ≤ 2*(gcd.length : Int)+7 by omega]
  · let i := (u-(2*(gcd.length : Int)+8)).toNat
    have addr : u = 2*(gcd.length : Int)+8+(i : Int) := by dsimp [i]; omega
    have within : i ≤ gcd.length := by dsimp [i]; omega
    rw [addr,saved.firstTrack i within]
    by_cases inside : i < gcd.length
    · rw [List.getElem?_eq_getElem inside]
      simp [show 2*(gcd.length : Int)+8+(i : Int) < 3*(gcd.length : Int)+8 by omega]; omega
    · rw [List.getElem?_eq_none (by omega)]
      simp [show ¬ (2*(gcd.length : Int)+8+(i : Int) < 3*(gcd.length : Int)+8) by omega]

theorem FirstCorridor.congr {board out : Board limits} {y : Int} {width : Nat}
    (ready : FirstCorridor board y width)
    (same : ∀ u v, v = y ∨ v = y+3 → out.ink (u,v) = board.ink (u,v)) :
    FirstCorridor out y width :=
  ⟨fun u lo hi => by rw [same _ _ (Or.inr rfl)]; exact ready.ruler u lo hi,
    fun u lo hi => by rw [same _ _ (Or.inl rfl)]; exact ready.span u lo hi⟩

theorem crossFirstStage_runs (input : Board limits) (y : Int) (width : Nat)
    (cursor : input.pos = ((width : Int)+3,y)) (ready : FirstCorridor input y width) :
    ∃ out actions, Runs crossFirstStage input (out,true) actions ∧
      out.pos = (3*(width : Int)+11,y) ∧ out.ink = input.ink := by
  let w := (width : Int)
  obtain ⟨inside,a,entered,insidePos,insideInk⟩ :=
    toStage_runs input (w+3) y width cursor ready.ruler
  have atHead : inside.pos = (2*w+8,y) := by rw [insidePos]; congr 1; omega
  obtain ⟨edge,b,scanned,edgePos,edgeInk⟩ :=
    scanEast_runs inside (2*w+8) y (3*w+8) (offset 0 0) atHead (by dsimp [w]; omega)
      (fun u lo hi => by
        change (inside.ink (u+0,y+0)).isSome = _
        rw [Int.add_zero,Int.add_zero,insideInk,ready.span _ (by omega) hi]
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; dsimp [w] at *; omega))
  obtain ⟨out,c,walked,ink,pos⟩ := walkBy_runs east 3 edge
  obtain ⟨actions,ran⟩ := runs_then ⟨a,entered⟩ (runs_then ⟨b,scanned⟩ ⟨c,walked⟩)
  exact ⟨out,actions,by simpa [crossFirstStage,seq,append_stop] using ran,
    by simp [pos,edgePos,shift,w]; omega, ink.trans (edgeInk.trans insideInk)⟩

theorem returnAcrossFirstStage_runs (input : Board limits) (y : Int) (width : Nat)
    (positive : 0 < width) (cursor : input.pos = (3*(width : Int)+11,y))
    (ready : FirstCorridor input y width) :
    ∃ out actions, Runs returnAcrossFirstStage input (out,true) actions ∧
      out.pos = ((width : Int)+3,y) ∧ out.ink = input.ink := by
  let w := (width : Int)
  obtain ⟨edge,a,walked,edgeInk,edgePos⟩ := walkBy_runs west 4 input
  have atRight : edge.pos = (3*w+7,y) := by simp [edgePos,cursor,shift,w]; omega
  obtain ⟨inside,b,scanned,insidePos,insideInk⟩ :=
    scanWest_runs edge (3*w+7) y (2*w+8) (offset (-1) 0) atRight (by dsimp [w]; omega)
      (fun u lo hi => by
        change (edge.ink (u+(-1),y+0)).isSome = _
        rw [Int.add_zero,edgeInk,ready.span _ (by omega) (by omega)]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega)
  have stable := insideInk.trans edgeInk
  obtain ⟨out,c,returned,outPos,outInk⟩ :=
    fromStage_runs inside (w+3) y width positive
      (by rw [insidePos]; congr 1; omega)
      (fun u lo hi => by rw [stable]; exact ready.ruler u lo hi)
  obtain ⟨actions,ran⟩ := runs_then ⟨a,walked⟩ (runs_then ⟨b,scanned⟩ ⟨c,returned⟩)
  exact ⟨out,actions,by simpa [returnAcrossFirstStage,leftEnd,seq,append_stop] using ran,
    outPos,outInk.trans stable⟩

end Grade4.InkReduction
