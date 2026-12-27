import InkReductionDividendProof

/-! Assemble the numerator division in a clear lateral workspace. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkGcd (seq)

/-- The GCD landing, original numerator, guide and empty staging area. -/
structure FirstStageEntry (board : Board limits) (top : Int) (numerator gcd : List Digit) : Prop where
  cursor : board.pos = ((gcd.length : Int)+3,top)
  width : numerator.length = gcd.length
  nonempty : 0 < gcd.length
  gcdRow : LocalDigitRow board 2 top gcd
  numeratorRow : BoundedDigitRow board 0 (top-7) numerator
  guide : ∀ v, top-7 ≤ v → v ≤ top →
    (board.ink ((gcd.length : Int)+3,v)).isSome = decide (v < top)
  gcdProgress : ∀ u v, 1 ≤ u → u ≤ (gcd.length : Int)+2 →
    (v = top+1 ∨ v = top+2) → board.ink (u,v) = none
  numeratorProgress : ∀ u, -1 ≤ u → u ≤ (gcd.length : Int) →
    board.ink (u,top-6) = none
  rulerBlank : ∀ u, (gcd.length : Int)+3 ≤ u → u ≤ 2*(gcd.length : Int)+4 →
    board.ink (u,top+3) = none
  workspace : ∀ u v, (gcd.length : Int)+4 ≤ u → v ≤ top+1 → board.ink (u,v) = none
  topClear : ∀ u v, 2*(gcd.length : Int)+8 ≤ u → top+1 < v → v ≤ top+9 → board.ink (u,v) = none

/-- Sites which the first quotient's loading steps can write. -/
def FirstSetupWrites (top : Int) (width : Nat) (u v : Int) : Prop :=
  RulerWrites top width u v ∨ DivisorWrites top width u v ∨ DividendWrites top width u v ∨
    (v = top ∧ 2*(width : Int)+8 ≤ u ∧ u < 3*(width : Int)+8)

/-- The first quotient's original Ink program receives actual loaded decimal tracks. -/
theorem firstSetup_runs (input : Board limits) (top : Int) (numerator gcd : List Digit)
    (ready : FirstStageEntry input top numerator gcd) :
    ∃ out actions, Runs (seq [measureStage,stageDivisor,stageDividend,stageFinal]) input (out,true) actions ∧
      out.pos = (2*(gcd.length : Int)+8,top) ∧
      (∀ i ≤ gcd.length, out.ink (2*(gcd.length : Int)+8+(i : Int),top-2) = gcd[i]?.map digitGlyph) ∧
      (∀ i ≤ numerator.length, out.ink (2*(gcd.length : Int)+6-(i : Int),top) =
        numerator.reverse[i]?.map digitGlyph) ∧
      (∀ i ≤ gcd.length, out.ink (2*(gcd.length : Int)+8+(i : Int),top) = gcd[i]?.map (fun _ => digitGlyph 0)) ∧
      StageRuler out ((gcd.length : Int)+3) top gcd.length ∧
      ∀ u v, ¬ RulerWrites top (gcd.length : Int) u v → ¬ DivisorWrites top gcd.length u v →
        ¬ DividendWrites top numerator.length u v →
        (v ≠ top ∨ u < 2*(gcd.length : Int)+8 ∨ 3*(gcd.length : Int)+8 ≤ u) →
        out.ink (u,v) = input.ink (u,v) := by
  let w := (gcd.length : Int)
  let seam := w+3
  let head := 2*w+8
  have source (u : Int) (lo : 1 ≤ u) (hi : u ≤ w+2) :
      (input.ink (u,top)).isSome = decide (2 ≤ u ∧ u ≤ w+1) := by
    by_cases gap : u = 1
    · subst u
      simp [show input.ink (1,top) = none from ready.gcdRow.before]
    · let i := (u-2).toNat
      have atCell : u = 2+(i : Int) := by dsimp [i]; omega
      rw [atCell,ready.gcdRow.cells i]
      by_cases inside : i < gcd.length
      · rw [List.getElem?_eq_getElem inside]
        simp [show 2+(i : Int) ≤ w+1 by dsimp [w]; omega,show 2 ≤ 2+(i : Int) by omega]
      · rw [List.getElem?_eq_none (by omega)]
        simp [show ¬ 2+(i : Int) ≤ w+1 by dsimp [w]; omega]
  obtain ⟨measured,a,measuredRun,measuredPos,measuredRuler,measureFrame⟩ :=
    measureStage_runs input top gcd.length ready.cursor source
      (fun u lo hi => ready.gcdProgress u (top+1) lo hi (.inl rfl)) ready.rulerBlank
  have ruler : StageRuler measured seam top gcd.length := by
    intro u lo hi
    rw [measuredRuler u lo (by dsimp [seam,w] at *; omega)]
    by_cases filled : seam < u ∧ u ≤ seam+(gcd.length : Int)
    · have same : w+4 ≤ u ∧ u < 2*w+4 := by dsimp [seam,w] at *; omega
      simp [same,filled,w]
    · have same : ¬ ((gcd.length : Int)+4 ≤ u ∧ u < 2*(gcd.length : Int)+4) := by
        dsimp [seam,w] at *; omega
      simp [same,filled]
  have measuredAvoid (u v : Int) (off₁ : v ≠ top+1) (off₃ : v ≠ top+3) :
      measured.ink (u,v) = input.ink (u,v) := measureFrame u v (by intro h; rcases h with h|h; exact off₁ h.1; exact off₃ h.1)
  have divisorReady : DivisorStage {measured with pos := (2,top)} top gcd 0 := by
    refine ⟨rfl,?_,?_,ruler,?_,?_,?_,?_⟩
    · intro i hi
      change measured.ink (2+(i : Int),top) = _
      rw [measuredAvoid _ _ (by omega) (by omega)]
      exact ready.gcdRow.cells i
    · exact (measuredAvoid _ _ (by omega) (by omega)).trans ready.gcdRow.before
    · intro u lo hi
      change (measured.ink (u,top+2)).isSome = _
      rw [measuredAvoid _ _ (by omega) (by omega),ready.gcdProgress _ _ (by omega) hi (.inr rfl)]
      simp [lo]
    · exact (measuredAvoid _ _ (by omega) (by omega)).trans
        (ready.gcdProgress 1 _ (by omega) (by omega) (.inr rfl))
    · intro i hi
      change measured.ink (head+(i : Int),top-2) = _
      rw [measuredAvoid _ _ (by omega) (by omega),ready.workspace _ _ (by dsimp [head,w]; omega) (by omega)]
      simp
    · exact (measuredAvoid _ _ (by omega) (by omega)).trans
        (ready.workspace _ _ (by omega) (by omega))
  obtain ⟨withDivisor,b,stagedDivisor,divisorPos,divisorInfo,divisorFrame⟩ :=
    stageDivisor_runs measured top gcd ready.nonempty measuredPos divisorReady
  have oldInk (u v : Int) (outsideMeasure : ¬ RulerWrites top w u v)
      (outsideDivisor : ¬ DivisorWrites top gcd.length u v) :
      withDivisor.ink (u,v) = input.ink (u,v) :=
    (divisorFrame u v outsideDivisor).trans (measureFrame u v outsideMeasure)
  have dividendReady : DividendStage {withDivisor with pos := ((numerator.length : Int)-1,top-7)}
      top numerator 0 := by
    refine ⟨by simp,?_,?_,?_,?_,?_,?_⟩
    · exact ready.numeratorRow.congr (fun u _ => oldInk _ _ (by unfold RulerWrites; omega)
        (by unfold DivisorWrites; omega))
    · intro v lo hi
      change (withDivisor.ink ((numerator.length : Int)+3,v)).isSome = _
      rw [ready.width,oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega)]
      exact ready.guide v lo hi
    · intro u lo hi
      change (withDivisor.ink (u,top+3)).isSome = _
      rw [ready.width] at lo hi ⊢
      rw [divisorFrame _ _ (by unfold DivisorWrites; omega)]
      exact ruler u lo hi
    · intro u lo hi
      change (withDivisor.ink (u,top-6)).isSome = _
      rw [oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega),
        ready.numeratorProgress u lo (by simpa [ready.width] using hi)]
      exact (decide_eq_false (by omega)).symm
    · intro i hi
      change withDivisor.ink (2*(numerator.length : Int)+6-(i : Int),top) = _
      rw [oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega),
        ready.workspace _ _ (by rw [ready.width] at *; omega) (by omega)]
      simp
    · exact oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega) |>.trans
        (ready.workspace _ _ (by rw [ready.width]; omega) (by omega))
  obtain ⟨withBoth,c,stagedDividend,bothPos,dividendInfo,dividendFrame⟩ :=
    stageDividend_runs withDivisor top numerator (by simpa [ready.width] using divisorPos) dividendReady
  have availableRuler : StageRuler withBoth seam top gcd.length := by
    intro u lo hi
    simpa [ready.width,seam,w] using dividendInfo.ruler u (by simpa [ready.width,seam,w] using lo)
      (by simpa [ready.width,seam,w] using hi)
  have localDivisor : LocalDigitRow withBoth (seam+(gcd.length : Int)+5) (top-2) gcd := by
    refine ⟨?_,?_⟩
    · intro i
      rw [dividendFrame _ _ (by unfold DividendWrites; omega)]
      have location : seam+(gcd.length : Int)+5+(i : Int) = 2*w+8+(i : Int) := by dsimp [seam,w]; omega
      rw [location]
      by_cases within : i ≤ gcd.length
      · exact (divisorInfo.divisor i within).trans (by simp)
      · rw [oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; dsimp [w] at *; omega),
          ready.workspace _ _ (by dsimp [w]; omega) (by omega),List.getElem?_eq_none (by omega)]
        rfl
    · rw [dividendFrame _ _ (by unfold DividendWrites; omega)]
      have location : seam+(gcd.length : Int)+5-1 = 2*w+7 := by dsimp [seam,w]; omega
      rw [location]
      exact divisorInfo.divisorGap
  have zeroBlank (i : Nat) (hi : i ≤ gcd.length) :
      withBoth.ink (seam+(gcd.length : Int)+5+(i : Int),top) = none := by
    rw [dividendFrame _ _ (by unfold DividendWrites; dsimp [seam,w]; rw [ready.width]; omega),
      oldInk _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega)]
    exact ready.workspace _ _ (by dsimp [seam,w]; omega) (by omega)
  obtain ⟨out,d,finalized,outPos,zeroRow,finalFrame⟩ :=
    stageFinal_runs withBoth seam top gcd (by simpa [ready.width,seam,w] using bothPos)
      availableRuler localDivisor zeroBlank
  obtain ⟨actions,ran⟩ := runs_then ⟨a,measuredRun⟩
    (runs_then ⟨b,stagedDivisor⟩ (runs_then ⟨c,stagedDividend⟩ ⟨d,finalized⟩))
  have headEq : seam+(gcd.length : Int)+5 = 2*w+8 := by dsimp [seam,w]; omega
  refine ⟨out,actions,ran,by simpa [headEq,w] using outPos,?_,?_,?_,?_,?_⟩
  · intro i within
    rw [finalFrame _ _ (.inl (by omega)), ← show seam+(gcd.length : Int)+5=2*(gcd.length : Int)+8 from headEq]
    exact localDivisor.cells i
  · intro i within
    rw [finalFrame _ _ (.inr (.inl (by rw [headEq]; dsimp [w]; omega)))]
    have read := dividendInfo.unread i within
    rw [show numerator.length = numerator.reverse.length by simp,List.take_length] at read
    simpa [ready.width] using read
  · intro i within
    simpa [headEq,w] using zeroRow i within
  · intro u lo hi
    rw [finalFrame _ _ (.inl (by omega))]
    exact availableRuler u lo hi
  · intro u v rulerSafe divisorSafe dividendSafe zeroSafe
    rw [finalFrame _ _ (by rw [headEq]; dsimp [seam,w]; omega),dividendFrame _ _ dividendSafe]
    exact oldInk u v rulerSafe divisorSafe

end Grade4.InkReduction
