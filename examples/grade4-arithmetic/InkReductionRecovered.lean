import InkReductionBand
import InkReductionFerryProof

/-! Connecting the Euclidean output to the numerator's actual staged division. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (inputValue_map)
open InkGcd (DigitRow)

/-- Compute the gcd and ferry its written digits to the landing beside the original operands. -/
theorem recoverInput_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) (nonempty : 0 < columns.length)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (above : ∀ u v : Int, 0 ≤ u → y+4 < v → v ≤ y+19 → input.ink (u,v) = none) :
    ∃ output actions gcd,
      Runs (append findDivisor recoverDivisor) input (output,true) actions ∧
      FirstStageEntry output (y+5) (columns.map Prod.fst) gcd ∧
      digitValue gcd = (inputValue Prod.fst columns).gcd (inputValue Prod.snd columns) ∧
      BoundedDigitRow output 0 y (columns.map Prod.snd) ∧
      (∀ u, -1 ≤ u → u ≤ (columns.length : Int) → output.ink (u,y+1) = none) ∧
      (∀ u, 1 ≤ u → u ≤ (columns.length : Int)+2 → output.ink (u,y+4) = none) ∧
      (∀ u v, (columns.length : Int)+4 ≤ u → v ≤ y+19 → output.ink (u,v) = none) := by
  let w := (columns.length : Int)
  have oldClear (u v : Int) (right : w ≤ u) (height : v ≤ y+19) : input.ink (u,v) = none := by
    by_cases high : y+4 < v
    · exact above _ _ (by dsimp [w] at right; omega) high height
    · by_cases here : v = y
      · subst v
        exact ready.denominator.after _ (by simpa [w] using right)
      · by_cases there : v = y-2
        · subst v
          exact ready.numerator.after _ (by simpa [w] using right)
        · exact ready.blank _ _ (by omega) here there
  obtain ⟨middle, front, ran, _, track, cover, lower, terminal, frame⟩ :=
    findDivisor_frame_runs input y columns ready nonempty fits
  obtain ⟨digits, width, cursor, track, value⟩ := track
  let bottom := middle.pos.2
  have clear (u v : Int) (nonnegative : 0 ≤ u) (high : y < v) (range : v ≤ y+19) :
      middle.ink (u,v) = none := by
    rw [frame _ _ (by omega)]
    by_cases older : y+4 < v
    · exact above _ _ nonnegative older range
    · exact ready.blank _ _ (by omega) (by omega) (by omega)
  have sideClear (u v : Int) (right : w < u) (below : v ≤ y+19) : middle.ink (u,v) = none := by
    rw [frame _ _ (by dsimp [w] at right; omega)]
    exact oldClear _ _ (by omega) below
  have ferry : FerryEntry middle bottom y digits := by
    refine ⟨Prod.ext (by simpa [width] using cursor) rfl,⟨track,terminal.1,?_⟩,?_,?_,?_,?_,?_,terminal.2.1,?_⟩
    · simpa [width,bottom] using terminal.2.2
    · simpa [width,w,bottom] using cover
    · rw [width,frame _ _ (by omega)]
      simpa using InkGcd.rowRightEdge ready.denominator (by simpa using nonempty)
    · intro v lo hi
      exact clear _ _ (by omega) lo (by omega)
    · intro v lo hi
      exact sideClear _ _ (by dsimp [w]; omega) (by omega)
    · intro v lo hi
      exact sideClear _ _ (by dsimp [w]; omega) (by omega)
    · intro u lo hi
      exact clear _ _ (by omega) (by omega) (by omega)
  obtain ⟨out, tail, recovered, pos, written, guide, copiedFrame⟩ :=
    recoverDivisor_runs middle bottom y digits (by omega) (by dsimp [bottom]; omega) ferry
  obtain ⟨actions, all⟩ := runs_then ⟨front, ran⟩ ⟨tail,recovered⟩
  have fixed (u v : Int) (outside : w < u ∨ y-2 ≤ v)
      (noFerry : ¬ FerryWrites bottom (y+5) digits.length u v)
      (noGuide : ¬ (u = w+3 ∧ bottom ≤ v ∧ v < y+5)) : out.ink (u,v) = input.ink (u,v) := by
    rw [copiedFrame _ _ noFerry (by simpa [width,w] using noGuide), frame _ _ outside]
  have low : bottom+6 < y := lower
  refine ⟨out,actions,digits.reverse,all,?_,by simpa using value,?_,?_,?_,?_⟩
  · refine ⟨by simpa using pos,by simp [width],by simp [width,nonempty],?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨?_,?_⟩
      · intro i
        by_cases within : i ≤ digits.length
        · exact written i within
        · rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by omega),
            oldClear _ _ (by dsimp [w]; omega) (by omega),
            List.getElem?_eq_none (by simp; omega)]
          rfl
      · rw [show (2 : Int)-1=1 by decide]
        rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by dsimp [w]; omega)]
        exact above _ _ (by omega) (by omega) (by omega)
    · rw [show y+5-7=y-2 by omega]
      have original : BoundedDigitRow input 0 (y-2) (columns.map Prod.fst) :=
        fun u _ => ready.numerator u
      exact original.congr (fun u within =>
        fixed _ _ (by omega) (by unfold FerryWrites; omega) (by
          simp at within
          omega))
    · intro v lo hi
      rw [List.length_reverse]
      exact Eq.trans (guide v (by omega) hi) (by simp [show bottom ≤ v by omega])
    · intro u v lo hi height
      have tall : y+4 < v := by omega
      have below : v ≤ y+19 := by omega
      rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by omega)]
      exact above _ _ (by omega) tall below
    · intro u lo hi
      rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by simp only [List.length_reverse,width] at hi; dsimp [w]; omega)]
      exact ready.blank _ _ (by omega) (by omega) (by omega)
    · intro u lo hi
      rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by omega)]
      exact above _ _ (by simp at lo; omega) (by omega) (by omega)
    · intro u v right below
      have far : w+4 ≤ u := by simpa [width,w] using right
      rw [fixed _ _ (.inl (by omega)) (by unfold FerryWrites; omega) (by omega)]
      exact oldClear _ _ (by omega) (by omega)
    · intro u v right lo hi
      have far : 2*w+8 ≤ u := by simpa [width,w] using right
      rw [fixed _ _ (.inl (by dsimp [w] at *; omega)) (by unfold FerryWrites; omega) (by omega)]
      exact oldClear _ _ (by dsimp [w] at *; omega) (by omega)
  · have original : BoundedDigitRow input 0 y (columns.map Prod.snd) :=
      fun u _ => ready.denominator u
    exact original.congr (fun u within =>
      fixed _ _ (by omega) (by unfold FerryWrites; omega) (by
        simp at within
        omega))

  · intro u lo hi
    rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by dsimp [w]; omega)]
    exact ready.blank _ _ (by omega) (by omega) (by omega)
  · intro u lo hi
    rw [fixed _ _ (by omega) (by unfold FerryWrites; omega) (by dsimp [w]; omega)]
    exact ready.blank _ _ (by omega) (by omega) (by omega)
  · intro u v lo hi
    rw [fixed _ _ (by dsimp [w]; omega) (by unfold FerryWrites; omega) (by dsimp [w]; omega)]
    exact oldClear _ _ (by dsimp [w]; omega) hi

end Grade4.InkReduction
