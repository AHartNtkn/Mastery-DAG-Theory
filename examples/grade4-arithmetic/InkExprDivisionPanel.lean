import InkExprDivideLoad
import InkExprDigits
import InkReductionBand
import InkReductionExact

/-! Replay the shared long-division kernel on one expression worksheet panel. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand
open InkDivide (DivisionRegion Band BandSlots program_confined_runs)
open InkReduction (stageReference quotientRegion exactDivision_runs)
open InkTranslate (translate)

structure QuotientPanel (board : Board limits) (x : Int) (width steps : Nat)
    (digits : List Digit) : Prop where
  rungs : ∀ i ≤ steps, (board.ink (x,-20-7*(i : Int))).isSome
  underneath : board.ink (x,-20-7*(steps : Int)-7) = none
  leadingEdge : board.ink (x,-13) = none
  remainder : ∀ i ≤ width, (board.ink (x+(i : Int),-20-7*(steps : Int))).isSome = decide (i < width)
  leftOfRemainder : board.ink (x-1,-20-7*(steps : Int)) = none
  quotient : ∀ i ≤ digits.length,
    board.ink (x-2-(i : Int),-19-7*(steps : Int)) = digits[i]?.map digitGlyph
  progress : ∀ i ≤ digits.length, board.ink (x-2-(i : Int),-21-7*(steps : Int)) = none
  rightOfProgress : board.ink (x-1,-21-7*(steps : Int)) = none

theorem exactPanel_runs (input : Board limits) (head : Int) (cols : Columns) (digits : List Digit)
    (pos : input.pos = (head,-20))
    (loaded : Band (stageReference input head (-20) cols.length) 0 cols digits [] false)
    (width : cols.length = digits.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst cols = 0) (positive : 0 < inputValue Prod.snd cols)
    (fits : 10 * inputValue Prod.snd cols ≤ 10^cols.length)
    (exactDiv : inputValue Prod.snd cols ∣ digitValue digits.reverse)
    (topBlank : input.ink (head,-13) = none) :
    ∃ output actions, ∃ steps : Nat, ∃ quotient, Runs InkDivide.program input (output,true) actions ∧
      output.pos = (head+(cols.length : Int),-20-7*(steps : Int)) ∧
      quotient.length = cols.length ∧ digitValue quotient * inputValue Prod.snd cols = digitValue digits.reverse ∧
      QuotientPanel output head cols.length steps quotient ∧
      (∀ u v, ¬ DivisionRegion cols.length cols.length 0 (u-head,v+20) ∨ -23 < v →
        output.ink (u,v) = input.ink (u,v)) := by
  let region := DivisionRegion cols.length cols.length 0
  letI : DecidablePred region := fun p => by unfold region DivisionRegion; infer_instance
  let original := stageReference input head (-20) cols.length
  let ambient := translate (-head) 20 input
  obtain ⟨referenceOut, acts, last, level, final, quotient, ran, band, ink, atEdge, qWidth, fWidth,
    _, rungs, _, quotientCorrect, _, upperInk⟩ :=
    exactDivision_runs original 0 cols digits loaded nonempty zero positive fits exactDiv
  obtain ⟨checked, checkedActions, checkedRun, checkedSafe⟩ :=
    program_confined_runs original 0 cols digits [] 0 loaded positive fits
      (by omega) (by simp [zero,digitValue])
  have sameActions := (runs_labelled_unique ran checkedRun).2
  rw [← sameActions] at checkedSafe
  have safe : confines region original.pos acts := by simpa [region, width] using checkedSafe
  have replay := replayConfined region ambient ran safe
  have agree : overlay region original ambient = ambient := by
    refine (Board.mk.injEq ..).mpr ⟨?_,?_⟩
    · funext site
      obtain ⟨u,v⟩ := site
      change (if region (u,v) then original.ink (u,v) else ambient.ink (u,v)) = _
      by_cases inside : region (u,v)
      · have reference : quotientRegion cols.length (u,v) := by
          unfold region DivisionRegion at inside
          unfold quotientRegion
          dsimp at *
          omega
        simp [original, stageReference, reference, ambient, translate,
          Int.sub_eq_add_neg]
      · simp [inside, ambient, translate, Int.add_comm]
    · simp [original, stageReference, pos]; omega
  rw [agree] at replay
  have lifted := InkTranslate.translate_runs_exact head (-20) replay
  rw [show translate head (-20) ambient = input from InkTranslate.translate_inverse head (-20) input] at lifted
  let output := translate head (-20) (overlay region referenceOut ambient)
  obtain ⟨steps, levelEq, rungs⟩ := rungs
  have regionRead (u v : Int) (within : region (u,v)) :
      output.ink (head+u,v-20) = referenceOut.ink (u,v) := by
    change (if region (head+u-head,v-20-(-20)) then _ else _) = _
    rw [show head+u-head = u by omega, show v-20-(-20) = v by omega, ite_eq_left within]
  have frame (u v : Int) (outside : ¬ region (u-head,v+20) ∨ -23 < v) :
      output.ink (u,v) = input.ink (u,v) := by
    change (if region (u-head,v+20) then referenceOut.ink (u-head,v+20)
      else ambient.ink (u-head,v+20)) = input.ink (u,v)
    by_cases inside : region (u-head,v+20)
    · have above := outside.resolve_left (fun h => h inside)
      rw [ite_eq_left inside, upperInk _ _ (by omega)]
      have reference : quotientRegion cols.length (u-head,v+20) := by
        unfold region DivisionRegion at inside
        unfold quotientRegion
        dsimp at *
        omega
      simp [original,stageReference,reference, Int.add_assoc]
    · rw [ite_eq_right inside]
      simp [ambient,translate]
  have atEnd : output.pos = (head+(cols.length : Int),-20-7*(steps : Int)) := by
    simp [output,translate,overlay,atEdge,Int.add_comm]
    omega
  have bottom : ∀ u, region (u,level) →
      output.ink (head+u,-20-7*(steps : Int)) = last.ink (u,level) := by
    intro u inside
    rw [show -20-7*(steps : Int) = level-20 by omega, regionRead u level inside, ink]
  refine ⟨output,acts,steps,quotient,lifted,atEnd,qWidth.trans width.symm,quotientCorrect,?_,frame⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have address : -20-7*(i : Int) = (0-7*(i : Int))-20 := by omega
    have inRegion : region (0,0-7*(i : Int)) := by unfold region DivisionRegion; simp; omega
    rw [address, show head = head+0 by simp, regionRead _ _ inRegion]
    exact rungs i hi 0 (by omega)
  · have address : -20-7*(steps : Int)-7 = (level-7)-20 := by omega
    have inRegion : region (0,level-7) := by unfold region DivisionRegion; simp; omega
    rw [address, show head = head+0 by simp, regionRead _ _ inRegion, ink]
    exact band.blank _ _ (by omega) (by unfold BandSlots; omega)
  · exact (frame head (-13) (Or.inr (by omega))).trans topBlank
  · intro i hi
    have inside : region ((i : Int),level) := by unfold region DivisionRegion; simp; omega
    rw [bottom _ inside]
    have observed := band.remainder i
    have beforeWidth : i < final.length ↔ i < cols.length := by rw [fWidth]
    by_cases isCell : i < cols.length
    · simp [InkDecimal.read, List.getElem?_eq_getElem (beforeWidth.mpr isCell), isCell] at observed ⊢
      exact congrArg Option.isSome observed
    · simp [InkDecimal.read, List.getElem?_eq_none (show final.length ≤ i by omega), isCell] at observed ⊢
      exact observed
  · have inside : region (-1,level) := by unfold region DivisionRegion; simp; omega
    simpa [Int.sub_eq_add_neg, InkDecimal.read] using
      (bottom (-1) inside).trans band.flagMark
  · intro i hi
    have within : region (-2-(i : Int),level+1) := by unfold region DivisionRegion; simp; omega
    rw [show head-2-(i : Int) = head+(-2-(i : Int)) by omega,
      show -19-7*(steps : Int) = (level+1)-20 by omega, regionRead _ _ within, ink]
    exact band.quotientTrack i
  · intro i hi
    have within : region (-2-(i : Int),level-1) := by unfold region DivisionRegion; simp; omega
    rw [show head-2-(i : Int) = head+(-2-(i : Int)) by omega,
      show -21-7*(steps : Int) = (level-1)-20 by omega, regionRead _ _ within, ink]
    exact band.blank _ _ (by omega) (by unfold BandSlots; omega)
  · have within : region (-1,level-1) := by unfold region DivisionRegion; simp; omega
    rw [show head-1 = head+(-1) by omega,
      show -21-7*(steps : Int) = (level-1)-20 by omega, regionRead _ _ within, ink]
    exact band.blank _ _ (by omega) (by unfold BandSlots; omega)

end Grade4.InkExpr
