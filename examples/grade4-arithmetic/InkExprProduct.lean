import InkExprMultiply
import InkExprMotion
import InkExprDigits
import InkTranslate

/-! The shared multiplication kernel inside one expression token panel. -/

set_option autoImplicit false

namespace Grade4.InkExpr

open Ink Ink.Procedure InkDecimal InkBand InkMultiply
open InkTranslate (translate)

theorem productPanel_runs (input : Board limits) (x : Int) (left right width : Nat)
    (widthPositive : 0 < width) (rightFits : right < 10^width) (productFits : left*right < 10^width)
    (cursor : input.pos = (x,20))
    (worksheet : OnWorksheet (translate (-x) (-20) input)
      (displayOperands left right 0 width width) width) :
    ∃ output actions, Runs InkMultiply.program input (output,true) actions ∧
      output.pos = (x+2*(width : Int),20+height width) ∧
      (∀ i : Nat, output.ink (x+2*(i : Int),20+height width-3) =
        (paddedDigits (left*right) width)[i]?.map digitGlyph) ∧
      output.ink (x-2,20+height width-3) = none ∧
      (∀ i ≤ width, (output.ink (x,20+height i)).isSome = decide (i < width)) ∧
      (∀ u v : Int, u < x ∨ v < 16 ∨ 20+height width < v ∨ x+2*(width : Int) < u →
        output.ink (u,v) = input.ink (u,v)) := by
  let shifted := translate (-x) (-20) input
  have atOrigin : shifted.pos = (0,0) := by simp [shifted, translate, cursor] <;> omega
  obtain ⟨flat, actions, ran, _, endPos, result, headers, near, exactFrame⟩ :=
    solves_on_worksheet left right 0 width width shifted atOrigin worksheet widthPositive rightFits
      widthPositive (by simpa using productFits)
  let output := translate x 20 flat
  have final : translate x 20 shifted = input := InkTranslate.translate_inverse _ _ _
  have ranOut := InkTranslate.translate_runs_exact x 20 ran
  rw [final] at ranOut
  refine ⟨output,actions,ranOut,?_,?_,?_,?_,?_⟩
  · simp [output, translate, endPos, columnX, Int.add_comm]
  · intro i
    have place : x+2*(i : Int)-x = columnX 0 i := by simp [columnX]; omega
    have row : 20+height width-3-20 = height width-3 := by omega
    simp only [output, translate, place, row]
    simpa [InkDecimal.read, paddedDigits_get] using result.row i
  · have place : x-2-x = -2 := by omega
    have row : 20+height width-3-20 = height width-3 := by omega
    simpa [output, translate, place, row, InkDecimal.read] using result.left
  · intro i hi
    have same : 20+height i-20 = height i := by omega
    by_cases atHeader : i < width <;>
      simpa [output, translate, same, InkDecimal.read, atHeader] using congrArg Option.isSome (headers i hi)
  · intro u v outside
    have localFrame : flat.ink (u-x,v-20) = shifted.ink (u-x,v-20) := by
      by_cases nearSide : u < x ∨ v < 16 ∨ 20+height width < v
      · exact near _ _ (by omega)
      · apply exactFrame
        intro j hj written
        obtain ⟨i, hi, place⟩ := written
        dsimp [columnX, columnXFor, ColumnSpacing.stride, ColumnSpacing.relayY] at place
        omega
    have original : shifted.ink (u-x,v-20) = input.ink (u,v) := by
      simp [shifted, translate]
    exact localFrame.trans original

theorem toProduct_runs (input : Board limits) (x : Int) (count : Nat)
    (pos : input.pos = (x,0))
    (mark : ∀ i ≤ count, (input.ink (x,20+height i)).isSome = decide (i < count)) :
    ∃ output actions, Runs toProduct input (output,true) actions ∧
      output.pos = (x,20+height count) ∧ output.ink = input.ink := by
  obtain ⟨atBottom, front, walked, same, atRow⟩ := InkDivide.walkBy_runs north 20 input
  have start : atBottom.pos = (x,20) := by simp [atRow, pos, shift]
  obtain ⟨output, tail, climbed, atEnd, ink⟩ :=
    strideNorth_runs atBottom x 20 valuePort 7 count start (fun i hi => by
      simpa [same, height] using mark i hi)
  obtain ⟨actions, ran⟩ := runs_then ⟨front,walked⟩ ⟨tail,climbed⟩
  exact ⟨output,actions,ran,by simpa [height] using atEnd,ink.trans same⟩

theorem backFromProduct_runs (input : Board limits) (x : Int) (count : Nat)
    (pos : input.pos = (x,20+height count))
    (mark : ∀ i < count, (input.ink (x,20+height i)).isSome)
    (before : input.ink (x,13) = none) :
    ∃ output actions, Runs backFromProduct input (output,true) actions ∧
      output.pos = (x,0) ∧ output.ink = input.ink := by
  obtain ⟨top, front, lowered, topInk, topPos⟩ := InkDivide.walkBy_runs InkDivide.south 4 input
  have start : top.pos = (x,16+height count) := by simp [topPos, pos, shift]; omega
  have track (j : Nat) (hj : j ≤ count) :
      (top.ink (x+(offset 0 (-3)).val.1,16+height count-(7*j : Nat)+(offset 0 (-3)).val.2)).isSome =
        decide (j < count) := by
    simp only [Int.add_zero, topInk]
    by_cases more : j < count
    · have cell : 16+height count-(7*j : Nat)+(-3) = 20+height (count-1-j) := by
        simp [height]
        omega
      change (input.ink (x,16+height count-(7*j : Nat)+(-3))).isSome = _
      rw [cell]
      simpa [more] using mark (count-1-j) (by omega)
    · have same : j = count := by omega
      subst j
      simp [height, before]
  obtain ⟨bottom, medial, descended, atBottom, bottomInk⟩ :=
    strideSouth_runs top x (16+height count) (offset 0 (-3)) 7 count start track
  obtain ⟨output, tail, returned, outInk, outPos⟩ := InkDivide.walkBy_runs InkDivide.south 16 bottom
  obtain ⟨actions, ran⟩ := runs_then ⟨front,lowered⟩ (runs_then ⟨medial,descended⟩ ⟨tail,returned⟩)
  exact ⟨output,actions,ran,by simp [outPos, atBottom, shift, height],outInk.trans (bottomInk.trans topInk)⟩

end Grade4.InkExpr
