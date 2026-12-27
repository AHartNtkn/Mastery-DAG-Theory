import InkExprDivisionSheet
import InkExprQuotientFerry
import InkExprBinary

/-! Exact division from the expression operand stack to the written quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (DivisionRegion walkBy south)

theorem divide_runs {input : Board limits} {width lhs rhs token : Nat}
    {tokens : List Token} {left right quotient : Nat}
    (cue : BinaryCue input width lhs rhs token tokens left right)
    (positiveWidth : 0 < width) (leftFits : left < 10^width) (rightFits : right < 10^width)
    (positive : 0 < right) (room : 10*right ≤ 10^width) (exactDiv : left = quotient*right)
    (blankPanel : ∀ u v : Int, anchor width token-(width : Int)-3 ≤ u → v ≤ -10 →
      input.ink (u,v) = none)
    (blankResult : ∀ i ≤ width, input.ink (anchor width token+(i : Int),2) = none) :
    ∃ output actions, Runs divide input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ (i : Nat), i ≤ width →
        output.ink (anchor width token+(i : Int),2) = (paddedDigits quotient width)[i]?.map digitGlyph) ∧
      (∀ i, lhs ≤ i → i < token → (output.ink (anchor width i,-2)).isSome) ∧
      (∀ p : Site, ¬ SourceMarks width lhs width p → ¬ SourceMarks width rhs width p →
        ((p.2 ≠ 2 ∧ -10 < p.2) ∨ (p.2 = 2 ∧ p.1 < anchor width token) ∨
          p.1 < anchor width token-(width : Int)-3 ∨
          anchor width token+(width : Int) < p.1) → output.ink p = input.ink p) := by
  let x := anchor width token
  let a := paddedDigits left width
  let b := paddedDigits right width
  have aw : a.length = width := paddedDigits_length _ _
  have bw : b.length = width := paddedDigits_length _ _
  have distance : (width : Int) < pitch width := by simp [pitch]; omega
  obtain ⟨beforeL,beforeR,tokenBound⟩ := cue.positions
  have rightFresh (i : Nat) (hi : i < b.length) (p : Site) (f : Digit → Glyph limits)
      (member : divisorSites x i p = some f) : input.ink p = none := by
    rcases divisorSupport member with rfl | rfl | rfl <;> exact blankPanel _ _ (by omega) (by omega)
  obtain ⟨rightBoard, front, rightGather, rightPos, rightLoaded, _, rightPopped⟩ :=
    gatherDivisor_runs beforeR (by omega : token ≤ tokens.length) (by simpa using distance)
      cue.rightSource cue.cursor ⟨blankPanel _ _ (by omega) (by omega), blankPanel _ _ (by omega) (by omega)⟩
      rightFresh
  have divRow : LoadedPrefix input width rhs b (divisorSites x) width rightBoard.ink := by
    simpa only [paddedDigits_length] using rightLoaded
  have leftSource := cue.leftAfterRight divRow
    (fun _ _ _ h => by rcases divisorSupport h with rfl | rfl | rfl <;> dsimp <;> omega) rightPopped
  have divisorMark (p : Site) (outside : ¬ SourceMarks width rhs width p)
      (safe : ∀ i < width, divisorSites x i p = none) : rightBoard.ink p = input.ink p :=
    divRow.outside p (by simpa [bw] using outside) (fun i hi => safe i (by omega))
  have ruler (i : Nat) (hi : i ≤ width) :
      (rightBoard.ink (x-2-(i : Int),-10)).isSome = decide (i < width) := by
    by_cases inside : i < width
    · simpa [inside] using congrArg Option.isSome
        (divRow.destination i (by omega : i < b.length) _ (fun _ => digitGlyph 1) (by simp [divisorSites]))
    · have clear : ∀ j < width, divisorSites x j (x-2-(i : Int),-10) = none := by
        intro j hj
        simp [divisorSites, show (i : Int) ≠ (j : Int) by omega]
      rw [divisorMark _ (by simp [SourceMarks]) clear, blankPanel _ _ (by omega) (by omega)]
      simp [inside]
  have rulerEdge : rightBoard.ink (x-1,-10) = none := by
    rw [divisorMark _ (by simp [SourceMarks]) (fun i _ => by simp [divisorSites]; omega)]
    exact blankPanel _ _ (by omega) (by omega)
  have leftFresh (i : Nat) (hi : i < a.length) (p : Site) (f : Digit → Glyph limits)
      (member : dividendSites x width i p = some f) : rightBoard.ink p = none := by
    rw [dividendSupport member]
    rw [divisorMark _ (by simp [SourceMarks]) (fun j _ => by simp [divisorSites]; omega)]
    exact blankPanel _ _ (by omega) (by omega)
  obtain ⟨loaded, medial, leftGather, leftPos, leftLoaded, rail, popped⟩ :=
    gatherDividend_runs (show lhs < token by omega) (by omega : token ≤ tokens.length)
      (by simpa [aw] using distance) aw leftSource rightPos ruler rulerEdge leftFresh
  have leftRow : LoadedPrefix rightBoard width lhs a (dividendSites x width) width loaded.ink := by
    simpa only [aw] using leftLoaded
  obtain ⟨panel, dropped, positioned, panelInk, panelPos⟩ := InkDivide.walkBy_runs south 20 loaded
  have atPanel : panel.pos = (x,-20) := by simp [panelPos, leftPos, shift, x]
  have loadedAfter : LoadedPrefix rightBoard width lhs a (dividendSites x width) width panel.ink := by
    rwa [panelInk]
  let cols := paddedColumns 0 right width
  have colWidth : cols.length = width := paddedColumns_length _ _ _
  have actual := divisionWorksheet_of_load input rightBoard panel x width rhs lhs left right divRow loadedAfter
    (fun u v lo hi => blankPanel u v lo (by omega))
  have total : inputValue Prod.snd cols = right := by
    simpa [cols, Nat.mod_eq_of_lt rightFits] using paddedColumns_rightValue 0 right width
  have dividendValue : digitValue a.reverse.reverse = left := by
    simp [a, paddedDigits_value, Nat.mod_eq_of_lt leftFits]
  have lhsValue : inputValue Prod.fst cols = 0 := by simp [cols, paddedColumns_leftValue]
  have panelClear (p : Site) (notLeft : ¬ SourceMarks width lhs width p)
      (notRight : ¬ SourceMarks width rhs width p)
      (same₁ : ∀ i < width, dividendSites x width i p = none)
      (same₂ : ∀ i < width, divisorSites x i p = none) : panel.ink p = input.ink p := by
    rw [panelInk, leftRow.outside p (by simpa [aw] using notLeft) (fun i hi => same₁ i (by omega))]
    exact divisorMark p notRight same₂
  have atTop : panel.ink (x,-13) = none := by
    rw [panelClear _ (by simp [SourceMarks]) (by simp [SourceMarks])
      (fun i _ => by simp [dividendSites]) (fun i _ => by simp [divisorSites])]
    exact blankPanel _ _ (by omega) (by omega)
  obtain ⟨kernel, body, steps, digits, ranKernel, atKernel, digitWidth, result, state, frame⟩ :=
    exactPanel_runs panel x cols a.reverse atPanel
      (by simpa [colWidth, cols, a] using actual)
      (by simp [colWidth, aw]) (by simp [aw, positiveWidth]) lhsValue
      (by rwa [total]) (by rwa [total,colWidth])
      (by rw [total,dividendValue,exactDiv]; exact ⟨quotient,Nat.mul_comm _ _⟩) atTop
  have digitWidth' : digits.length = width := digitWidth.trans colWidth
  have quotientVal : digitValue digits = quotient := by
    rw [total, dividendValue, exactDiv] at result
    exact Nat.eq_of_mul_eq_mul_right positive result
  have canonical : paddedDigits quotient width = digits := by
    rw [← quotientVal, ← digitWidth', paddedDigits_digitValue]
  have state' : QuotientPanel kernel x width steps digits := by simpa [colWidth] using state
  have keepSyntax (u v : Int) (syntaxRow : v = 0 ∨ v = 2) : kernel.ink (u,v) = input.ink (u,v) := by
    rw [frame _ _ (Or.inr (by omega))]
    apply panelClear
    · rcases syntaxRow with rfl | rfl <;> simp [SourceMarks]
    · rcases syntaxRow with rfl | rfl <;> simp [SourceMarks]
    · intro i _
      rcases syntaxRow with rfl | rfl <;> simp [dividendSites]
    · intro i _
      rcases syntaxRow with rfl | rfl <;> simp [divisorSites]
  have rail' : Rail kernel width tokens := cue.rightSource.rail.congr (fun u => keepSyntax u 0 (Or.inl rfl))
  obtain ⟨output, tail, recovered, atEnd, row, recoveredFrame⟩ :=
    divideFinish_runs kernel width token steps tokens digits rail' tokenBound (by rwa [digitWidth'])
      (by rwa [colWidth] at atKernel) state'
      (fun i hi => (keepSyntax _ 2 (Or.inr rfl)).trans (blankResult i (by omega)))
  obtain ⟨setup, setupRan⟩ := runs_then ⟨front,rightGather⟩
    (runs_then ⟨medial,leftGather⟩ ⟨dropped,positioned⟩)
  obtain ⟨actions, ran⟩ := runs_then ⟨setup,setupRan⟩
    (runs_then ⟨body,ranKernel⟩ ⟨tail,recovered⟩)
  refine ⟨output,actions,ran,atEnd,?_,?_,?_⟩
  · intro i hi
    rw [canonical]
    exact row i (by omega)
  · intro i lo hi
    rw [recoveredFrame _ (Or.inl (by dsimp [divisionBottom]; omega)),
      frame _ _ (Or.inr (by omega)), panelInk]
    exact popped i lo hi
  · intro p noLeft noRight outside
    obtain ⟨u,v⟩ := p
    dsimp at outside
    have kernelSafe : ¬ DivisionRegion cols.length cols.length 0 (u-x,v+20) ∨ -23 < v := by
      unfold DivisionRegion
      rw [colWidth]
      dsimp
      omega
    rw [recoveredFrame (u,v) (by dsimp [divisionBottom,x] at *; omega), frame _ _ kernelSafe]
    apply panelClear _ noLeft noRight
    · intro i hi
      cases visible : dividendSites x width i (u,v) with
      | none => rfl
      | some f =>
        have chosen := dividendSupport visible
        have coord := congrArg Prod.fst chosen
        have level := congrArg Prod.snd chosen
        dsimp at coord level
        omega
    · intro i hi
      cases visible : divisorSites x i (u,v) with
      | none => rfl
      | some f =>
        rcases divisorSupport visible with h | h | h <;>
          have coord := congrArg Prod.fst h <;> have level := congrArg Prod.snd h <;>
            dsimp at coord level <;> omega

end Grade4.InkExpr
