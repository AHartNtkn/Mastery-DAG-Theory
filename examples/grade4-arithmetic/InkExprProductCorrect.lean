import InkExprProductFerry
import InkExprProductSheet
import InkExprBinary

/-! Multiplication from two live expression stack entries to the exact written product. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkMultiply

theorem multiply_runs {input : Board limits} {width lhs rhs token : Nat}
    {tokens : List Token} {left right : Nat}
    (cue : BinaryCue input width lhs rhs token tokens left right) (positive : 0 < width)
    (rightFits : right < 10^width) (productFits : left*right < 10^width)
    (blankPanel : ∀ u v : Int, anchor width token-2 ≤ u → 16 ≤ v → input.ink (u,v) = none)
    (blankApproach : input.ink (anchor width token,13) = none)
    (blankResult : ∀ i ≤ width, input.ink (anchor width token+(i : Int),2) = none) :
    ∃ output actions, Runs multiply input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ (i : Nat), i ≤ width →
        output.ink (anchor width token+(i : Int),2) = (paddedDigits (left*right) width)[i]?.map digitGlyph) ∧
      (∀ i, lhs ≤ i → i < token → (output.ink (anchor width i,-2)).isSome) ∧
      (∀ p : Site, ¬ SourceMarks width lhs width p → ¬ SourceMarks width rhs width p →
        ((p.2 ≠ 2 ∧ p.2 < 16) ∨ p.1 < anchor width token ∨ anchor width token+2*(width : Int) < p.1) →
        output.ink p = input.ink p) := by
  let x := anchor width token
  let a := paddedDigits left width
  let b := paddedDigits right width
  have aw : a.length = width := paddedDigits_length _ _
  have bw : b.length = width := paddedDigits_length _ _
  have bounded : (width : Int) < pitch width := by simp [pitch]; omega
  obtain ⟨leftBefore,rightBefore,tokenWithin⟩ := cue.positions
  have rightClear (i : Nat) (_ : i < b.length) (p : Site) (f : Digit → Glyph limits)
      (member : multiplierSites x i p = some f) : input.ink p = none := by
    rcases multiplierSupport member with rfl | rfl | rfl <;>
      exact blankPanel _ _ (by omega) (by dsimp [height]; omega)
  obtain ⟨rightBoard, front, gatheredRight, rightPos, rightLoaded, _, rightPopped⟩ :=
    gatherMultiplier_runs rightBefore (by omega : token ≤ tokens.length) (by simpa using bounded)
      cue.rightSource cue.cursor blankApproach rightClear
  have rightLoaded : LoadedPrefix input width rhs b (multiplierSites x) width rightBoard.ink := by
    simpa only [paddedDigits_length] using rightLoaded
  have leftSource := cue.leftAfterRight rightLoaded
    (fun _ _ _ member => by
      rcases multiplierSupport member with rfl | rfl | rfl <;> dsimp [height] <;> omega)
    rightPopped
  have rightOutside (p : Site) (notMark : ¬ SourceMarks width rhs width p)
      (below : p.2 < 18 ∨ p.1 ≠ x) :
      rightBoard.ink p = input.ink p := by
    apply rightLoaded.outside p (by simpa [bw] using notMark)
    intro i _
    cases member : multiplierSites x i p with
    | none => rfl
    | some f =>
      rcases multiplierSupport member with rfl | rfl | rfl <;> dsimp [height] at below <;> omega
  have leftClear (i : Nat) (_ : i < a.length) (p : Site) (f : Digit → Glyph limits)
      (member : multiplicandSites x i p = some f) : rightBoard.ink p = none := by
    rcases multiplicandSupport member with rfl | rfl <;>
      rw [rightOutside _ (by simp [SourceMarks]) (Or.inl (by dsimp; omega))] <;>
      exact blankPanel _ _ (by omega) (by omega)
  have leftBoundary : rightBoard.ink (x-2,16) = none := by
    rw [rightOutside _ (by simp [SourceMarks]) (Or.inl (by dsimp; omega))]
    exact blankPanel _ _ (by omega) (by omega)
  obtain ⟨loaded, middle, gatheredLeft, loadedPos, leftLoaded, rail, popped⟩ :=
    gatherMultiplicand_runs (show lhs < token by omega) (by omega : token ≤ tokens.length)
      (by simpa using bounded) leftSource rightPos leftBoundary leftClear
  have leftLoaded : LoadedPrefix rightBoard width lhs a (multiplicandSites x) width loaded.ink := by
    simpa only [paddedDigits_length] using leftLoaded
  have leftOutside (p : Site) (notMark : ¬ SourceMarks width lhs width p)
      (outside : (p.2 ≠ 16 ∧ p.2 ≠ 17) ∨ p.1 < x ∨ x+2*(width : Int) ≤ p.1) :
      loaded.ink p = rightBoard.ink p := by
    apply leftLoaded.outside p (by simpa [aw] using notMark)
    intro i hi
    have inside : i < width := by simpa [aw] using hi
    cases member : multiplicandSites x i p with
    | none => rfl
    | some f =>
      rcases multiplicandSupport member with rfl | rfl <;> dsimp at outside <;> omega
  obtain ⟨panel, up, elevated, beforeKernel, panelPos⟩ := InkDivide.walkBy_runs north 20 loaded
  have panelCursor : panel.pos = (x,20) := by simp [panelPos, loadedPos, shift, x]
  have panelLoaded : LoadedPrefix rightBoard width lhs a (multiplicandSites x) width panel.ink := by
    rwa [beforeKernel]
  have worksheet := productWorksheet_of_load input rightBoard x width rhs lhs left right positive
    rightLoaded panel panelLoaded blankPanel
  obtain ⟨kernel, body, computed, top, digits, boundary, headers, panelFrame⟩ :=
    productPanel_runs panel x left right width positive rightFits productFits panelCursor worksheet
  let ds := paddedDigits (left*right) width
  have resultWidth : ds.length = width := paddedDigits_length _ _
  have railAfter : Rail kernel width tokens :=
    rail.congr (fun u => by rw [panelFrame u 0 (Or.inr (Or.inl (by omega))), beforeKernel])
  have lowSame (p : Site) (below : p.2 = 13 ∨ p.2 = 2) : kernel.ink p = input.ink p := by
    obtain ⟨u,v⟩ := p
    dsimp at below
    rw [panelFrame u v (Or.inr (Or.inl (by omega))), beforeKernel,
      leftOutside _ (by simp [SourceMarks]; omega) (Or.inl (by dsimp; omega)),
      rightOutside _ (by simp [SourceMarks]; omega) (Or.inl (by dsimp; omega))]
  have ready : ProductResult kernel x width ds 0 := by
    refine ⟨headers, (lowSame (x,13) (Or.inl rfl)).trans blankApproach, (fun i _ => digits i), boundary, ?_, ?_⟩
    · intro i _
      rw [panelFrame _ _ (Or.inr (Or.inr (Or.inl (by omega)))), beforeKernel]
      have high : 21 + height width > 17 := by unfold height; omega
      rw [leftOutside _ (by simp [SourceMarks, height]; omega) (Or.inl (by dsimp; omega))]
      have same (j : Nat) (hj : j < b.length) :
          multiplierSites x j (x+2*(i : Int),21+height width) = none := by
        cases member : multiplierSites x j (x+2*(i : Int),21+height width) with
        | none => rfl
        | some f =>
          rcases multiplierSupport member with eq | eq | eq <;>
            have bad := congrArg Prod.snd eq <;> dsimp [height] at bad <;> omega
      rw [rightLoaded.outside _ (by simp [SourceMarks, height]; omega) same,
        blankPanel _ _ (by omega) (by omega)]
      simp
    · intro i hi
      rw [lowSame _ (Or.inr rfl), blankResult i (by omega)]
      simp
  obtain ⟨output, tail, recovered, atEnd, row, frame⟩ :=
    recoverProduct_runs kernel width token tokens ds railAfter tokenWithin (by rwa [resultWidth])
      (by rwa [resultWidth]) ready
  obtain ⟨actions, ran⟩ := runs_then ⟨front,gatheredRight⟩ (runs_then ⟨middle,gatheredLeft⟩
    (runs_then ⟨up,elevated⟩ (runs_then ⟨body,computed⟩ ⟨tail,recovered⟩)))
  refine ⟨output,actions,ran,atEnd,fun i hi => row i (by omega),?_,?_⟩
  · intro i lo hi
    rw [frame _ (Or.inl (by dsimp [height]; omega)), panelFrame _ _ (Or.inr (Or.inl (by omega))),
      beforeKernel]
    exact popped i lo hi
  · intro p leftOff rightOff outside
    obtain ⟨u,v⟩ := p
    dsimp at outside
    rw [frame (u,v) (by dsimp [x] at *; rw [resultWidth]; dsimp [height]; omega),
      panelFrame u v (by omega), beforeKernel, leftOutside _ leftOff (by dsimp [x] at *; omega)]
    apply rightLoaded.outside _ (by simpa [bw] using rightOff)
    intro i hi
    have inside : i < width := by simpa [bw] using hi
    cases member : multiplierSites x i (u,v) with
    | none => rfl
    | some f =>
      rcases multiplierSupport member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        dsimp [height] at outside <;> omega

end Grade4.InkExpr
