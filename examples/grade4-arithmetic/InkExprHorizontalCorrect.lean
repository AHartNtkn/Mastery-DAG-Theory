import InkExprHorizontalLoad
import InkExprBinary

/-! Addition and subtraction from two live stack values through the written result. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

theorem addSubtract_runs {input : Board limits} {width lhs rhs token : Nat}
    {tokens : List Token} {left right : Nat} (subtract : Bool)
    (cue : BinaryCue input width lhs rhs token tokens left right)
    (leftFits : left < 10^width) (rightFits : right < 10^width)
    (valid : if subtract then right ≤ left else left+right < 10^width)
    (blankPanel : ∀ u v : Int, anchor width token-1 ≤ u → 17 ≤ v → v ≤ 24 →
      input.ink (u,v) = none)
    (blankResult : ∀ i ≤ width, input.ink (anchor width token+(i : Int),2) = none) :
    ∃ output actions, Runs (addSubtract subtract) input (output,true) actions ∧
      output.pos = (anchor width token,0) ∧
      (∀ (i : Nat), i ≤ width →
        output.ink (anchor width token+(i : Int),2) =
          (paddedDigits (if subtract then left-right else left+right) width)[i]?.map digitGlyph) ∧
      (∀ i, lhs ≤ i → i < token → (output.ink (anchor width i,-2)).isSome) ∧
      (∀ site, ¬ gatheredSites width lhs (paddedDigits left width) (anchor width token) 20 site →
        ¬ gatheredSites width rhs (paddedDigits right width) (anchor width token) (addendHeight false subtract) site →
        ((site.2 ≠ 17 ∧ site.2 ≠ 2 ∧ (site.2 < 19 ∨ 24 < site.2)) ∨ site.1 < anchor width token ∨
          anchor width token+(width : Int) < site.1) → output.ink site = input.ink site) := by
  let x := anchor width token
  let y := addendHeight false subtract
  let a := paddedDigits left width
  let b := paddedDigits right width
  have aw : a.length = width := paddedDigits_length _ _
  have bw : b.length = width := paddedDigits_length _ _
  have widthPitch : (width : Int) < pitch width := by simp [pitch]; omega
  have yvalue : y = 18 ∨ y = 21 := by cases subtract <;> decide
  obtain ⟨lhsBefore, rhsBefore, tokenWithin⟩ := cue.positions
  have px : anchor width lhs < anchor width rhs := anchor_strict width cue.positions.1
  have staging (i : Nat) (hi : i ≤ b.length) : input.ink (x+(i : Int),y) = none :=
    blankPanel _ _ (by omega) (by omega) (by omega)
  obtain ⟨withRight, first, ferriedRight, atRight, rightRow, poppedRight, rightFrame⟩ :=
    gatherAddend_runs cue.positions.2.1 (by omega : token ≤ tokens.length) (by rwa [bw])
      false subtract cue.rightSource cue.cursor staging (blankPanel _ _ (by omega) (by omega) (by omega))
  have rightSafe (u v : Int) (other : (u,v) ≠ (anchor width rhs,-2))
      (progress : v ≠ 3 ∨ u < anchor width rhs) (operand : v ≠ y ∨ u < x ∨ x+(width : Int) ≤ u) :
      withRight.ink (u,v) = input.ink (u,v) := by
    apply rightFrame
    simp only [gatheredSites, paddedDigits_length]
    rintro (bad | bad | bad)
    · exact other bad
    · omega
    · omega
  have beforeGap : anchor width lhs+(width : Int) < anchor width rhs := by
    have lower : lhs+1 ≤ rhs := by omega
    have coordinate : anchor width (lhs+1) ≤ anchor width rhs := by
      by_cases eq : lhs+1 = rhs
      · rw [eq]; exact Int.le_refl _
      · exact Int.le_of_lt (anchor_strict width (by omega))
    rw [anchor_succ] at coordinate
    omega
  have leftSource : Source withRight width lhs token tokens a 0 := by
    constructor
    · exact cue.rightSource.rail.congr (fun u => rightSafe u 0 (by simp)
        (Or.inl (by decide)) (Or.inl (by omega)))
    · intro i lo hi
      simpa [rightSafe (anchor width i) (-1) (by simp) (Or.inl (by decide)) (Or.inl (by omega))]
        using cue.completed i lo hi
    · intro i lo hi
      by_cases earlier : i < rhs
      · have distinct : anchor width i ≠ anchor width rhs := by
          have lt := anchor_strict width earlier
          omega
        simpa [rightSafe (anchor width i) (-2) (by simp [distinct])
          (Or.inl (by decide)) (Or.inl (by omega))] using cue.earlier i lo earlier
      · simpa [show lhs < i by omega] using poppedRight i (by omega) hi
    · intro i hi
      rw [rightSafe _ 2 (by simp) (Or.inl (by decide)) (Or.inl (by omega))]
      exact cue.leftValue i (by omega)
    · intro i hi
      rw [rightSafe _ 3 (by simp) (Or.inr (by omega)) (Or.inl (by omega)), cue.leftProgress i (by omega)]
      simp
  have leftBlank (u : Int) (lo : x-1 ≤ u) : withRight.ink (u,20) = none := by
    rw [rightSafe u 20 (by simp) (Or.inl (by decide)) (Or.inl (by omega))]
    exact blankPanel u 20 lo (by decide) (by decide)
  obtain ⟨loaded, second, ferriedLeft, atLeft, leftRow, popped, leftFrame⟩ :=
    gatherAddend_runs (show lhs < token by omega) (by omega : token ≤ tokens.length) (by rwa [aw])
      true subtract leftSource atRight (fun i _ => leftBlank _ (by omega)) (leftBlank _ (by omega))
  have leftSafe (u v : Int) (other : (u,v) ≠ (anchor width lhs,-2))
      (progress : v ≠ 3 ∨ u < anchor width lhs) (operand : v ≠ 20 ∨ u < x ∨ x+(width : Int) ≤ u) :
      loaded.ink (u,v) = withRight.ink (u,v) := by
    apply leftFrame
    simp only [gatheredSites, addendHeight, ite_true, aw]
    rintro (bad | bad | bad)
    · exact other bad
    · omega
    · omega
  obtain ⟨panel, upward, walked, atPanelInk, atPanelPos⟩ :=
    InkDivide.walkBy_runs north 20 loaded
  let columns := paddedColumns left right width
  have length : columns.length = width := paddedColumns_length _ _ _
  have panelRail : Rail panel width tokens :=
    leftSource.rail.congr (fun u => by rw [atPanelInk, leftSafe u 0 (by simp)
      (Or.inl (by decide)) (Or.inl (by decide))])
  have loadedLeft (i : Nat) : panel.ink (x+(i : Int),20) = a[i]?.map digitGlyph := by
    rw [atPanelInk]
    by_cases hi : i ≤ width
    · exact leftRow i (by omega)
    · rw [leftSafe _ _ (by simp) (Or.inl (by decide)) (Or.inr (Or.inr (by omega))),
        leftBlank _ (by omega), List.getElem?_eq_none (by omega)]
      rfl
  have loadedRight (i : Nat) : panel.ink (x+(i : Int),y) = b[i]?.map digitGlyph := by
    rw [atPanelInk, leftSafe _ _ (by simp [show y ≠ -2 by omega])
      (Or.inl (by omega)) (Or.inl (by omega))]
    by_cases hi : i ≤ width
    · exact rightRow i (by simpa using hi)
    · rw [rightSafe _ _ (by simp [show y ≠ -2 by omega]) (Or.inl (by omega))
          (Or.inr (Or.inr (by omega))), blankPanel _ _ (by omega) (by omega) (by omega),
        List.getElem?_eq_none (show b.length ≤ i by omega)]
      rfl
  have horizontal : HorizontalPanel panel x columns subtract := by
    refine ⟨by simp [atPanelPos, atLeft, shift, x], ?_, ?_, ?_⟩
    · intro i
      rw [← Option.map_map, ← List.getElem?_map, show columns.map Prod.fst = a from paddedColumns_left _ _ _]
      exact loadedLeft i
    · intro i
      rw [← Option.map_map, ← List.getElem?_map, show columns.map Prod.snd = b from paddedColumns_right _ _ _]
      exact loadedRight i
    · intro i v hv
      have v_ne : v ≠ y := by cases subtract <;> simp [y, addendHeight] at hv ⊢ <;> omega
      have low : 17 ≤ v := by omega
      have high : v ≤ 24 := by omega
      rw [atPanelInk, leftSafe _ _ (by intro eq; have bad := congrArg Prod.snd eq; dsimp at bad; omega)
          (Or.inl (by omega)) (Or.inl (by omega)),
        rightSafe _ _ (by intro eq; have bad := congrArg Prod.snd eq; dsimp at bad; omega)
          (Or.inl (by omega)) (Or.inl v_ne)]
      exact blankPanel _ _ (by omega) low high
  have frameBelow (u v : Int) (level : v = 17 ∨ v = 2 ∨ (v = 19 ∧ u < x)) :
      panel.ink (u,v) = input.ink (u,v) := by
    have top : v ≠ 20 := by omega
    have low : v ≠ y := by omega
    rw [atPanelInk, leftSafe _ _ (by intro eq; have bad := congrArg Prod.snd eq; dsimp at bad; omega)
        (Or.inl (by omega)) (Or.inl top),
      rightSafe _ _ (by intro eq; have bad := congrArg Prod.snd eq; dsimp at bad; omega)
        (Or.inl (by omega)) (Or.inl low)]
  have kernelValid : if subtract then inputValue Prod.snd columns ≤ inputValue Prod.fst columns
      else inputValue Prod.fst columns+inputValue Prod.snd columns < 10^columns.length := by
    simpa [columns, paddedColumns_leftValue, paddedColumns_rightValue, Nat.mod_eq_of_lt leftFits,
      Nat.mod_eq_of_lt rightFits] using valid
  obtain ⟨output, last, ds, computed, atEnd, digitsLen, written, result, frame⟩ :=
    horizontalResult_runs panel width token tokens columns subtract horizontal panelRail
      cue.positions.2.2 (by rwa [length]) kernelValid
      (by rw [frameBelow _ _ (by omega)]; exact blankPanel _ _ (by omega) (by decide) (by decide))
      (fun i hi => ⟨(frameBelow _ _ (Or.inl rfl)).trans (blankPanel _ _ (by omega) (by decide) (by decide)),
        (frameBelow _ _ (Or.inr (Or.inl rfl))).trans (blankResult i (by omega))⟩)
  have expected : digitValue ds = if subtract then left-right else left+right := by
    simpa [columns, paddedColumns_leftValue, paddedColumns_rightValue, Nat.mod_eq_of_lt leftFits,
      Nat.mod_eq_of_lt rightFits] using result
  have canonical : paddedDigits (if subtract then left-right else left+right) width = ds := by
    rw [← expected, ← length, ← digitsLen, paddedDigits_digitValue]
  obtain ⟨actions, ran⟩ := runs_then ⟨first,ferriedRight⟩ (runs_then ⟨second,ferriedLeft⟩
    (runs_then ⟨upward,walked⟩ ⟨last,computed⟩))
  refine ⟨output,actions,ran,atEnd,?_,?_,?_⟩
  · intro i hi
    rw [canonical]
    exact written i (by omega)
  · intro i lo hi
    rw [frame (anchor width i,-2) (by left; dsimp; omega), atPanelInk]
    exact popped i lo hi
  · intro site leftOff rightOff arithOff
    rw [frame site (by simpa [length] using arithOff), atPanelInk, leftFrame site leftOff,
      rightFrame site rightOff]

end Grade4.InkExpr
