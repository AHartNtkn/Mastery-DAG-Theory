import InkFractionRoutingProof

/-! The whole-number product stages the two inputs to the same reduction strip. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Preparation Ink.Procedure InkDecimal InkBand

private def wholeWidth (i : FractionForm × Nat) :=
  InkMultiply.width i.1.num + InkMultiply.width i.2 + InkMultiply.width i.1.den

private def wholeBands (i : FractionForm × Nat) := InkMultiply.width i.2

private def wholeTop (i : FractionForm × Nat) := origin + InkMultiply.height (wholeBands i)

private theorem whole_sheet (i : FractionForm × Nat) :
    InkMultiply.OnWorksheet (InkTranslate.translate 0 (-origin) (wholeDisplay i))
      (InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (wholeBands i)) (wholeBands i) := by
  intro x y left bottom top
  have h := InkMultiply.width_pos i.2
  have displacement : ¬ y = InkMultiply.height (wholeBands i)+3 := by omega
  simp only [InkTranslate.translate,InkDecimal.read,wholeDisplay,Int.sub_eq_add_neg, Int.neg_neg]
  rw [ite_eq_right (fun covered => displacement (by
    have eq := covered.1
    change y + origin = origin + InkMultiply.height (wholeBands i) + 3 at eq
    omega))]
  simp only [Int.add_neg_cancel_right]
  -- The vertical guide lies west of the multiplication panel. Its other two
  -- rails lie below the worksheet and above its terminal band respectively.
  unfold worksheetRails
  have floor : y+origin ≠ 20 := by change y+30 ≠ 20; omega
  have roof : y+origin ≠ origin + InkMultiply.height (InkMultiply.width i.2) + 4 := by
    change y ≤ InkMultiply.height (InkMultiply.width i.2) at top
    omega
  simp [show x ≠ -10 by omega, floor, roof, show x ≠ -3 by omega] <;> rfl

/-- The exact multiplication used in the whole-number task, including a frame
for unused worksheet locations. -/
theorem whole_product_on_worksheet (i : FractionForm × Nat) (original : Board limits)
    (cursor : original.pos = (0,origin))
    (paper : ∀ x y, routingCells x y → read original x y = read (wholeDisplay i) x y) :
    ∃ out actions, Runs InkMultiply.program original (out,true) actions ∧
      out.pos = (2*(wholeWidth i : Int),wholeTop i) ∧
      InkMultiply.Accumulator (InkTranslate.translate 0 (-origin) out)
        (InkMultiply.height (wholeBands i)) (wholeWidth i) (i.1.num*i.2) ∧
      (∀ u v : Int, (∀ j < wholeBands i,
        ¬ InkMultiply.Writes 0 (InkMultiply.height j) (wholeWidth i) u (v-origin)) →
        read out u v = read original u v) := by
  let b := InkTranslate.translate 0 (-origin) original
  let w := wholeWidth i
  let m := wholeBands i
  have positive : 0 < m := InkMultiply.width_pos i.2
  have width : 0 < w := by
    have := InkMultiply.width_pos i.1.num
    dsimp [w,wholeWidth]
    omega
  have fit : i.1.num*i.2+0 < 10^w := by
    have short := Nat.mul_lt_mul_of_lt_of_lt (InkMultiply.width_bound i.1.num) (InkMultiply.width_bound i.2)
    rw [← Nat.pow_add] at short
    simpa [w,wholeWidth] using Nat.lt_of_lt_of_le short
      (Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) (Nat.le_add_right _ (InkMultiply.width i.1.den)))
  have localCursor : b.pos = (0,0) := by simp [b, InkTranslate.translate, cursor] <;> omega
  have localSheet : InkMultiply.OnWorksheet b
      (InkMultiply.displayOperands i.1.num i.2 0 w m) m := by
    intro x y west below above
    refine Eq.trans ?_ (whole_sheet i x y west below above)
    simpa only [b, InkTranslate.translate, InkDecimal.read, Int.sub_zero] using
      paper x (y - -origin) (.inl (by omega))
  obtain ⟨localOut,acts,ran,_,pos,acc,_,_,frame⟩ :=
    InkMultiply.solves_on_worksheet i.1.num i.2 0 w m b localCursor localSheet
      positive (InkMultiply.width_bound i.2) width fit
  obtain ⟨actions,played⟩ := InkTranslate.translate_runs 0 origin ran
  let out := InkTranslate.translate 0 origin localOut
  have entry : InkTranslate.translate 0 origin b = original := InkTranslate.translate_inverse 0 origin _
  have exit : InkTranslate.translate 0 (-origin) out = localOut := InkTranslate.translate_inverse 0 (-origin) _
  refine ⟨out,actions,entry ▸ played,?_,?_,?_⟩
  · simp [out,InkTranslate.translate,pos,InkMultiply.columnX,wholeTop,m,w,Int.add_comm]
  · rw [exit]
    simpa using acc
  · intro u v safe
    simpa [b,out,InkTranslate.translate,InkDecimal.read] using frame u (v-origin) safe

theorem whole_product_runs (i : FractionForm × Nat) :
    ∃ out actions, Runs InkMultiply.program (wholeDisplay i) (out,true) actions ∧
      out.pos = (2*(wholeWidth i : Int),wholeTop i) ∧
      InkMultiply.Accumulator (InkTranslate.translate 0 (-origin) out)
        (InkMultiply.height (wholeBands i)) (wholeWidth i) (i.1.num*i.2) ∧
      (∀ u v : Int, (∀ j < wholeBands i,
        ¬ InkMultiply.Writes 0 (InkMultiply.height j) (wholeWidth i) u (v-origin)) →
        read out u v = read (wholeDisplay i) u v) :=
  whole_product_on_worksheet i (wholeDisplay i) rfl (fun _ _ _ => rfl)

def paddedDigits (n w : Nat) : List Digit :=
  List.ofFn (fun i : Fin w => InkMultiply.digitAt n i)

theorem paddedDigits_value (n w : Nat) (fits : n < 10^w) :
    digitValue (paddedDigits n w) = n := by
  induction w generalizing n with
  | zero => simp [paddedDigits,digitValue]; simp at fits; omega
  | succ w ih =>
    have step : n / 10 < 10^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using fits
    have tail : (List.ofFn fun i : Fin w => InkMultiply.digitAt n i.succ) = paddedDigits (n/10) w := by
      simp [paddedDigits,InkMultiply.digitAt_succ,Fin.val_succ]
    simp only [paddedDigits,List.ofFn_succ,Fin.val_zero,digitValue]
    rw [tail,ih (n/10) step]
    simpa [InkMultiply.digitAt,units] using Nat.mod_add_div n 10

theorem paddedDigits_read (n w : Nat) (j : Int) :
    inputDigit (paddedDigits n w) j =
      if 0 ≤ j ∧ j < (w : Int) then some (digitGlyph (InkMultiply.digitAt n j.toNat)) else none := by
  by_cases lower : 0 ≤ j
  · by_cases upper : j < (w : Int)
    · simp [paddedDigits,inputDigit,List.getElem?_ofFn,lower,upper,show j.toNat < w by omega]
    · simp [paddedDigits,inputDigit,List.getElem?_ofFn,lower,upper,show ¬ j.toNat < w by omega]
  · simp [inputDigit,lower]

private theorem no_writes_prepared {i : FractionForm × Nat} (u v : Int)
    (away : u < 0 ∨ v < origin-4 ∨ wholeTop i < v ∨ (u % 2 = 1 ∧ v = wholeTop i-3)) :
    ∀ j < wholeBands i,
      ¬InkMultiply.Writes 0 (InkMultiply.height j) (wholeWidth i) u (v-origin) := by
  intro j before written
  obtain ⟨column,_,slot⟩ := written
  dsimp [InkMultiply.height,InkMultiply.columnXFor,
    InkMultiply.ColumnSpacing.stride,InkMultiply.ColumnSpacing.relayY] at slot
  unfold wholeTop InkMultiply.height at away
  rcases away with away | away | away | away <;>
    rcases slot with ⟨pos,timing⟩ | ⟨pos,timing⟩ | ⟨pos,timing⟩ <;> omega

private theorem whole_clear (i : FractionForm × Nat) (x y : Int)
    (below : y ≤ 19) (side : y ≤ 4 ∨ 0 ≤ x) : read (wholeDisplay i) x y = none := by
  have top : 30 ≤ wholeTop i := by unfold wholeTop InkMultiply.height origin; omega
  have absent : y ≠ origin+InkMultiply.height (InkMultiply.width i.2)+3 := by
    change 30 ≤ origin + InkMultiply.height (InkMultiply.width i.2) at top
    omega
  simp [wholeDisplay,absent,InkTranslate.translate,InkDecimal.read,worksheetRails,
    InkMultiply.displayOperands, origin,
    show y-30 ≠ -4 by omega, show y-30 ≠ -3 by omega,
    show ¬ 0 ≤ y-30+4 by omega,show ¬ 0 ≤ y-30+2 by omega,show ¬ 0 ≤ y-30 by omega,
    show ¬ (x = -10 ∧ 5 ≤ y) by omega,show y ≠ 20 by omega,
    show y ≠ 30 + InkMultiply.height (InkMultiply.width i.2)+4 by
      change 30 ≤ 30 + InkMultiply.height (InkMultiply.width i.2) at top; omega,
    show ¬ 30 ≤ y by omega] <;> omega

private def lowerLane (i : FractionForm × Nat) : FerryLane :=
  ⟨false,true,wholeTop i,0,by simp [wholeTop,origin,InkMultiply.height] <;> omega,by decide⟩

private def upperLane (i : FractionForm × Nat) : FerryLane :=
  ⟨true,false,wholeTop i,0,by simp [wholeTop,origin,InkMultiply.height] <;> omega,by decide⟩

private theorem cleanHorizontal (i : FractionForm × Nat) (u : Int) :
    read (wholeDisplay i) u (wholeTop i+4) =
      if -10 ≤ u ∧ u ≤ 0 then some 19 else none := by
  let h := InkMultiply.height (InkMultiply.width i.2)
  have nonnegative : 0 ≤ h := by unfold h InkMultiply.height; omega
  have rail : worksheetRails (30+h) 0 u (30+h+4) =
      if -10 ≤ u ∧ u ≤ 0 then some 19 else none := by
    unfold worksheetRails
    by_cases on : -10 ≤ u ∧ u ≤ 0 <;>
      simp [on,show ¬ 30+h+4 ≤ 30+h by omega,show 30+h+4 ≠ 20 by omega,
        show ¬ u ≤ 0 ∨ u ≤ 0 by omega] <;> simp_all
  have absent : (InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (wholeBands i)).ink
      (u,h+4) = none := by
    change (InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (InkMultiply.width i.2)).ink _ = _
    have eq : InkMultiply.height (InkMultiply.width i.2) = h := rfl
    simp [InkMultiply.displayOperands,eq,show h+4 ≠ -4 by omega,show h+4 ≠ -3 by omega,
      show ¬ h+4+4 ≤ h by omega,show ¬ h+4+2 < h by omega,show ¬ h+4 < h by omega]
  have y : 30+h+4-30 = h+4 := by omega
  have noDen : 30+h+4 ≠ 30+h+3 := by omega
  change read (wholeDisplay i) u (30+h+4) = _
  simp only [wholeDisplay,InkDecimal.read,InkTranslate.translate,origin,Int.sub_zero,y]
  erw [ite_eq_right (fun covered => noDen covered.1),absent]
  exact rail

private theorem cleanVertical_window (i : FractionForm × Nat) (v : Int) (high : v ≤ wholeTop i+1) :
    (read (wholeDisplay i) (-10) v).isSome = decide (5 ≤ v ∧ v ≤ wholeTop i) := by
  have top : 30 ≤ wholeTop i := by unfold wholeTop InkMultiply.height origin; omega
  unfold wholeTop wholeBands origin at top high ⊢
  simp only [wholeDisplay,InkDecimal.read,InkTranslate.translate,origin,Int.sub_zero,
    worksheetRails,InkMultiply.displayOperands]
  simp only [show ¬ (0 : Int) ≤ -10 by decide,and_false,false_and,ite_false,
    show (-10 : Int) ≠ 0 by decide,show (-10 : Int) ≠ 0-3 by decide,true_and]
  by_cases inside : 5 ≤ v ∧ v ≤ 30 + InkMultiply.height (InkMultiply.width i.2)
  · simp [inside]
  · simp [inside,show v ≠ 20 by omega,
      show v ≠ 30 + InkMultiply.height (InkMultiply.width i.2) + 4 by omega]

private theorem whole_denSource (i : FractionForm × Nat) (j : Int) :
    read (wholeDisplay i) (4*j) (wholeTop i+3) =
      inputDigit (paddedDigits i.1.den (wholeWidth i)) j := by
  rw [paddedDigits_read]
  have top : 30 ≤ wholeTop i := by unfold wholeTop InkMultiply.height origin; omega
  have noRail : worksheetRails (wholeTop i) 0 (4*j) (wholeTop i+3) = none := by
    simp [worksheetRails,show ¬ wholeTop i+3 ≤ wholeTop i by omega,show wholeTop i+3 ≠ 20 by omega]
  have above : wholeTop i+3-origin > InkMultiply.height (wholeBands i) := by unfold wholeTop; omega
  have nonnegative : 0 ≤ InkMultiply.height (wholeBands i) := by unfold InkMultiply.height; omega
  have base : (InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (wholeBands i)).ink
      (4*j,wholeTop i+3-origin) = none := by
    simp [InkMultiply.displayOperands,show wholeTop i+3-origin ≠ -4 by omega,
      show wholeTop i+3-origin ≠ -3 by omega,show ¬ wholeTop i+3-origin+4 ≤ InkMultiply.height (wholeBands i) by omega,
      show ¬ wholeTop i+3-origin+2 < InkMultiply.height (wholeBands i) by omega,
      show ¬ wholeTop i+3-origin < InkMultiply.height (wholeBands i) by omega]
  have aligned : (4*j)%4 = 0 := by omega
  have index : (4*j)/4 = j := by omega
  have area : (0 ≤ 4*j ∧ 4*j < 4*(wholeWidth i : Int)) ↔ (0 ≤ j ∧ j < (wholeWidth i : Int)) := by omega
  change (if wholeTop i+3 = wholeTop i+3 ∧ 0 ≤ 4*j ∧ 4*j < 4*(wholeWidth i : Int) ∧ (4*j)%4 = 0 then _
    else ((InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (wholeBands i)).ink
      (4*j-0,wholeTop i+3-origin)).or (worksheetRails (wholeTop i) 0 (4*j) (wholeTop i+3))) = _
  simp [base,noRail,index,aligned,show (0 ≤ 4*j) ↔ 0 ≤ j by omega]

private theorem whole_sent_blank (i : FractionForm × Nat) (j : Nat) (upper : Bool) :
    let x : Int := (if upper then 4 else 2)*(j : Int)+1
    let y := wholeTop i + (if upper then 3 else -3)
    read (wholeDisplay i) x y = none := by
  dsimp only
  let x : Int := (if upper then 4 else 2)*(j : Int)+1
  let y := wholeTop i + (if upper then 3 else -3)
  let h := InkMultiply.height (wholeBands i)
  have near : y-origin = h+(if upper then 3 else -3) := by unfold y wholeTop; omega
  have size : 7 ≤ h := by
    have := InkMultiply.width_pos i.2
    unfold h wholeBands InkMultiply.height
    omega
  have positive : 0 < x := by cases upper <;> simp [x] <;> omega
  have odd : x%2 ≠ 0 := by cases upper <;> simp [x] <;> omega
  have noDen : ¬ (y = wholeTop i+3 ∧ 0 ≤ x ∧ x < 4*(wholeWidth i : Int) ∧ x%4 = 0) := by
    cases upper <;> simp [x,y] <;> omega
  have noRail : worksheetRails (wholeTop i) 0 x y = none := by
    unfold worksheetRails
    simp [show x ≠ -10 by omega,show ¬ x ≤ 0 by omega,show x ≠ -3 by omega]
  change (if _ then _ else _) = none
  change (if y = wholeTop i+3 ∧ 0 ≤ x ∧ x < 4*(wholeWidth i : Int) ∧ x%4 = 0 then _
    else ((InkMultiply.displayOperands i.1.num i.2 0 (wholeWidth i) (wholeBands i)).ink (x-0,y-origin)).or
      (worksheetRails (wholeTop i) 0 x y)) = _
  rw [ite_eq_right noDen,noRail]
  simp [InkMultiply.displayOperands,odd,show x ≠ 0 by omega]

private theorem lower_ready (i : FractionForm × Nat) (b : Board limits)
    (cursor : b.pos = (0,wholeTop i))
    (acc : InkMultiply.Accumulator (InkTranslate.translate 0 (-origin) b)
      (InkMultiply.height (wholeBands i)) (wholeWidth i) (i.1.num*i.2))
    (frame : ∀ u v : Int, routingCells u v → (∀ j < wholeBands i,
        ¬ InkMultiply.Writes 0 (InkMultiply.height j) (wholeWidth i) u (v-origin)) →
        read b u v = read (wholeDisplay i) u v) :
    FerryRows (lowerLane i) (paddedDigits (i.1.num*i.2) (wholeWidth i)) 0 b := by
  have h : 30 ≤ wholeTop i := by unfold wholeTop origin InkMultiply.height; omega
  refine ⟨cursor,?_,?_,?_,?_,?_⟩
  · intro j valid
    simp only [lowerLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride,FerryLane.sourceY,
      Bool.false_eq_true,ite_false,Int.zero_add, ← Int.sub_eq_add_neg]
    rw [paddedDigits_read]
    by_cases nonnegative : 0 ≤ j
    · have exactIndex : (j.toNat : Int) = j := by omega
      have old := acc.row j.toNat
      simp only [InkMultiply.columnX,Int.zero_add] at old
      simpa [InkTranslate.translate,InkDecimal.read,wholeTop,nonnegative,
        exactIndex,show j.toNat < wholeWidth i ↔ j < (wholeWidth i : Int) by omega,Int.add_comm,
        Int.sub_eq_add_neg,Int.add_assoc,Int.add_left_comm] using old
    · have atMinusOne : j = -1 := by omega
      subst j
      simpa [InkTranslate.translate,InkDecimal.read,wholeTop,
        Int.sub_eq_add_neg,Int.add_assoc,Int.add_left_comm,Int.add_comm] using acc.left
  · intro j
    simp only [lowerLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride,FerryLane.sourceY,
      Bool.false_eq_true,ite_false,Int.zero_add, ← Int.sub_eq_add_neg]
    rw [frame _ _ (.inr (.inr (.inr (by unfold wholeTop origin InkMultiply.height; omega))))
          (no_writes_prepared _ _ (.inr (.inr (.inr ⟨by omega,rfl⟩))))]
    simpa [Int.sub_eq_add_neg] using whole_sent_blank i j false
  · intro j
    change read b j (-2) = _
    rw [frame _ _ (.inr (.inr (.inl (by decide)))) (no_writes_prepared _ _ (.inr (.inl (by decide))))]
    rw [whole_clear i j (-2) (by decide) (.inl (by decide))]
    simp [transportedDigit,inputDigit] <;> omega
  · intro u lo hi
    change read b u (wholeTop i+4) = _
    rw [frame _ _ (.inr (.inr (.inr (by unfold wholeTop origin InkMultiply.height; omega))))
          (no_writes_prepared _ _ (.inr (.inr (.inl (by omega))))),cleanHorizontal]
    by_cases inside : -10 ≤ u ∧ u ≤ 0 <;> simp [lowerLane,inside]
  · intro v lo hi
    change (read b (-10) v).isSome = _
    rw [frame _ _ (.inr (.inl rfl)) (no_writes_prepared _ _ (.inl (by decide)))]
    exact cleanVertical_window i v hi

/-- Across all widths, the whole-number worksheet executes multiplication and
physically supplies its unreduced numerator and original denominator to reduction. -/
theorem whole_operands_on_worksheet (i : FractionForm × Nat) (original : Board limits)
    (cursor : original.pos = (0,origin))
    (paper : ∀ x y, routingCells x y → read original x y = read (wholeDisplay i) x y) :
    ∃ out actions, Runs wholeOperandsProgram original (out,true) actions ∧
      UnreducedHandoff out (i.1.num*i.2) i.1.den ∧
      (∀ u v : Int, 0 ≤ u → 0 < v → v ≤ 19 → read out u v = none) := by
  let w := wholeWidth i
  let product := paddedDigits (i.1.num*i.2) w
  let denominator := paddedDigits i.1.den w
  have top : 30 ≤ wholeTop i := by unfold wholeTop origin InkMultiply.height; omega
  obtain ⟨mul,ranMul,multiplied,pos,acc,frameOriginal⟩ :=
    whole_product_on_worksheet i original cursor paper
  have frame (u v : Int) (inside : routingCells u v)
      (safe : ∀ j < wholeBands i, ¬ InkMultiply.Writes 0 (InkMultiply.height j) (wholeWidth i) u (v-origin)) :
      read mul u v = read (wholeDisplay i) u v :=
    (frameOriginal u v safe).trans (paper u v inside)
  have movedAcc : InkMultiply.Accumulator
      (InkTranslate.translate 0 (-origin) (atSite mul (0,wholeTop i)))
      (InkMultiply.height (wholeBands i)) (wholeWidth i) (i.1.num*i.2) :=
    ⟨acc.left,acc.row⟩
  have sourceLower (j : Int) (left : -1 ≤ j) :
      read mul ((lowerLane i).sourceX j) (lowerLane i).sourceY = inputDigit product j := by
    have trial := lower_ready i (atSite mul (0,wholeTop i)) rfl movedAcc
      frame
    exact trial.source j left
  obtain ⟨moves,moved⟩ := source_rewind (lowerLane i) product mul w
    (by simp [product,paddedDigits]) sourceLower
  have atMul : atSite mul ((lowerLane i).sourceX w,(lowerLane i).top) = mul := by
    apply Board.mk.injEq .. |>.mpr
    exact ⟨rfl,by simpa [lowerLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride,w] using pos.symm⟩
  rw [atMul] at moved
  let rewound := atSite mul (0,wholeTop i)
  have ready := lower_ready i rewound rfl movedAcc frame
  obtain ⟨num,actsNum,copiedNum,atHome,numRow,afterNum⟩ := ferry_rewind_runs ready
  have keep (u v : Int) (outside : v ≠ -2) (plane : v ≠ wholeTop i-3) :
      read num u v = read mul u v := by
    exact afterNum (u,v) outside (fun j eq => plane (by
      have equal := congrArg Prod.snd eq
      simpa [lowerLane,FerryLane.sourceY,Int.sub_eq_add_neg] using equal))
  have upperReady : FerryRows (upperLane i) denominator 0 num := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa [lowerLane,upperLane,FerryLane.sourceX,FerryLane.base] using atHome
    · intro j left
      simp [upperLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride,FerryLane.sourceY]
      rw [keep _ _ (by omega) (by omega),
        frame _ _ (.inr (.inr (.inr (by unfold wholeTop origin InkMultiply.height; omega))))
          (no_writes_prepared _ _ (.inr (.inr (.inl (by omega)))))]
      exact whole_denSource i j
    · intro j
      simp [upperLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride,FerryLane.sourceY]
      rw [keep _ _ (by omega) (by omega),
        frame _ _ (.inr (.inr (.inr (by unfold wholeTop origin InkMultiply.height; omega))))
          (no_writes_prepared _ _ (.inr (.inr (.inl (by omega)))))]
      exact whole_sent_blank i j true
    · intro x
      change read num x 0 = _
      rw [keep _ _ (by omega) (by omega),frame _ _ (.inr (.inr (.inl (by decide)))) (no_writes_prepared _ _ (.inr (.inl (by decide)))),
        whole_clear i x 0 (by decide) (.inl (by decide))]
      simp [transportedDigit,inputDigit] <;> omega
    · intro u lo hi
      change read num u (wholeTop i+4) = _
      rw [keep _ _ (by omega) (by omega),
        frame _ _ (.inr (.inr (.inr (by unfold wholeTop origin InkMultiply.height; omega))))
          (no_writes_prepared _ _ (.inr (.inr (.inl (by omega))))), cleanHorizontal]
      by_cases inside : -10 ≤ u ∧ u ≤ 0 <;> simp [upperLane,inside]
    · intro v lo hi
      change (read num (-10) v).isSome = _
      have same : read num (-10) v = read mul (-10) v := by
        apply afterNum (-10,v) (by change 4 ≤ v at lo; change v ≠ -2; omega)
        intro j eq
        have hx := congrArg Prod.fst eq
        simp [lowerLane,FerryLane.sourceX,FerryLane.base,FerryLane.stride] at hx
        omega
      rw [same,frame _ _ (.inr (.inl rfl)) (no_writes_prepared _ _ (.inl (by decide)))]
      exact cleanVertical_window i v hi
  obtain ⟨den,actsDen,copiedDen,both,afterDen⟩ := ferry_runs upperReady
  have keepDen (u v : Int) (outside : v ≠ 0) (plane : v ≠ wholeTop i+3) :
      read den u v = read num u v := by
    exact afterDen (u,v) outside (fun j eq => plane (by
      have equal := congrArg Prod.snd eq
      simpa [upperLane,FerryLane.sourceY] using equal))
  have fullyTransported (ds : List Digit) (x : Int) :
      transportedDigit ds ds.length x = inputDigit ds x := by
    by_cases inside : x < (ds.length : Int)
    · simp [transportedDigit,inside]
    · have beyond : ds.length ≤ x.toNat := by omega
      simp [transportedDigit,inside,inputDigit,List.getElem?_eq_none beyond]
  have upperRow (x : Int) : read den x (-2) = transportedDigit product product.length x := by
    rw [keepDen _ _ (by omega) (by omega),fullyTransported]
    exact numRow x
  have lowerRow (x : Int) : read den x 0 = inputDigit denominator x := by
    have original := both.destination x
    change read den x 0 = _ at original
    simpa only [fullyTransported] using original
  have remainingClear (u v : Int) (below : v ≤ 19) (side : v ≤ 4 ∨ 0 ≤ u)
      (high : v ≠ -2) (low : v ≠ 0) : read den u v = none := by
    rw [keepDen _ _ low (by omega),keep _ _ high (by omega),
      frame _ _ (.inr (.inr (.inl (by unfold origin; omega))))
        (no_writes_prepared _ _ (.inr (.inl (by change v < 26; omega))))]
    exact whole_clear i u v below side
  have productValue : digitValue product = i.1.num*i.2 := by
    apply paddedDigits_value
    have short := Nat.mul_lt_mul_of_lt_of_lt (InkMultiply.width_bound i.1.num) (InkMultiply.width_bound i.2)
    rw [← Nat.pow_add] at short
    exact Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) (by unfold w wholeWidth; omega))
  have denValue : digitValue denominator = i.1.den := by
    apply paddedDigits_value
    exact Nat.lt_of_lt_of_le (InkMultiply.width_bound i.1.den)
      (Nat.pow_le_pow_right (by decide) (by unfold w wholeWidth; omega))
  obtain ⟨out,fin,finished,handoff,unchanged⟩ := finish_handoff (l := upperLane i)
    rfl both product denominator upperRow
    (by simp [product,denominator,paddedDigits]) (denValue.symm ▸ i.1.den_pos) lowerRow
    (fun u v below high low => remainingClear u v (by omega) (.inl below) high low)
  have finalRun : ∃ actions, Runs wholeOperandsProgram original (out,true) actions := by
    unfold wholeOperandsProgram
    apply seq_cons_runs ⟨ranMul,multiplied⟩
    apply seq_cons_runs (show ∃ actions, Runs (rewindProduct false) mul (rewound,true) actions from ⟨moves,moved⟩)
    change ∃ actions, Runs (append (append (ferry false true) (rewindProduct false))
      (append (ferry true false) finishOperands)) rewound (out,true) actions
    apply runs_then ⟨actsNum,copiedNum⟩
    exact runs_then ⟨actsDen,copiedDen⟩ ⟨fin,finished⟩
  obtain ⟨actions,run⟩ := finalRun
  refine ⟨out,actions,run,?_,?_⟩
  · simpa [productValue,denValue] using handoff
  · intro u v east above below
    exact (unchanged u v (by omega) (by omega)).trans
      (remainingClear u v below (.inr east) (by omega) (by omega))

theorem whole_operands_runs (i : FractionForm × Nat) :
    ∃ out actions, Runs wholeOperandsProgram (wholeDisplay i) (out,true) actions ∧
      UnreducedHandoff out (i.1.num*i.2) i.1.den ∧
      (∀ u v : Int, 0 ≤ u → 0 < v → v ≤ 19 → read out u v = none) :=
  whole_operands_on_worksheet i (wholeDisplay i) rfl (fun _ _ _ => rfl)

end Grade4.InkFractionArithmetic
