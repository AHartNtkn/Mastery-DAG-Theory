import InkFractionDenominatorProof
import InkFractionWholeProof

/-! Connect the canonical two-fraction arithmetic to the routed worksheet. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkFractionNumerator (Operation ResultRow sumValue)

abbrev modelBands := InkFractionCompare.bands
abbrev modelWidth := InkFractionCompare.columns
def worksheetTop (i : FractionForm × FractionForm) : Int := origin + InkMultiply.height (modelBands i)

private theorem worksheet_separation (i : FractionForm × FractionForm) :
    4*(modelWidth i : Int)+13 ≤ panelX i := by
  have narrow := Nat.le_max_left (modelWidth i + 1) (2*modelBands i)
  have wide : modelWidth i+1 ≤ panelWidth i := narrow
  unfold panelX
  omega

private theorem numeratorSheet (i : FractionForm × FractionForm) :
    InkFractionCompare.OnWorksheet i (InkTranslate.translate 0 (-origin) (display i)) := by
  intro u v west east below above
  have sep := worksheet_separation i
  change u ≤ 4*(modelWidth i : Int)+6 at east
  change v ≤ InkMultiply.height (modelBands i)+3 at above
  have outsidePanel : ¬ panelX i ≤ u := by omega
  have floor : v+origin ≠ 20 := by change v+30 ≠ 20; omega
  have roof : v+origin ≠ worksheetTop i+4 := by unfold worksheetTop; omega
  have noRail : worksheetRails (worksheetTop i) (panelX i) u (v+origin) = none := by
    simp [worksheetRails,show u ≠ -10 by omega,floor,roof,show u ≠ panelX i-3 by omega]
  have vertical : v-(-origin) = v+origin := by omega
  simp [InkTranslate.translate,InkDecimal.read,display,← worksheetTop.eq_def,
    outsidePanel,vertical,noRail]

/-- On the actual displayed worksheet, the paired multiplication and numerator
combination run with the complete fixed route and denominator panel present. -/
theorem numerator_on_routing_worksheet (i : FractionForm × FractionForm) (op : Operation)
    (original : Board limits) (cursor : original.pos = (0,origin))
    (paper : ∀ x y, routingCells x y → read original x y = read (display i) x y)
    (nonnegative : op = .subtract → i.2.num*i.1.den ≤ i.1.num*i.2.den) :
    ∃ out actions ds,
      Runs (InkFractionNumerator.numeratorProgram op) original (out,true) actions ∧
      ResultRow out (worksheetTop i) (modelWidth i) (sumValue op (i.1.num*i.2.den) (i.2.num*i.1.den)) ds ∧
      (∀ x y : Int, let v := y-origin
        let top := InkMultiply.height (modelBands i)
        (x < 0 ∨ 4*(modelWidth i : Int) < x ∨ (v = top+3 ∧ x%4 = 1) ∨
          (v ≠ top-1 ∧ v ≠ top+1 ∧ v ≠ top+2 ∧ v ≠ top+3)) →
        (∀ j < modelBands i, ¬ InkFractionCompare.bandWrites (InkMultiply.height j) (modelWidth i) x v) →
        read out x y = read original x y) ∧
      (∀ x : Int, x < 0 ∨ 4*(modelWidth i : Int) < x ∨ x%4 = 1 →
        read out x (worksheetTop i+3) = read original x (worksheetTop i+3)) := by
  let input := InkTranslate.translate 0 (-origin) original
  have localCursor : input.pos = (0,0) := by simp [input, InkTranslate.translate, cursor] <;> omega
  have localSheet : InkFractionCompare.OnWorksheet i input := by
    intro x y west east below above
    refine Eq.trans ?_ (numeratorSheet i x y west east below above)
    simpa only [input, InkTranslate.translate, InkDecimal.read, Int.sub_zero] using
      paper x (y - -origin) (.inl west)
  obtain ⟨mid,trace,ds,ran,row,frame,above⟩ :=
    InkFractionNumerator.numerator_on_worksheet op i input localCursor localSheet nonnegative
  let out := InkTranslate.translate 0 origin mid
  have verticalEq : worksheetTop i+3-origin = InkMultiply.height (modelBands i)+3 := by unfold worksheetTop; omega
  obtain ⟨actions,executed⟩ := InkTranslate.translate_runs 0 origin ran
  have entry : InkTranslate.translate 0 origin input = original := InkTranslate.translate_inverse 0 origin _
  refine ⟨out,actions,ds,entry ▸ executed,?_,?_,?_⟩
  · refine ⟨?_,row.size,?_,row.value_eq⟩
    · simp [out,InkTranslate.translate,row.cursor,worksheetTop,Int.add_comm]
    · intro j inside
      have ink := row.written j inside
      change mid.ink (_,worksheetTop i+3-origin) = _
      rw [verticalEq]
      exact ink
  · intro x y localY top combine product
    simpa [input,out,InkTranslate.translate,InkDecimal.read] using frame x (y-origin) combine product
  · intro x outside
    have toGlobal : InkMultiply.height (modelBands i)+3+origin = worksheetTop i+3 := by unfold worksheetTop; omega
    simpa [input,out,InkTranslate.translate,InkDecimal.read,verticalEq,toGlobal] using above x outside

theorem worksheet_numerator_runs (i : FractionForm × FractionForm) (op : Operation)
    (nonnegative : op = .subtract → i.2.num*i.1.den ≤ i.1.num*i.2.den) :
    ∃ out actions ds,
      Runs (InkFractionNumerator.numeratorProgram op) (display i) (out,true) actions ∧
      ResultRow out (worksheetTop i) (modelWidth i) (sumValue op (i.1.num*i.2.den) (i.2.num*i.1.den)) ds ∧
      (∀ x y : Int, let v := y-origin
        let top := InkMultiply.height (modelBands i)
        (x < 0 ∨ 4*(modelWidth i : Int) < x ∨ (v = top+3 ∧ x%4 = 1) ∨
          (v ≠ top-1 ∧ v ≠ top+1 ∧ v ≠ top+2 ∧ v ≠ top+3)) →
        (∀ j < modelBands i, ¬ InkFractionCompare.bandWrites (InkMultiply.height j) (modelWidth i) x v) →
        read out x y = read (display i) x y) ∧
      (∀ x : Int, x < 0 ∨ 4*(modelWidth i : Int) < x ∨ x%4 = 1 →
        read out x (worksheetTop i+3) = read (display i) x (worksheetTop i+3)) :=
  numerator_on_routing_worksheet i op (display i) rfl (fun _ _ _ => rfl) nonnegative

private theorem top_notnegative (i : FractionForm × FractionForm) :
    30 ≤ worksheetTop i := by unfold worksheetTop origin InkMultiply.height; omega

private theorem worksheet_display_above (i : FractionForm × FractionForm) (x : Int) :
    read (display i) x (worksheetTop i+3) = none := by
  have top := top_notnegative i
  let h := InkMultiply.height (modelBands i)
  have shiftBack : worksheetTop i+3-origin = h+3 := by unfold worksheetTop; omega
  have hPositive : 0 ≤ h := by unfold h InkMultiply.height; omega
  have rail : worksheetRails (worksheetTop i) (panelX i) x (worksheetTop i+3) = none := by
    simp [worksheetRails, show ¬ worksheetTop i+3 ≤ worksheetTop i by omega,
      show worksheetTop i+3 ≠ 20 by omega]
  have right : (InkMultiply.displayOperands 0 0 0 (panelWidth i) (modelBands i)).ink
      (x-panelX i,h+3) = none := by
    have heq : InkMultiply.height (modelBands i) = h := rfl
    simp [InkMultiply.displayOperands,heq,show h+3 ≠ -4 by omega,show h+3 ≠ -3 by omega,
      show ¬ h+3+4 ≤ h by omega,show ¬ h+3+2 < h by omega,show ¬ h+3 < h by omega]
  have left : (InkFractionCompare.display i).ink (x,h+3) = none := by
    have heq : 7*(modelBands i : Int) = h := rfl
    simp [InkFractionCompare.display,InkFractionCompare.displayCell,heq,show h+3 ≠ -4 by omega,show h+3 ≠ -3 by omega,
      show ¬ h+3+4 ≤ h by omega,show ¬ h+3+2 < h by omega,show ¬ h+3 < h by omega,show h+3 ≠ h-2 by omega]
  simp [display,InkDecimal.read,InkTranslate.translate,← worksheetTop.eq_def,shiftBack,rail,
    show ¬ worksheetTop i+3 < worksheetTop i by omega,show worksheetTop i+3 ≠ origin-4 by omega,right,left]

private theorem worksheet_display_clear (i : FractionForm × FractionForm) (x y : Int)
    (below : y ≤ 19) (side : y ≤ 4 ∨ 0 ≤ x) : read (display i) x y = none := by
  have top := top_notnegative i
  have sep := worksheet_separation i
  have yLow : y-origin < -4 := by change y-30 < -4; omega
  have belowOrigin : ¬ origin ≤ y := by change ¬ 30 ≤ y; omega
  have noRail : worksheetRails (worksheetTop i) (panelX i) x y = none := by
    have absent : ¬ (x = -10 ∧ 5 ≤ y) := by omega
    simp [worksheetRails,absent,show y ≠ 20 by omega,show y ≠ worksheetTop i+4 by omega,
      show ¬ origin ≤ y by change ¬ 30 ≤ y; omega] <;> omega
  have right : (InkMultiply.displayOperands 0 0 0 (panelWidth i) (modelBands i)).ink
      (x-panelX i,y-origin) = none := by
    simp [InkMultiply.displayOperands,show y-origin ≠ -4 by omega,show y-origin ≠ -3 by omega,
      show ¬ 0 ≤ y-origin+4 by omega,show ¬ 0 ≤ y-origin+2 by omega,show ¬ 0 ≤ y-origin by omega,belowOrigin]
  have left : (InkFractionCompare.display i).ink (x,y-origin) = none := by
    have h : 0 ≤ 7*(InkFractionCompare.bands i : Int) := by omega
    simp [InkFractionCompare.display,InkFractionCompare.displayCell,show y-origin ≠ -4 by omega,
      show y-origin ≠ -3 by omega,show ¬ 0 ≤ y-origin+4 by omega,show ¬ 0 ≤ y-origin+2 by omega,
      show ¬ 0 ≤ y-origin by omega,show y-origin ≠ 7*(modelBands i : Int)-2 by omega,belowOrigin]
  simp [display,InkDecimal.read,InkTranslate.translate,← worksheetTop.eq_def,noRail,
    show ¬ origin ≤ y by change ¬ 30 ≤ y; omega,show y ≠ origin-4 by change y ≠ 26; omega,right,left]

/-- Ordinary raw headers, transport guides and unstarted panel cells remain
outside the written numerator footprint. -/
def NumeratorFrame (i : FractionForm × FractionForm) (b : Board limits) : Prop :=
  ∀ x y : Int, routingCells x y → let v := y-origin
    let top := InkMultiply.height (modelBands i)
    (x < 0 ∨ 4*(modelWidth i : Int) < x ∨ (v = top+3 ∧ x%4 = 1) ∨
      (v ≠ top-1 ∧ v ≠ top+1 ∧ v ≠ top+2 ∧ v ≠ top+3)) →
    (∀ j < modelBands i, ¬ InkFractionCompare.bandWrites (InkMultiply.height j) (modelWidth i) x v) →
    read b x y = read (display i) x y

private theorem frame_clear {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (x y : Int) (below : y ≤ 19) (side : y ≤ 4 ∨ 0 ≤ x) :
    read b x y = none := by
  have h := top_notnegative i
  have tooLow : y-origin < InkMultiply.height (modelBands i)-1 := by
    unfold worksheetTop at h
    change y-30 < InkMultiply.height (modelBands i)-1
    change 30 ≤ 30 + InkMultiply.height (modelBands i) at h
    omega
  rw [frame x y (.inr (.inr (.inl (by unfold origin; omega)))) (.inr (.inr (.inr (by omega)))) ?_]
  · exact worksheet_display_clear i x y below side
  · intro j prior present
    have bound := (InkFractionCompare.localBandWrites prior present).2.2.1
    change -4 ≤ y-30 at bound
    omega


private theorem rawOutside (i : FractionForm × FractionForm) (x y : Int)
    (outside : x < 0 ∨ 4*(modelWidth i : Int) ≤ x ∨ y < -4) :
    read (InkFractionCompare.display i) x y = none := by
  have columnsPositive : 0 < modelWidth i := by
    have := InkMultiply.width_pos i.1.num
    unfold modelWidth InkFractionCompare.columns
    omega
  change x < 0 ∨ 4*(InkFractionCompare.columns i : Int) ≤ x ∨ y < -4 at outside
  change 0 < InkFractionCompare.columns i at columnsPositive
  simp [InkFractionCompare.display,InkFractionCompare.displayCell,InkDecimal.read]
  repeat' split <;> try omega
  all_goals rfl

private theorem readLeft (i : FractionForm × FractionForm) (x y : Int) (away : x < panelX i) :
    read (display i) x y = (read (InkFractionCompare.display i) x (y-origin)).or
      (worksheetRails (worksheetTop i) (panelX i) x y) := by
  simp [display,InkDecimal.read,InkTranslate.translate,show ¬ panelX i ≤ x by omega,worksheetTop]

private theorem preparedWest {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (x y : Int) (west : x < 0) (relevant : routingCells x y) :
    read b x y = read (display i) x y :=
  frame x y relevant (.inl west) (fun _ prior writes => by
    exact InkFractionCompare.bandWrites_negative west writes)

private theorem preparedEast {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (x y : Int) (east : 4*(modelWidth i : Int)+6 < x) :
    read b x y = read (display i) x y :=
  frame x y (.inl (by omega)) (.inr (.inl (by omega))) (fun _ prior writes =>
    by have bounded := (InkFractionCompare.localBandWrites prior writes).2.1; omega)

private theorem preparedHeader {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (right : Bool) (j : Nat) :
    read b (InkFractionCompare.lane right) (origin+InkMultiply.height j) =
      if j < modelBands i then some (digitGlyph (InkMultiply.digitAt (InkFractionCompare.denominator i right) j)) else none := by
  have x : InkFractionCompare.lane right = 0 ∨ InkFractionCompare.lane right = 2 := by cases right <;> decide
  have sep := worksheet_separation i
  let l := InkFractionCompare.lane right
  let v := InkMultiply.height j
  let top := InkMultiply.height (modelBands i)
  have usable : (origin+v)-origin = v := by omega
  have verticalFrame : v ≠ top-1 ∧ v ≠ top+1 ∧ v ≠ top+2 ∧ v ≠ top+3 := by
    unfold v top InkMultiply.height; omega
  have noWrites (k : Nat) (_ : k < modelBands i) :
      ¬ InkFractionCompare.bandWrites (InkMultiply.height k) (modelWidth i) l v := by
    intro written
    rcases written with ls | rs | ⟨_,relay⟩
    · obtain ⟨n,_,address⟩ := ls
      cases right <;> simp [l,InkFractionCompare.lane,InkMultiply.columnXFor,
        InkMultiply.ColumnSpacing.stride,InkMultiply.ColumnSpacing.relayY,InkMultiply.height,v] at address <;> omega
    · obtain ⟨n,_,address⟩ := rs
      cases right <;> simp [l,InkFractionCompare.lane,InkMultiply.columnXFor,
        InkMultiply.ColumnSpacing.stride,InkMultiply.ColumnSpacing.relayY,InkMultiply.height,v] at address <;> omega
    · unfold v InkMultiply.height at relay; omega
  have noRail : worksheetRails (worksheetTop i) (panelX i) l (origin+v) = none := by
    have vPositive : 0 ≤ v := by unfold v InkMultiply.height; omega
    have floor : origin+v ≠ 20 := by change 30+v ≠ 20; omega
    have high : origin+v ≠ worksheetTop i+4 := by unfold v worksheetTop InkMultiply.height; omega
    simp [worksheetRails,floor,high,show l ≠ -10 by exact fun h => by cases x <;> omega,
      show l ≠ panelX i-3 by exact fun h => by cases x <;> omega]
  change read b l (origin+v) = _
  rw [frame _ _ (.inl (by omega)) (.inr (.inr (.inr (by simpa [usable] using verticalFrame)))) (by simpa [usable] using noWrites),
    readLeft _ _ _ (by cases x <;> omega),noRail,Option.or_none,usable]
  exact InkFractionCompare.display_header i right j


def denominatorHeaderLane (i : FractionForm × FractionForm) (right : Bool) : HeaderLane :=
  ⟨right,modelBands i,panelX i,by have := worksheet_separation i; omega⟩

private def denominatorDigits (i : FractionForm × FractionForm) (right : Bool) : List Digit :=
  List.ofFn (fun j : Fin (modelBands i) =>
    InkMultiply.digitAt (InkFractionCompare.denominator i right) j)

private theorem initial_target_blank (i : FractionForm × FractionForm) (right : Bool) (j : Int)
    (lo : -1 ≤ j) (hi : j < (modelBands i : Int)) :
    let l := denominatorHeaderLane i right
    (display i).ink (l.target j) = none := by
  let l := denominatorHeaderLane i right
  have sep := worksheet_separation i
  by_cases valid : 0 ≤ j
  · cases h : right
    · change read (display i) (panelX i+2*j) (origin-4) = _
      simp [display,InkDecimal.read,show panelX i ≤ panelX i+2*j by omega,
        show panelX i+2*j-panelX i < 2*(modelBands i : Int) by omega]
    · change read (display i) (panelX i) (origin+7*j) = _
      have below : origin+7*j < worksheetTop i := by unfold worksheetTop InkMultiply.height; omega
      simp [display,InkDecimal.read,← worksheetTop.eq_def,below,show origin ≤ origin+7*j by omega,
        show (origin+7*j-origin)%7 = 0 by omega]
  · have sentinel : j = -1 := by omega
    subst j
    cases h : right
    · change read (display i) (panelX i+2*(-1)) (origin-4) = _
      rw [readLeft _ _ _ (by omega)]
      have raw := rawOutside i (panelX i+2*(-1)) (origin-4-origin) (.inr (.inl (by omega)))
      rw [raw]
      have top := top_notnegative i
      simp [worksheetRails,origin,show panelX i+(-2) ≠ -10 by omega,
        show (26 : Int) ≠ worksheetTop i+4 by omega,show panelX i+(-2) ≠ panelX i-3 by omega]
    · have top := top_notnegative i
      change read (display i) (panelX i) (origin+7*(-1)) = _
      simp [display,InkTranslate.translate,InkDecimal.read,InkMultiply.displayOperands,
        worksheetRails,origin,← worksheetTop.eq_def,show panelX i ≠ -10 by omega,
        show panelX i ≠ panelX i-3 by omega,show (23 : Int) ≠ worksheetTop i+4 by omega]

theorem header_ready {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (right : Bool)
    (cursor : b.pos = (InkFractionCompare.lane right,origin)) :
    HeaderRows (denominatorHeaderLane i right) (denominatorDigits i right) 0 b := by
  let l := denominatorHeaderLane i right
  have sep := worksheet_separation i
  have high := top_notnegative i
  refine ⟨?_,by simp [denominatorDigits,l,denominatorHeaderLane],?_,?_,?_,?_,?_,?_⟩
  · cases right <;> simpa [denominatorHeaderLane,HeaderLane.sourceX,HeaderLane.sourceY,InkFractionCompare.lane] using cursor
  · intro j
    have known := preparedHeader frame right j
    change read b (InkFractionCompare.lane right) (origin+InkMultiply.height j) = _
    rw [known]
    simp only [denominatorDigits,List.getElem?_ofFn]
    split <;> rfl
  · intro j
    have west : l.sentX < 0 := by cases right <;> simp [l,denominatorHeaderLane,HeaderLane.sentX]
    have rail : worksheetRails (worksheetTop i) (panelX i) l.sentX (l.sourceY j) = none := by
      have floor : l.sourceY j ≠ 20 := by simp [HeaderLane.sourceY,origin]; omega
      have roof : l.sourceY j ≠ worksheetTop i+4 := by
        unfold HeaderLane.sourceY worksheetTop InkMultiply.height; omega
      have aside : l.sentX ≠ -10 ∧ l.sentX ≠ panelX i-3 := by
        cases right <;> simp [l,denominatorHeaderLane,HeaderLane.sentX] <;> omega
      simp [worksheetRails,aside,floor,roof]
    change read b l.sentX (l.sourceY j) = _
    rw [preparedWest frame _ _ west (.inr (.inr (.inr (by unfold HeaderLane.sourceY origin; omega)))),readLeft _ _ _ (by omega),rawOutside i _ _ (.inl west),rail]
    simp
  · intro j lo hi
    change j < (modelBands i : Int) at hi
    have east : 4*(modelWidth i : Int)+6 < (l.target j).1 := by
      cases right <;> simp [l,denominatorHeaderLane,HeaderLane.target] <;> omega
    change read b (l.target j).1 (l.target j).2 = _
    rw [preparedEast frame _ _ east]
    have blank := initial_target_blank i right j lo hi
    change (display i).ink (l.target j) = _
    rw [blank]
    simp [transportedDigit,inputDigit] <;> omega
  · intro v lo hi
    change (read b (-10) v == some (18 : Glyph limits)) = _
    have cap : v ≤ worksheetTop i := hi
    change 19 ≤ v at lo
    have noRoof : v ≠ worksheetTop i+4 := by omega
    rw [preparedWest frame _ _ (by decide) (.inr (.inl rfl)),readLeft _ _ _ (by omega),rawOutside i _ _ (.inl (by decide))]
    simp [worksheetRails,cap,noRoof,show 5 ≤ v by omega]
    by_cases tone : 20 ≤ v <;> simp [tone] <;> decide
  · intro x lo hi
    change (read b x 20).isSome = decide (-10 ≤ x ∧ x ≤ panelX i)
    have h := frame x 20 (.inr (.inr (.inl (by decide)))) (.inr (.inr (.inr (by
      change (20 : Int)-30 ≠ InkMultiply.height (modelBands i)-1 ∧
        (20 : Int)-30 ≠ InkMultiply.height (modelBands i)+1 ∧
        (20 : Int)-30 ≠ InkMultiply.height (modelBands i)+2 ∧
        (20 : Int)-30 ≠ InkMultiply.height (modelBands i)+3
      have : 0 ≤ InkMultiply.height (modelBands i) := by unfold InkMultiply.height; omega
      omega)))) (fun j prior written => by
        have low := (InkFractionCompare.localBandWrites prior written).2.2.1
        change (-4 : Int) ≤ 20-30 at low
        omega)
    rw [h]
    have rail : (worksheetRails (worksheetTop i) (panelX i) x 20).isSome =
        decide (-10 ≤ x ∧ x ≤ panelX i) := by
      simp [worksheetRails, show (20 : Int) ≠ worksheetTop i+4 by omega,origin]
      by_cases endpost : x = -10
      · subst x; simp [show (-10 : Int) ≤ panelX i by omega,show (20 : Int) ≤ worksheetTop i by omega]
      · by_cases bounded : -10 ≤ x ∧ x ≤ panelX i <;> simp only [endpost,false_and,ite_false] <;>
          simp [bounded] <;> omega
    by_cases west : x < panelX i
    · rw [readLeft _ _ _ west,rawOutside i _ _ (.inr (.inr (by decide))),Option.none_or]
      exact rail
    · simp [display,InkDecimal.read,InkTranslate.translate,show panelX i ≤ x by omega,origin,InkMultiply.displayOperands,
        ← worksheetTop.eq_def,rail]
  · intro v lo hi
    have east : 4*(modelWidth i : Int)+6 < panelX i-3 := by omega
    change (read b (panelX i-3) v).isSome = _
    rw [preparedEast frame _ _ east,readLeft _ _ _ (by omega),rawOutside i _ _ (.inr (.inl (by omega)))]
    change v ≤ worksheetTop i at hi
    change 29 ≤ v at lo
    simp [worksheetRails,hi,show v ≠ 20 by omega,show v ≠ worksheetTop i+4 by omega,
      show panelX i-3 ≠ -10 by omega]
    by_cases entry : origin ≤ v <;> simp [entry]


private theorem panel_rail_empty (i : FractionForm × FractionForm) (x y : Int)
    (xBound : panelX i-2 ≤ x) (low : origin-4 ≤ y) (high : y ≤ worksheetTop i) :
    worksheetRails (worksheetTop i) (panelX i) x y = none := by
  have sep := worksheet_separation i
  have floor : y ≠ 20 := by change 26 ≤ y at low; omega
  simp [worksheetRails,show x ≠ -10 by omega,floor,
    show y ≠ worksheetTop i+4 by omega,show x ≠ panelX i-3 by omega]

/-- Loading into the blank panel supplies precisely the assumptions of the
same multiplication theorem used for displayed whole numbers. -/
theorem loaded_denominator_panel {i : FractionForm × FractionForm} {b : Board limits}
    (frame : NumeratorFrame i b) (cursor : b.pos = (0,origin)) :
    let L := denominatorHeaderLane i false
    let R := denominatorHeaderLane i true
    ∃ out actions, Runs enterDenominatorPanel b (out,true) actions ∧ DenominatorPanel i out ∧
      (∀ site : Site, (∀ j : Nat, site ≠ (L.sentX,L.sourceY j)) → (∀ j : Nat, j < modelBands i → site ≠ L.target j) →
        (∀ j : Nat, site ≠ (R.sentX,R.sourceY j)) → (∀ j : Nat, j < modelBands i → site ≠ R.target j) → out.ink site = b.ink site) := by
  dsimp only
  let L := denominatorHeaderLane i false
  let R := denominatorHeaderLane i true
  let x := panelX i
  let m := modelBands i
  let w := panelWidth i
  have panel := worksheet_separation i
  have readyL := header_ready frame false cursor
  have dropPos : NumeratorFrame i (atSite b (2,origin)) := frame
  have readyR := header_ready dropPos true rfl
  obtain ⟨out,acts,ran,pos,left,right,untouched⟩ :=
    enterDenominatorPanel_runs (n := m) (p := x) L.separated readyL readyR
  refine ⟨out,acts,ran,⟨pos,?_⟩,untouched⟩
  intro u v west low high
  have xLarge : 4*(modelWidth i : Int)+6 < u+x := by dsimp [x] at *; omega
  have localHigh : v ≤ InkMultiply.height (modelBands i) := high
  have noRail := panel_rail_empty i (u+x) (v+origin) (by dsimp [x]; omega) (by omega) (by unfold worksheetTop; omega)
  have noMarksL (j : Nat) : (u+x,v+origin) ≠ (L.sentX,L.sourceY j) := by
    intro eq
    have horiz := congrArg Prod.fst eq
    change u+x = -1 at horiz
    omega
  have noMarksR (j : Nat) : (u+x,v+origin) ≠ (R.sentX,R.sourceY j) := by
    intro eq
    have horiz := congrArg Prod.fst eq
    change u+x = -2 at horiz
    omega
  have fit (side : Bool) : InkFractionCompare.denominator i side < 10^m := by
    apply Nat.lt_of_lt_of_le (InkMultiply.width_bound _)
    apply Nat.pow_le_pow_right (by decide)
    change InkMultiply.width (InkFractionCompare.denominator i side) ≤
      max (InkMultiply.width i.1.den) (InkMultiply.width i.2.den)
    cases side
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have zeroLeft (k : Nat) (later : m ≤ k) : InkMultiply.digitAt i.1.den k = 0 := by
    have small : i.1.den < 10^k := Nat.lt_of_lt_of_le (fit false) (Nat.pow_le_pow_right (by decide) later)
    simp [InkMultiply.digitAt,Nat.div_eq_of_lt small,units]
  have xshift : u+x-x = u := by omega
  have yshift : v+origin-origin = v := by omega
  have visible (side : Bool) (j : Nat) (inside : j < m) :
      (denominatorDigits i side)[j]?.map digitGlyph =
        some (digitGlyph (InkMultiply.digitAt (InkFractionCompare.denominator i side) j)) := by
    simp [denominatorDigits,List.getElem?_ofFn,inside,m]
  let template := InkMultiply.displayOperands i.1.den i.2.den 0 w m
  simp only [InkTranslate.translate,InkDecimal.read,Int.sub_eq_add_neg,Int.neg_neg]
  change read out (u+x) (v+origin) = read template u v
  by_cases onLeft : v = -4 ∧ 0 ≤ u ∧ u%2 = 0 ∧ u < 2*(m : Int)
  · have j : (u/2).toNat < m := by omega
    let k := (u/2).toNat
    have addr : (u+x,v+origin) = L.target k := by
      change (u+x,v+origin) = (x+2*(k : Int),origin-4)
      dsimp [k]
      obtain ⟨y,nonnegative,even,_⟩ := onLeft
      congr 1 <;> omega
    have within : u < 2*(w : Int) := by
      have cap : 2*m ≤ w := Nat.le_max_right (modelWidth i+1) (2*m)
      omega
    change out.ink (u+x,v+origin) = _
    have stamp : out.ink (L.target k) = _ := left k j
    rw [addr,stamp,visible false k j]
    simp [template,InkMultiply.displayOperands,InkDecimal.read,onLeft,within,k,InkFractionCompare.denominator]
  · by_cases onRight : u = 0 ∧ 0 ≤ v ∧ v < InkMultiply.height m ∧ v%7 = 0
    · let k := (v/7).toNat
      have j : k < m := by unfold k; unfold InkMultiply.height at onRight; omega
      have addr : (u+x,v+origin) = R.target k := by
        change (u+x,v+origin) = (x,origin+7*(k : Int))
        dsimp [k]
        obtain ⟨uEq,nonnegative,_,even⟩ := onRight
        congr 1 <;> omega
      change out.ink (u+x,v+origin) = _
      have stamp : out.ink (R.target k) = _ := right k j
      rw [addr,stamp,visible true k j]
      have reservedCarry : ¬ (v+4)%7 = 0 ∧ ¬ (v+2)%7 = 0 := by omega
      have notBottom : v ≠ -4 ∧ v ≠ -3 := by omega
      simp [template,InkMultiply.displayOperands,InkDecimal.read,onRight,reservedCarry,notBottom,k,
        InkFractionCompare.denominator]
    · have awayL (j : Nat) (equal : (u+x,v+origin) = L.target j) : m ≤ j := by
        obtain ⟨ex,ey⟩ := Prod.mk.inj equal
        change u+x = x+2*(j : Int) at ex
        change v+origin = origin-4 at ey
        have smaller : ¬ j < m := fun less => onLeft ⟨by omega,by omega,by omega,by omega⟩
        omega
      have awayR (j : Nat) (equal : (u+x,v+origin) = R.target j) : m ≤ j := by
        obtain ⟨ex,ey⟩ := Prod.mk.inj equal
        change u+x = x at ex
        change v+origin = origin+7*(j : Int) at ey
        have outside : ¬ j < m := fun small => onRight ⟨by omega,by omega,by unfold InkMultiply.height; omega,by omega⟩
        omega
      have same := untouched (u+x,v+origin) noMarksL
        (fun j smaller eq => Nat.not_le_of_lt smaller (awayL j eq)) noMarksR
        (fun j smaller eq => Nat.not_le_of_lt smaller (awayR j eq))
      change read out (u+x) (v+origin) = read b (u+x) (v+origin) at same
      rw [same,preparedEast frame _ _ xLarge]
      have notLeft : ¬ (v = -4 ∧ u < 2*(m : Int)) ∨ u % 2 ≠ 0 ∨ u < 0 := by omega
      by_cases fringe : u < 0
      · rw [readLeft _ _ _ (by omega),rawOutside i _ _ (.inr (.inl (by omega))),noRail,Option.none_or]
        simp [template,InkMultiply.displayOperands,InkDecimal.read,show ¬ 0 ≤ u by omega,show u ≠ 0 by omega]
      · have panelCell : read (display i) (u+x) (v+origin) =
          if (v = -4 ∧ u < 2*(m : Int)) then none
          else read (InkMultiply.displayOperands 0 0 0 w m) u v := by
          have headerBlank : ¬ (u = 0 ∧ 0 ≤ v ∧ v < InkMultiply.height m ∧ v%7 = 0) := onRight
          simp [display,InkDecimal.read,InkTranslate.translate,← worksheetTop.eq_def,show x ≤ u+x by omega,
            xshift,yshift,noRail,show v+origin = origin-4 ↔ v = -4 by omega,
            show u+x = x ↔ u=0 by omega,
            show origin ≤ v+origin ↔ 0 ≤ v by omega,
            show v+origin < worksheetTop i ↔ v < InkMultiply.height m by dsimp [m,worksheetTop]; omega,
            x,w,m,headerBlank]
        rw [panelCell]
        have sameBlank (k : Nat) : InkMultiply.digitAt (0 : Nat) k = 0 := by
          simp [InkMultiply.digitAt,units]
        simp only [template,InkMultiply.displayOperands,InkDecimal.read]
        have header : ¬ (u = 0 ∧ 0 ≤ v ∧ v < InkMultiply.height m ∧ v%7 = 0) := onRight
        by_cases loadedSpace : v = -4 ∧ u < 2*(m : Int)
        · have bad : u%2 ≠ 0 := by omega
          simp [loadedSpace,bad,header] <;> omega
        · rw [ite_eq_right loadedSpace]
          split
          · rename_i here
            have large : m ≤ (u/2).toNat := by omega
            rw [zeroLeft _ large,sameBlank]
          · simp [header]


private theorem storedNumerator {i : FractionForm × FractionForm} {b : Board limits}
    {value : Nat} {ds : List Digit} (result : ResultRow b (worksheetTop i) (modelWidth i) value ds)
    (outside : ∀ x : Int, x < 0 ∨ 4*(modelWidth i : Int) < x ∨ x%4 = 1 →
      read b x (worksheetTop i+3) = read (display i) x (worksheetTop i+3)) (j : Int) :
    read b (4*j) (worksheetTop i+3) = inputDigit ds j := by
  by_cases nonnegative : 0 ≤ j
  · by_cases within : j < (ds.length : Int)
    · have k : j.toNat ≤ modelWidth i := by rw [result.size] at within; omega
      have cast : (j.toNat : Int) = j := by omega
      have actual := result.written j.toNat k
      change read b (4*(j.toNat : Int)) (worksheetTop i+3) = _ at actual
      simpa [cast,inputDigit,nonnegative] using actual
    · have outOfRange : ds.length ≤ j.toNat := by omega
      have far : 4*(modelWidth i : Int) < 4*j := by rw [result.size] at within; omega
      rw [outside _ (.inr (.inl far)),worksheet_display_above]
      simp [inputDigit,nonnegative,List.getElem?_eq_none outOfRange]
  · rw [outside _ (.inl (by omega)),worksheet_display_above]
    simp [inputDigit,nonnegative]

/-- The first route rewinds over the newly written numerator, then follows
the visible side guide back to the raw headers. -/
theorem reachRawHeaders_runs {i : FractionForm × FractionForm} {b : Board limits}
    {value : Nat} {ds : List Digit} (result : ResultRow b (worksheetTop i) (modelWidth i) value ds)
    (frame : NumeratorFrame i b)
    (outside : ∀ x : Int, x < 0 ∨ 4*(modelWidth i : Int) < x ∨ x%4 = 1 →
      read b x (worksheetTop i+3) = read (display i) x (worksheetTop i+3)) :
    ∃ actions, Runs reachRawHeaders b (atSite b (0,origin),true) actions := by
  let l : FerryLane := ⟨true,true,worksheetTop i,panelX i,
    by have := top_notnegative i; omega,by have := worksheet_separation i; omega⟩
  let h := denominatorHeaderLane i false
  let w := modelWidth i
  let top := worksheetTop i
  have size : ds.length = w+1 := result.size
  have plane : ∀ j : Int, -1 ≤ j → read b (l.sourceX j) l.sourceY = inputDigit ds j := by
    intro j _
    simpa [l,FerryLane.sourceX,FerryLane.sourceY,FerryLane.base,FerryLane.stride] using storedNumerator result outside j
  obtain ⟨moves,retreated⟩ := source_rewind l ds b w (by omega) plane
  have start : atSite b (l.sourceX w,top) = b := Board.mk.injEq .. |>.mpr ⟨rfl,by
    simpa [l,FerryLane.sourceX,FerryLane.base,FerryLane.stride,w,top] using result.cursor.symm⟩
  rw [start] at retreated
  have rail (v : Int) (lo : 19 ≤ v) (hi : v ≤ top) :
      (read b (-10) v == some (18 : Glyph limits)) = decide (20 ≤ v) := by
    have ready := header_ready (b := atSite b (0,origin)) frame false rfl
    exact ready.vertical v lo hi
  unfold reachRawHeaders
  apply seq_cons_runs ⟨moves,retreated⟩
  apply seq_cons_runs (walk_at b (0,top) (-10,top) west 10 (by simp [offsetAfter,shift]))
  apply seq_cons_runs (descendHeader h b top (Int.le_refl _) (top_notnegative i) rail)
  apply seq_cons_runs (walk_at b (-10,20) (-10,origin) north 10 (by simp [offsetAfter,shift,origin]))
  apply seq_cons_runs (walk_at b (-10,origin) (0,origin) east 10 (by simp [offsetAfter,shift]))
  exact ⟨[],⟨1,[],rfl⟩⟩


private theorem numeratorValue (ds : List Digit) :
    digitValue ds = InkFractionNumerator.digitsValue ds := by
  induction ds with
  | nil => rfl
  | cons hd tl ih => simp [digitValue,InkFractionNumerator.digitsValue,ih]

private theorem denominator_stamp_blank (i : FractionForm × FractionForm) (j : Nat) :
    read (display i) (panelX i+2*(j : Int)+1) (worksheetTop i-3) = none := by
  have h : 7 ≤ InkMultiply.height (modelBands i) := by
    have positive : 0 < modelBands i :=
      Nat.lt_of_lt_of_le (InkMultiply.width_pos i.1.den) (Nat.le_max_left _ _)
    unfold InkMultiply.height
    omega
  let x := panelX i+2*(j : Int)+1
  let y := worksheetTop i-3
  have rail : worksheetRails (worksheetTop i) (panelX i) x y = none := by
    apply panel_rail_empty
    · unfold x; omega
    · unfold y worksheetTop; omega
    · unfold y; omega
  have pos : panelX i ≤ x := by unfold x; omega
  have neq : x ≠ panelX i := by unfold x; omega
  have yne : y ≠ origin-4 := by unfold y worksheetTop; omega
  have odd : (x-panelX i)%2 ≠ 0 := by unfold x; omega
  change read (display i) x y = _
  simp [display,InkDecimal.read,InkTranslate.translate,← worksheetTop.eq_def,pos,neq,yne,rail,
    InkMultiply.displayOperands,odd,show x-panelX i ≠ 0 by omega]

/-- On the actual two-fraction input, every route and both numerical operations
run before handing exact unreduced values to the reduction strip. -/
theorem fraction_operands_on_worksheet (i : FractionForm × FractionForm) (op : Operation)
    (original : Board limits) (cursor : original.pos = (0,origin))
    (paper : ∀ x y, routingCells x y → read original x y = read (display i) x y)
    (nonnegative : op = .subtract → i.2.num*i.1.den ≤ i.1.num*i.2.den) :
    ∃ out actions, Runs (operandsProgram op) original (out,true) actions ∧
      UnreducedHandoff out
        (sumValue op (i.1.num*i.2.den) (i.2.num*i.1.den)) (i.1.den*i.2.den) ∧
      (∀ x y : Int, 0 ≤ x → 0 < y → y ≤ 19 → read out x y = none) := by
  let p := panelX i
  let w := panelWidth i
  let m := modelBands i
  let top := worksheetTop i
  let product := i.1.den*i.2.den
  let den := paddedDigits product w
  let l := denominatorHeaderLane i false
  let r := denominatorHeaderLane i true
  have t := top_notnegative i
  have sep := worksheet_separation i
  have posP : 0 ≤ p := by dsimp [p]; omega
  obtain ⟨numeratorBoard,aNum,num,ranNum,numRow,frame,outside⟩ :=
    numerator_on_routing_worksheet i op original cursor paper nonnegative
  have numFrame : NumeratorFrame i numeratorBoard := fun x y relevant combine products =>
    (frame x y combine products).trans (paper x y relevant)
  have numOutside (x : Int) (edge : x < 0 ∨ 4*(modelWidth i : Int) < x ∨ x%4 = 1) :
      read numeratorBoard x (worksheetTop i+3) = read (display i) x (worksheetTop i+3) :=
    (outside x edge).trans (paper _ _ (.inr (.inr (.inr (by
      unfold worksheetTop origin InkMultiply.height
      omega)))))
  let headerBoard := atSite numeratorBoard (0,origin)
  obtain ⟨first,rewound⟩ := reachRawHeaders_runs numRow numFrame numOutside
  obtain ⟨panelBoard,loads,loaded,ready,loadFrame⟩ := loaded_denominator_panel
    (b := headerBoard) (i := i) numFrame rfl
  obtain ⟨result,products,multiplied,resultPos,acc,westFrame,productFrame⟩ :=
    denominatorPanel_runs i panelBoard ready
  have outsideLoad (u v : Int)
      (notHeader : ∀ j : Nat, v ≠ origin+7*(j : Int)) (notTarget : v ≠ origin-4) :
      read panelBoard u v = read numeratorBoard u v := by
    exact loadFrame (u,v)
      (fun j eq => notHeader j (congrArg Prod.snd eq))
      (fun j _ eq => notTarget (congrArg Prod.snd eq))
      (fun j eq => notHeader j (congrArg Prod.snd eq))
      (fun j _ eq => notHeader j (congrArg Prod.snd eq))
  have westOfLoad (u v : Int) (west : u < -2) :
      read panelBoard u v = read numeratorBoard u v := by
    exact loadFrame (u,v)
      (fun j eq => by have hz := congrArg Prod.fst eq; change u = -1 at hz; omega)
      (fun j _ eq => by have hz := congrArg Prod.fst eq; change u = p+2*(j : Int) at hz; omega)
      (fun j eq => by have hz := congrArg Prod.fst eq; change u = -2 at hz; omega)
      (fun j _ eq => by have hz := congrArg Prod.fst eq; change u = p at hz; omega)
  have panelUntouched (u v : Int) (off : u < p ∨ v < origin-4 ∨ top < v ∨
      ((u-p)%2 = 1 ∧ v = top-3)) : read result u v = read panelBoard u v := by
    apply productFrame u v
    intro j earlier ink
    obtain ⟨k,_,placed⟩ := ink
    dsimp [InkMultiply.columnXFor,InkMultiply.ColumnSpacing.stride,
      InkMultiply.ColumnSpacing.relayY,InkMultiply.height] at placed
    unfold top worksheetTop InkMultiply.height at off
    change j < m at earlier
    rcases off with off | off | off | off <;>
      rcases placed with ⟨atX,atY⟩ | ⟨atX,atY⟩ | ⟨atX,atY⟩ <;>
      dsimp [p,m] at * <;> omega
  have clear (x y : Int) (low : y ≤ 19) (side : y ≤ 4 ∨ 0 ≤ x) : read result x y = none := by
    rw [panelUntouched _ _ (.inr (.inl (by change y < 26; omega))),
      outsideLoad _ _ (fun j => by change y ≠ 30+7*(j : Int); omega) (by change y ≠ 26; omega)]
    exact frame_clear numFrame x y low side
  have guide (u : Int) (lo : -11 ≤ u) (hi : u ≤ p+1) :
      read result u (top+4) =
        if -10 ≤ u ∧ u ≤ p then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none := by
    have notHeader (j : Nat) : top+4 ≠ origin+7*(j : Int) := by
      unfold top worksheetTop InkMultiply.height
      omega
    rw [panelUntouched _ _ (.inr (.inr (.inl (by omega)))),
      outsideLoad _ _ notHeader (by change top+4 ≠ 26; omega),
      numFrame _ _ (.inr (.inr (.inr (by unfold top worksheetTop origin InkMultiply.height; omega))))
        (.inr (.inr (.inr (by unfold top worksheetTop; omega))))
        (fun j prior ink => by have highest := InkFractionCompare.bandWrite_top ink
                               unfold top worksheetTop InkMultiply.height at *
                               omega)]
    have upperBound : 0 ≤ InkMultiply.height m := by unfold m InkMultiply.height; omega
    have back : top+4-origin = InkMultiply.height m+4 := by unfold top worksheetTop; dsimp [m]; omega
    have rail : worksheetRails top p u (top+4) =
        if -10 ≤ u ∧ u ≤ p then some (if u ≤ 0 then (19 : Glyph limits) else 18) else none := by
      simp [worksheetRails,show ¬ top+4 ≤ top by omega,show top+4 ≠ 20 by omega]
    have raw : read (InkFractionCompare.display i) u (InkMultiply.height m+4) = none := by
      simp [InkFractionCompare.display,InkFractionCompare.displayCell,InkDecimal.read,InkMultiply.height,m]
      repeat' split <;> try omega
      all_goals rfl
    have empty : read (InkMultiply.displayOperands 0 0 0 w m) (u-p) (InkMultiply.height m+4) = none := by
      simp [InkMultiply.displayOperands,InkDecimal.read,show InkMultiply.height m+4 ≠ -4 by omega,
        show InkMultiply.height m+4 ≠ -3 by omega,
        show ¬ InkMultiply.height m+4+4 ≤ InkMultiply.height m by omega,
        show ¬ InkMultiply.height m+4+2 < InkMultiply.height m by omega,
        show ¬ InkMultiply.height m+4 < InkMultiply.height m by omega]
    by_cases west : u < p
    · rw [readLeft i u (top+4) west,back,raw,Option.none_or]
      exact rail
    · simp [display,InkDecimal.read,InkTranslate.translate,← worksheetTop.eq_def,show p ≤ u by omega,
        show ¬ top+4 < top by omega,show top+4 ≠ origin-4 by change top+4 ≠ 26; omega,
        back,top,p,w,m,show (InkMultiply.displayOperands 0 0 0 (panelWidth i) (modelBands i)).ink
          (u-panelX i,InkMultiply.height (modelBands i)+4) = none from empty,rail]
  have vertical (v : Int) (lo : 4 ≤ v) (hi : v ≤ top+1) :
      (read result (-10) v).isSome = decide (5 ≤ v ∧ v ≤ top) := by
    rw [panelUntouched _ _ (.inl (by omega)),westOfLoad _ _ (by decide),preparedWest numFrame _ _ (by decide) (.inr (.inl rfl)),
      readLeft _ _ _ (by dsimp [p] at posP; omega),rawOutside i _ _ (.inl (by decide))]
    have noFloor : ¬ (v = 20 ∧ ¬ v ≤ top) := by omega
    have noRoof : v ≠ top+4 := by omega
    by_cases used : 5 ≤ v ∧ v ≤ top
    · simp [worksheetRails,show v ≤ worksheetTop i by omega,show 5 ≤ v by omega,used]
    · have floor : v ≠ 20 := by omega
      have roof : v ≠ worksheetTop i+4 := noRoof
      simp [worksheetRails,used,show ¬(5 ≤ v ∧ v ≤ worksheetTop i) from used,floor,roof,
        show (-10 : Int) ≠ panelX i-3 by dsimp [p] at posP; omega]
  let L : FerryLane := ⟨false,false,top,p,by omega,posP⟩
  let U : FerryLane := ⟨true,true,top,p,by omega,posP⟩
  have lower : FerryRows L den 0 (atSite result (p,top)) := by
    refine ⟨rfl,?_,?_,?_,guide,vertical⟩
    · intro j valid
      change read result (p+2*j) (top + -3) = inputDigit den j
      change read result (p+2*j) (top + -3) = inputDigit (paddedDigits product w) j
      rw [paddedDigits_read]
      by_cases nonnegative : 0 ≤ j
      · have cast : (j.toNat : Int) = j := by omega
        have ink := acc.row j.toNat
        simp only [InkTranslate.translate,InkDecimal.read,Int.sub_eq_add_neg,Int.neg_neg,
          InkMultiply.columnX,Int.zero_add] at ink
        have ax : 2*(j.toNat : Int) + p = p+2*j := by rw [cast]; omega
        have ay : InkMultiply.height m + -3 + origin = top + -3 := by unfold top worksheetTop; dsimp [m]; omega
        change result.ink (2*(j.toNat : Int)+p,InkMultiply.height m + -3 + origin) =
          (if j.toNat < w then some (digitGlyph (InkMultiply.digitAt product j.toNat)) else none) at ink
        rw [ax,ay] at ink
        simpa [InkDecimal.read,nonnegative,show j.toNat < w ↔ j < (w : Int) by omega] using ink
      · have index : j = -1 := by omega
        subst j
        have ink := acc.left
        have ay : InkMultiply.height m + -3 + origin = top + -3 := by unfold top worksheetTop; dsimp [m]; omega
        simp only [InkTranslate.translate,InkDecimal.read,Int.sub_eq_add_neg,Int.neg_neg] at ink
        change result.ink (-2+p,InkMultiply.height m + -3 + origin) = none at ink
        rw [ay] at ink
        simpa [InkDecimal.read,Int.add_comm] using ink
    · intro j
      change read result (p+2*(j : Int)+1) (top-3) = _
      rw [panelUntouched _ _ (.inr (.inr (.inr ⟨by omega,rfl⟩))),
        outsideLoad _ _ (fun k => by unfold top worksheetTop InkMultiply.height; omega)
          (by change top-3 ≠ 26; omega),
        preparedEast numFrame _ _ (by dsimp [p]; omega)]
      simpa using denominator_stamp_blank i j
    · intro j
      change read result j 0 = _
      simp [clear j 0 (by decide) (.inl (by decide)),transportedDigit,inputDigit] <;> omega
  have upper : FerryRows U num 0 (atSite result (0,top)) := by
    have untouched (x : Int) : read result x (top+3) = read numeratorBoard x (top+3) := by
      exact (panelUntouched _ _ (.inr (.inr (.inl (by omega))))).trans
        (outsideLoad _ _ (fun j => by unfold top worksheetTop InkMultiply.height; omega) (by change top+3 ≠ 26; omega))
    refine ⟨rfl,?_,?_,?_,guide,vertical⟩
    · intro j _
      simp only [U,FerryLane.sourceX,FerryLane.sourceY,FerryLane.base,FerryLane.stride,
        ite_true,Int.zero_add]
      change read result (4*j) (top+3) = _
      rw [untouched]
      exact storedNumerator numRow numOutside j
    · intro j
      change read result (U.sourceX j+1) (top+3) = _
      rw [untouched,numOutside _ (.inr (.inr (by simp [U,FerryLane.sourceX,FerryLane.base,FerryLane.stride]))),
        worksheet_display_above]
      simp
    · intro j
      change read result j (-2) = _
      simp [clear j (-2) (by decide) (.inl (by decide)),transportedDigit,inputDigit] <;> omega
  have width : num.length ≤ den.length := by
    rw [numRow.size]
    simpa [den,paddedDigits,w,panelWidth] using Nat.le_max_left (modelWidth i+1) (2*m)
  have denLength : den.length = w := by simp [den,paddedDigits]
  have denValue : digitValue den = product := by
    apply paddedDigits_value
    have left : i.1.den < 10^m := by
      apply Nat.lt_of_lt_of_le (InkMultiply.width_bound _)
      exact Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have right : i.2.den < 10^m := by
      apply Nat.lt_of_lt_of_le (InkMultiply.width_bound _)
      exact Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have fit := Nat.mul_lt_mul_of_lt_of_lt left right
    rw [← Nat.pow_add] at fit
    have width : m+m ≤ w := by
      have  step : 2*m ≤ w := Nat.le_max_right (modelWidth i+1) (2*m)
      omega
    exact Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) width)
  have denPositive : 0 < digitValue den := denValue.symm ▸ Nat.mul_pos i.1.den_pos i.2.den_pos
  obtain ⟨out,tail,shipped,rows,upperBlank⟩ := shipProducts_runs top p t posP num den result
    (by simpa [p,w,top,denLength,worksheetTop] using resultPos) width denPositive clear lower upper
  have allRun : ∃ actions, Runs (operandsProgram op) original (out,true) actions := by
    unfold operandsProgram denominatorAndHandoff
    apply runs_then ⟨aNum,ranNum⟩
    apply seq_cons_runs ⟨first,rewound⟩
    apply seq_cons_runs ⟨loads,loaded⟩
    apply seq_cons_runs ⟨products,multiplied⟩
    apply seq_cons_runs ⟨tail,shipped⟩
    exact ⟨[],⟨1,[],rfl⟩⟩
  obtain ⟨actions,ran⟩ := allRun
  exact ⟨out,actions,ran,by simpa [denValue,product,numeratorValue,numRow.value_eq] using rows,upperBlank⟩

theorem fraction_operands_runs (i : FractionForm × FractionForm) (op : Operation)
    (nonnegative : op = .subtract → i.2.num*i.1.den ≤ i.1.num*i.2.den) :
    ∃ out actions, Runs (operandsProgram op) (display i) (out,true) actions ∧
      UnreducedHandoff out
        (sumValue op (i.1.num*i.2.den) (i.2.num*i.1.den)) (i.1.den*i.2.den) ∧
      (∀ x y : Int, 0 ≤ x → 0 < y → y ≤ 19 → read out x y = none) :=
  fraction_operands_on_worksheet i op (display i) rfl (fun _ _ _ => rfl) nonnegative

end Grade4.InkFractionArithmetic
