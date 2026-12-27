import InkLcmBand
import InkLcmArithmetic

/-! The physical worksheet realizes the bounded merge of multiples. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkLcm
open Ink Ink.Procedure Ink.Preparation InkDecimal
open InkDivide (repeat_stop repeat_step)
open InkMultiply (width digitAt digitAt_zero digitAt_succ)

theorem initialRows (input : GcdLcmInput) :
    BandReady (display input) 0 (worksheetWidth input.1.val input.2.val)
      input.1.val input.2.val input.1.val input.2.val := by
  have leftIndex (i : Nat) : ((4*(i : Int))/4).toNat = i := by omega
  have rightIndex (i : Nat) : ((2+4*(i : Int))/4).toNat = i := by omega
  refine ⟨rfl,⟨?_,?_,?_⟩,?_⟩
  · intro side i within
    by_cases inside : i < worksheetWidth input.1.val input.2.val
    · cases side <;> simp [display,InkDecimal.read,sideX,columnX,inside,leftIndex,rightIndex] <;> omega
    · cases side <;> simp [display,InkDecimal.read,sideX,columnX,inside,leftIndex,rightIndex] <;> omega
  · intro side i within
    by_cases inside : i < worksheetWidth input.1.val input.2.val
    · cases side <;> simp [display,InkDecimal.read,sideX,columnX,inside,leftIndex,rightIndex] <;> omega
    · cases side <;> simp [display,InkDecimal.read,sideX,columnX,inside,leftIndex,rightIndex] <;> omega
  · intro side
    cases side <;> simp [display,InkDecimal.read,sideX]
  · intro u v _ above
    simp [display,InkDecimal.read,show v ≠ -4 by omega,show v ≠ -3 by omega]

private theorem readsDigits (b : Board limits) (x y : Int) (w value : Nat)
    (written : ∀ i : Nat, i < w → read b (columnX x i) y = some (digitGlyph (digitAt value i)))
    (fits : value < 10^w) : readDigits b x y w = some value := by
  induction w generalizing x value with
  | zero =>
    simp at fits
    simp [readDigits,show value = 0 by omega]
  | succ w ih =>
    have low := written 0 (by omega)
    rw [columnX_zero,digitAt_zero] at low
    have shorter : value/10 < 10^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using fits
    have next (i : Nat) (inside : i < w) :
        read b (columnX (x+4) i) y = some (digitGlyph (digitAt (value/10) i)) := by
      have same : columnX (x+4) i = columnX x (i+1) := by simp [columnX]; omega
      simpa [same,digitAt_succ] using written (i+1) (by omega)
    have high := ih (x+4) (value/10) next shorter
    have digitBound := (units value).isLt
    simp [readDigits,low,high,guard,bind,Option.bind,pure,digitGlyph,glyph,units,Nat.mod_lt value (by decide : 0 < (10 : Nat)),Nat.mod_add_div]

private theorem emptyBudget_of_equal {a d : Nat} (aPos : 0 < a) (dPos : 0 < d)
    (p : Counters a d) (eq : p.leftValue = p.rightValue) : p.remaining = 0 := by
  have lcm := p.equal_is_lcm aPos eq
  have lIndex : Nat.lcm a d / a = p.left := by
    rw [← lcm]
    simp [Counters.leftValue,Nat.mul_comm p.left a,Nat.mul_div_cancel_left _ aPos]
  have rIndex : Nat.lcm a d / d = p.right := by
    rw [← lcm,eq]
    simp [Counters.rightValue,Nat.mul_comm p.right d,Nat.mul_div_cancel_left _ dPos]
  simp [Counters.remaining,lIndex,rIndex]

private theorem boardLoop (a d : Nat) (aPos : 0 < a) (dPos : 0 < d)
    (p : Counters a d) (input : Board limits) (y : Int)
    (ready : BandReady input y (worksheetWidth a d) a d p.leftValue p.rightValue) :
    ∃ out acts, Runs program input (out,true) acts ∧
      out.pos = (columnX 0 (worksheetWidth a d),y+7*(p.remaining : Int)) ∧
      read out (columnX 0 (worksheetWidth a d)) (y+7*(p.remaining : Int)-2) = some (digitGlyph 1) ∧
      VisibleRows out (y+7*(p.remaining : Int)) (worksheetWidth a d) a d (Nat.lcm a d) (Nat.lcm a d) := by
  let w := worksheetWidth a d
  have widthPositive : 0 < w := by
    have := InkMultiply.width_pos a
    unfold w worksheetWidth
    omega
  have fits : Nat.lcm a d < 10^w := by
    have product := Nat.mul_lt_mul_of_lt_of_lt (InkMultiply.width_bound a) (InkMultiply.width_bound d)
    rw [←Nat.pow_add] at product
    exact Nat.lt_of_le_of_lt (Nat.lcm_le_mul aPos dPos) product
  have leftFits := Nat.lt_of_le_of_lt p.values_le.1 fits
  have rightFits := Nat.lt_of_le_of_lt p.values_le.2 fits
  have enter : sees input (.occupied base) = true := by
    have first := ready.visible.bases false 0 (Nat.zero_le _)
    have visible : sample input base = some (digitGlyph (digitAt a 0)) := by
      simpa [sample,shift,ready.cursor,InkDecimal.read,sideX,Int.sub_eq_add_neg,widthPositive,w] using first
    simp [sees,visible]
  by_cases equal : p.leftValue = p.rightValue
  · have value := p.equal_is_lcm aPos equal
    have right : p.rightValue = Nat.lcm a d := equal.symm.trans value
    have atEqual : BandReady input y w a d (Nat.lcm a d) (Nat.lcm a d) := by
      simpa [value,right,w] using ready
    obtain ⟨out,front,compared,pos,result,rows⟩ := band_equal atEqual fits
    have stop : sees out (.occupied base) = false := by
      have firstBlank := rows.bases false w (by omega)
      have absent : sample out base = none := by
        simpa [sample,shift,pos,InkDecimal.read,sideX,Int.sub_eq_add_neg] using firstBlank
      simp [sees,absent]
    obtain ⟨acts,ran⟩ := repeat_step (.occupied base) band enter ⟨front,compared⟩
      (repeat_stop (.occupied base) band out stop)
    have rank := emptyBudget_of_equal aPos dPos p equal
    exact ⟨out,acts,ran,by simpa [rank] using pos,by simpa [rank] using result,by simpa [rank] using rows⟩
  · by_cases less : p.leftValue < p.rightValue
    · let next := p.advanceLeft less
      have rank : next.remaining+1 = p.remaining := p.advanceLeft_rank less
      obtain ⟨mid,front,advanced,nextBoard⟩ := band_advances ready leftFits rightFits true less
      have nextReady : BandReady mid (y+7) w a d next.leftValue next.rightValue := by
        simpa [next,Counters.advanceLeft,Counters.leftValue,Counters.rightValue,Nat.add_mul,Nat.add_comm] using nextBoard
      obtain ⟨out,tail,finished,pos,mark,rows⟩ := boardLoop a d aPos dPos next mid (y+7) nextReady
      obtain ⟨acts,ran⟩ := repeat_step (.occupied base) band enter ⟨front,advanced⟩ ⟨tail,finished⟩
      have height : y+7+7*(next.remaining : Int) = y+7*(p.remaining : Int) := by omega
      exact ⟨out,acts,ran,by simpa [height] using pos,by simpa [height] using mark,by simpa [height] using rows⟩
    · have greater : p.rightValue < p.leftValue := by omega
      let next := p.advanceRight greater
      have rank : next.remaining+1 = p.remaining := p.advanceRight_rank greater
      obtain ⟨mid,front,advanced,nextBoard⟩ := band_advances ready leftFits rightFits false greater
      have nextReady : BandReady mid (y+7) w a d next.leftValue next.rightValue := by
        simpa [next,Counters.advanceRight,Counters.leftValue,Counters.rightValue,Nat.add_mul,Nat.add_comm] using nextBoard
      obtain ⟨out,tail,finished,pos,mark,rows⟩ := boardLoop a d aPos dPos next mid (y+7) nextReady
      obtain ⟨acts,ran⟩ := repeat_step (.occupied base) band enter ⟨front,advanced⟩ ⟨tail,finished⟩
      have height : y+7+7*(next.remaining : Int) = y+7*(p.remaining : Int) := by omega
      exact ⟨out,acts,ran,by simpa [height] using pos,by simpa [height] using mark,by simpa [height] using rows⟩
termination_by p.remaining
decreasing_by
  · exact Nat.lt_of_succ_le (Nat.le_of_eq (p.advanceLeft_rank less))
  · exact Nat.lt_of_succ_le (Nat.le_of_eq (p.advanceRight_rank greater))

/-- Executes the actual Ink worksheet, reads the written LCM, and identifies
the number of constructed successor bands on every positive input. -/
theorem solves_lcm_on_worksheet (input : GcdLcmInput) (original : Board limits)
    (cursor : original.pos = (0,0))
    (workspace : ∀ u v : Int, -4 ≤ u → read original u v = read (display input) u v) :
    ∃ out acts result, Runs program original (out,true) acts ∧
      readout out = some result ∧ lcmCorrect input result ∧
      out.pos.2 = 7 * (result / input.1.val + result / input.2.val - 2 : Nat) := by
  let a := input.1.val
  let d := input.2.val
  let w := worksheetWidth a d
  let num := Nat.lcm a d
  let p := startCounters input.1.property input.2.property
  have ready : BandReady original 0 w a d p.leftValue p.rightValue := by
    have reference := initialRows input
    have initial : BandReady original 0 w a d a d := by
      refine ⟨cursor, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro side i inside
        rw [workspace _ _ (by cases side <;> simp [sideX,columnX] <;> omega)]
        exact reference.visible.bases side i inside
      · intro side i inside
        rw [workspace _ _ (by cases side <;> simp [sideX,columnX] <;> omega)]
        exact reference.visible.multiples side i inside
      · intro side
        rw [workspace _ _ (by cases side <;> decide)]
        exact reference.visible.leftMargin side
      · intro u v east high
        rw [workspace _ _ east]
        exact reference.clear u v east high
    simpa [p,Counters.leftValue,Counters.rightValue,startCounters,a,d,w] using initial
  obtain ⟨out,acts,ran,pos,mark,rows⟩ := boardLoop a d input.1.property input.2.property p original 0 ready
  let y : Int := 7*(p.remaining : Int)
  have atOut : out.pos = (4*(w : Int),y) := by simpa [w,y,columnX] using pos
  have tag : read out (4*(w : Int)) (y-2) = some (digitGlyph 1) := by simpa [w,y,columnX] using mark
  have fits : num < 10^w := by
    have product := Nat.mul_lt_mul_of_lt_of_lt (InkMultiply.width_bound a) (InkMultiply.width_bound d)
    rw [←Nat.pow_add] at product
    exact Nat.lt_of_le_of_lt (Nat.lcm_le_mul input.1.property input.2.property) product
  have value : readDigits out 0 (y-3) w = some num := readsDigits out 0 (y-3) w num
    (fun i within => by simpa [sideX,within,w,y,num] using rows.multiples false i (by omega)) fits
  have noBase : read out (4*(w : Int)) (y-4) = none := by
    simpa [sideX,w,y,columnX] using rows.bases false w (by omega)
  have noDigit : read out (4*(w : Int)) (y-3) = none := by
    simpa [sideX,w,y,columnX] using rows.multiples false w (by omega)
  have positiveW : 0 < w := by
    have := InkMultiply.width_pos a
    unfold w worksheetWidth
    omega
  have right : 0 < 4*(w : Int) := by omega
  have onGrid : (4*(w : Int))%4 = 0 := by omega
  have yPositive : 0 ≤ y := by unfold y; omega
  have yGrid : y%7 = 0 := by unfold y; omega
  refine ⟨out,acts,num,ran,?_,rfl,?_⟩
  · simp [readout,atOut,right,onGrid,yPositive,yGrid,noBase,noDigit,tag,guard,bind,Option.bind,pure,value]
  · rw [atOut]
    change 7*(p.remaining : Int) = _
    rw [advance_budget input.1.property input.2.property]

theorem solves_lcm (input : GcdLcmInput) :
    ∃ out acts result, Runs program (display input) (out,true) acts ∧
      readout out = some result ∧ lcmCorrect input result ∧
      out.pos.2 = 7 * (result / input.1.val + result / input.2.val - 2 : Nat) := by
  exact solves_lcm_on_worksheet input (display input) rfl (fun _ _ _ => rfl)

end Grade4.InkLcm
