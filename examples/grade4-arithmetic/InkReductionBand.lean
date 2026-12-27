import InkReductionExact
import InkReductionStudy

/-! The clean local view of the first quotient workspace. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (Band BandSlots DivisionRegion program_confined_runs)

/-- The lateral division workspace leaves the original worksheet outside the
reachable left margin. Above the head only the right-hand columns are used. -/
def quotientRegion (width : Nat) (site : Site) : Prop :=
  0 ≤ site.1 ∨ (-(width : Int)-3 ≤ site.1 ∧ site.2 ≤ 1)

private instance quotientRegion_decidable (width : Nat) : DecidablePred (quotientRegion width) :=
  fun site => inferInstanceAs (Decidable (0 ≤ site.1 ∨ (-(width : Int)-3 ≤ site.1 ∧ site.2 ≤ 1)))

/-- Mask earlier work before proving the clean reference run. Replay restores
that work on the actual worksheet. -/
def stageReference (board : Board limits) (head top : Int) (width : Nat) : Board limits :=
  ⟨fun site =>
      if quotientRegion width site then board.ink (site.1+head,site.2+top) else none,
    (0,0)⟩

/-- The exact first setup has the ordinary division band in its local view. -/
theorem firstSetup_reference_runs (input : Board limits) (top : Int) (numerator gcd : List Digit)
    (ready : FirstStageEntry input top numerator gcd) :
    ∃ out actions,
      Runs (InkGcd.seq [measureStage,stageDivisor,stageDividend,stageFinal]) input (out,true) actions ∧
      out.pos = (2*(gcd.length : Int)+8,top) ∧
      Band (stageReference out (2*(gcd.length : Int)+8) top gcd.length) 0
        (gcd.map (fun d => (0,d))) numerator.reverse [] false ∧
      (∀ i ≤ gcd.length, out.ink (2*(gcd.length : Int)+8+(i : Int),top) = gcd[i]?.map (fun _ => digitGlyph 0)) ∧
      StageRuler out ((gcd.length : Int)+3) top gcd.length ∧
      ∀ u v, ¬ FirstSetupWrites top gcd.length u v → out.ink (u,v) = input.ink (u,v) := by
  obtain ⟨out,actions,ran,pos,divisor,dividend,remainder,ruler,preserved⟩ :=
    firstSetup_runs input top numerator gcd ready
  let w := (gcd.length : Int)
  let head := 2*w+8
  let view := stageReference out head top gcd.length
  have clean (u v : Int) (inRegion : quotientRegion gcd.length (u,v))
      (below : v ≤ 4) (outside : ¬ BandSlots 0 gcd.length u v) :
      out.ink (u+head,v+top) = none := by
    have lower : w+4 ≤ u+head := by unfold quotientRegion at inRegion; dsimp [head,w] at *; omega
    have rulerSafe : ¬ RulerWrites top w (u+head) (v+top) := by
      unfold RulerWrites quotientRegion at *
      dsimp [head,w] at *
      omega
    have divisorSafe : ¬ DivisorWrites top gcd.length (u+head) (v+top) := by
      unfold DivisorWrites BandSlots at *
      dsimp [head,w] at *
      omega
    have dividendSafe : ¬ DividendWrites top numerator.length (u+head) (v+top) := by
      unfold DividendWrites BandSlots at *
      dsimp [head,w] at *
      rw [ready.width]
      omega
    have seedSafe : v+top ≠ top ∨ u+head < 2*w+8 ∨ 3*w+8 ≤ u+head := by
      unfold BandSlots at outside
      dsimp [head,w] at *
      omega
    rw [preserved _ _ rulerSafe divisorSafe dividendSafe seedSafe]
    by_cases upper : 1 < v
    · have nonnegative : 0 ≤ u := by unfold quotientRegion at inRegion; omega
      exact ready.topClear _ _ (by dsimp [head,w]; omega) (by omega) (by omega)
    · exact ready.workspace _ _ lower (by omega)
  refine ⟨out,actions,ran,pos,⟨rfl,?_,?_,?_,?_,?_,?_⟩,remainder,ruler,?_⟩
  · intro i
    change view.ink ((i : Int),0) = _
    have here : quotientRegion gcd.length ((i : Int),0) := .inl (by omega)
    simp only [view,stageReference,here,ite_true,Int.zero_add]
    by_cases inside : i ≤ gcd.length
    · rw [show (i : Int)+head=head+(i : Int) by omega]
      simpa [head,w,List.getElem?_map,Option.map_map,Function.comp_def] using remainder i inside
    · have noneCell := clean i 0 here (by omega) (by unfold BandSlots; omega)
      rw [Int.zero_add] at noneCell
      rw [noneCell,List.getElem?_eq_none (by simp; omega)]
      rfl
  · intro i
    change view.ink ((i : Int),0-2) = _
    have here : quotientRegion gcd.length ((i : Int),-2) := .inl (by omega)
    simp only [view,stageReference,Int.zero_sub,here,ite_true]
    by_cases inside : i ≤ gcd.length
    · rw [show (i : Int)+head=head+(i : Int) by omega,show (-2 : Int)+top=top-2 by omega]
      simpa [head,w,List.getElem?_map,Option.map_map,Function.comp_def] using divisor i inside
    · rw [clean i (-2) here (by omega) (by unfold BandSlots; omega),
        List.getElem?_eq_none (by simp; omega)]
      rfl
  · intro i
    change view.ink (-2-(i : Int),0) = _
    change (if quotientRegion gcd.length (-2-(i : Int),0) then
       out.ink (-2-(i : Int)+head,0+top) else none) = _
    by_cases inside : i ≤ numerator.length
    · have here : quotientRegion gcd.length (-2-(i : Int),0) :=
        .inr ⟨by rw [ready.width] at inside; omega,by omega⟩
      rw [ite_eq_left here,Int.zero_add,show -2-(i : Int)+head=2*w+6-(i : Int) by dsimp [head]; omega]
      exact dividend i inside
    · have past : numerator.reverse.length ≤ i := by simp; omega
      rw [List.getElem?_eq_none past]
      by_cases here : quotientRegion gcd.length (-2-(i : Int),0)
      · rw [ite_eq_left here,Int.zero_add]
        have leftmost : i = gcd.length+1 := by
          unfold quotientRegion at here
          rw [ready.width] at inside
          omega
        have x : -2-(i : Int)+head = w+5 := by dsimp [head,w]; omega
        rw [x,preserved _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega)
          (by unfold DividendWrites; rw [ready.width]; dsimp [w]; omega)
          (.inr (.inl (by dsimp [w]; omega)))]
        exact ready.workspace _ _ (by omega) (by omega)
      · rw [ite_eq_right here]
        rfl
  · intro i
    change view.ink (-2-(i : Int),0+1) = none
    change (if quotientRegion gcd.length (-2-(i : Int),1) then
      out.ink (-2-(i : Int)+head,1+top) else none) = none
    by_cases here : quotientRegion gcd.length (-2-(i : Int),1)
    · rw [ite_eq_left here]
      have lower : w+5 ≤ -2-(i : Int)+head := by unfold quotientRegion at here; dsimp [head,w] at *; omega
      rw [preserved _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega)
        (by unfold DividendWrites; omega) (.inl (by omega))]
      exact ready.workspace _ _ (by omega) (by omega)
    · rw [ite_eq_right here]
  · change view.ink (-1,0) = none
    change (if quotientRegion gcd.length (-1,0) then out.ink (-1+head,0+top) else none) = none
    rw [ite_eq_left (show quotientRegion gcd.length (-1,0) from .inr ⟨by omega,by omega⟩),
      preserved _ _ (by unfold RulerWrites; omega) (by unfold DivisorWrites; omega)
        (by unfold DividendWrites; rw [ready.width]; dsimp [head,w]; omega)
        (.inr (.inl (by dsimp [head,w]; omega)))]
    exact ready.workspace _ _ (by dsimp [head,w]; omega) (by omega)
  · intro u v below outside
    change (if quotientRegion gcd.length (u,v) then out.ink (u+head,v+top) else none) = none
    by_cases here : quotientRegion gcd.length (u,v)
    · rw [ite_eq_left here]
      exact clean u v here (by omega) (by simpa [List.length_map] using outside)
    · rw [ite_eq_right here]
  · intro u v outside
    simp only [FirstSetupWrites,not_or] at outside
    exact preserved u v outside.1 outside.2.1
      (by rw [ready.width]; exact outside.2.2.1) (by omega)

/-- Readable terminal tracks of a placed division, including the blank progress row. -/
structure StagedDivisionEnd (out : Board limits) (head top level : Int)
    (width : Nat) : Prop where
  covered : InkGcd.Covered out (head+(width : Int)-1) (top+level) top
  topMark : (out.ink (head+(width : Int)-1,top)).isSome
  gap : out.ink (head-1,top+level+1) = none
  progress : ∀ u : Int, head-2-(width : Int) ≤ u → u ≤ head-1 →
    out.ink (u,top+level+2) = none
  finishEdge : ∀ u : Int, head-1 ≤ u → u ≤ head+(width : Int) →
    (out.ink (u,top+level)).isSome = decide (head ≤ u ∧ u < head+(width : Int))

/-- Replay exact division in the lateral worksheet once the reference
observation footprint has been certified. -/
theorem stagedExact_runs (input : Board limits) (top head : Int) (columns : Columns) (digits : List Digit)
    (cursor : input.pos = (head,top))
    (loaded : Band (stageReference input head top columns.length) 0 columns digits [] false)
    (width : columns.length = digits.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (divisible : inputValue Prod.snd columns ∣ digitValue digits.reverse) :
    ∃ output actions level quotient,
      Runs InkDivide.program input (output,true) actions ∧
      output.pos = (head+(columns.length : Int),top+level) ∧ level ≤ -7 ∧
      quotient.length = digits.length ∧
      digitValue quotient * inputValue Prod.snd columns = digitValue digits.reverse ∧
      StagedDivisionEnd output head top level columns.length ∧
      (∀ u v, ¬ DivisionRegion columns.length columns.length 0 (u-head,v-top) ∨ top-3 < v →
        output.ink (u,v) = input.ink (u,v)) ∧
      ∀ i ≤ quotient.length,
        output.ink (head-2-(i : Int),top+level+1) = quotient[i]?.map digitGlyph := by
  let region := DivisionRegion columns.length columns.length 0
  letI : DecidablePred region := fun p => by unfold region DivisionRegion; infer_instance
  let localInput := stageReference input head top columns.length
  let ambient := InkTranslate.translate (-head) (-top) input
  obtain ⟨localOut, acts,last,level,final,quotient,ran,band,ink,atEdge,qWidth,fWidth,
    levelBelow,rungs,_,exactQuotient,_,upperInk⟩ :=
    exactDivision_runs localInput 0 columns digits loaded nonempty zero positive fits divisible
  obtain ⟨checked, checkedActions, checkedRun, checkedSafe⟩ :=
    program_confined_runs localInput 0 columns digits [] 0 loaded positive fits
      (by omega) (by simp [zero,digitValue])
  have equal := (runs_labelled_unique ran checkedRun).2
  rw [← equal] at checkedSafe
  have safe : Ink.Procedure.confines region localInput.pos acts := by
    refine Ink.Procedure.confines_mono (target := region) ?_ checkedSafe
    intro (u,v) within
    simp only [DivisionRegion, List.length_nil, Nat.add_zero] at within
    simp only [region, DivisionRegion]
    rw [width]
    omega
  have replay := Ink.Procedure.replayConfined region ambient ran safe
  have coincide : Ink.Procedure.overlay region localInput ambient = ambient := by
    apply (Board.mk.injEq ..).mpr
    constructor
    · funext site
      rcases site with ⟨u,v⟩
      by_cases useLocal : region (u,v)
      · have inReference : quotientRegion columns.length (u,v) := by
          unfold region DivisionRegion at useLocal
          unfold quotientRegion
          omega
        simp [localInput,stageReference,useLocal,inReference]
      · simp [useLocal,ambient,InkTranslate.translate]
    · simp [localInput,stageReference,cursor] <;> omega
  rw [coincide] at replay
  obtain ⟨actions,composed⟩ := InkTranslate.translate_runs head top replay
  rw [show InkTranslate.translate head top ambient = input from InkTranslate.translate_inverse head top input] at composed
  let output := InkTranslate.translate head top (Ink.Procedure.overlay region localOut ambient)
  have localMark (u v : Int) (inside : region (u,v)) :
      output.ink (head+u,top+v) = localOut.ink (u,v) := by
    change (if region ((head+u)-head,(top+v)-top) then _ else _) = _
    rw [show head+u-head=u by omega,show top+v-top=v by omega,ite_eq_left inside]
  have atLeastSeven : level ≤ -7 := by
    obtain ⟨steps, eq, _⟩ := rungs
    have positive : 0 < steps := by omega
    omega
  have frame (u v : Int) (outside : ¬ region (u-head,v-top) ∨ top-3 < v) :
      output.ink (u,v) = input.ink (u,v) := by
    change (if region (u-head,v-top) then localOut.ink (u-head,v-top)
      else ambient.ink (u-head,v-top)) = input.ink (u,v)
    by_cases inside : region (u-head,v-top)
    · have hi := outside.resolve_left (fun h => h inside)
      rw [ite_eq_left inside,upperInk _ _ (by omega)]
      have inReference : quotientRegion columns.length (u-head,v-top) := by
        unfold region DivisionRegion at inside
        unfold quotientRegion
        omega
      simp [localInput,stageReference,inReference]
    · rw [ite_eq_right inside]
      simp [ambient,InkTranslate.translate]
  refine ⟨output,actions,level,quotient,composed,?_ ,
    atLeastSeven,qWidth,exactQuotient,?_,frame,?_⟩
  · simp [output,InkTranslate.translate,Ink.Procedure.overlay,atEdge,Int.add_comm]
  · have rightNonempty : 0 < columns.length := by omega
    have covered := InkGcd.divisionRungs_covered rungs rightNonempty
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro y lo hi
      obtain ⟨v, nearLo, nearHi, cell⟩ := covered (y-top) (by omega) (by omega)
      refine ⟨top+v,by omega,by omega,?_⟩
      rw [show head+(columns.length : Int)-1 = head+((columns.length : Int)-1) by omega,
        localMark _ _ ⟨by omega,by omega,Or.inl (by omega)⟩]
      exact cell
    · obtain ⟨steps, eq, seen⟩ := rungs
      have cell := seen 0 (by omega) (columns.length-1) (by omega)
      have col : ((columns.length-1 : Nat) : Int) = (columns.length : Int)-1 := by omega
      rw [col] at cell
      rw [show head+(columns.length : Int)-1 = head+((columns.length : Int)-1) by omega,
        show top=top+0 by omega,localMark _ _ ⟨by omega,by omega,Or.inl (by omega)⟩]
      simpa using cell
    · rw [show head-1=head+(-1) by omega,show top+level+1=top+(level+1) by omega,
        localMark _ _ ⟨by omega,by omega,Or.inr (by omega)⟩,ink]
      exact band.blank _ _ (by omega) (by unfold BandSlots; omega)
    · intro u lo hi
      have addr : u=head+(u-head) := by omega
      have row : top+level+2=top+(level+2) := by omega
      rw [addr,row,localMark _ _ ⟨by omega,by omega,Or.inr (by omega)⟩,ink]
      exact band.blank _ _ (by omega) (by unfold BandSlots; omega)
    · intro u lo hi
      have addr : u=head+(u-head) := by omega
      have coordinate : region (u-head,level) := ⟨by omega,by omega,by omega⟩
      have stored := localMark (u-head) level coordinate
      rw [← addr,ink] at stored
      rw [stored]
      by_cases left : u < head
      · have off : u-head = -1 := by omega
        rw [off,show last.ink (-1,level)=none from band.flagMark]
        simp [show ¬ head ≤ u by omega]
      · let j := (u-head).toNat
        have index : (j : Int) = u-head := by dsimp [j]; omega
        have seen := band.remainder j
        change last.ink ((j : Int),level) = _ at seen
        rw [index] at seen
        rw [seen]
        by_cases inside : u < head+(columns.length : Int)
        · rw [List.getElem?_eq_getElem (by omega)]
          simp [show head ≤ u by omega,inside]
        · rw [List.getElem?_eq_none (by omega)]
          simp [inside]
  · intro i within
    have addr : ((head-2-(i : Int))-head,(top+level+1)-top) = (-2-(i : Int),level+1) := by
      congr 1 <;> omega
    change (Ink.Procedure.overlay region localOut ambient).ink ((head-2-(i : Int))-head,(top+level+1)-top) = _
    rw [addr]
    have contained : region (-2-(i : Int),level+1) := by
      change DivisionRegion columns.length columns.length 0 (-2-(i : Int),level+1)
      rw [qWidth,← width] at within
      exact ⟨by omega,by omega,Or.inr (by omega)⟩
    change (if region (-2-(i : Int),level+1) then localOut.ink (-2-(i : Int),level+1)
      else ambient.ink (-2-(i : Int),level+1)) = _
    rw [ite_eq_left contained,ink]
    exact band.quotientTrack i

/-- Load the saved gcd and the original numerator, and divide on the same worksheet. -/
theorem divideNumerator_runs (input : Board limits) (top : Int) (numerator gcd : List Digit)
    (ready : FirstStageEntry input top numerator gcd)
    (positive : 0 < digitValue gcd)
    (fits : 10 * digitValue gcd ≤ 10 ^ gcd.length)
    (dvd : digitValue gcd ∣ digitValue numerator) :
    ∃ output actions level quotient,
      Runs divideNumerator input (output,true) actions ∧
      output.pos = (3*(gcd.length : Int)+8,top+level) ∧ level < 0 ∧
      quotient.length = numerator.length ∧
      digitValue quotient * digitValue gcd = digitValue numerator ∧
      ∀ i ≤ quotient.length,
        output.ink (2*(gcd.length : Int)+6-(i : Int),top+level+1) =
          quotient[i]?.map digitGlyph := by
  let head := 2*(gcd.length : Int)+8
  let columns : Columns := gcd.map (fun d => (0,d))
  have zeros (row : List Digit) : digitValue (row.map fun _ => (0 : Digit)) = 0 := by
    induction row with
    | nil => rfl
    | cons d tail ih => simp [digitValue,ih]
  have first : inputValue Prod.fst columns = 0 := by
    simpa [InkDivide.inputValue_map,columns,List.map_map,Function.comp_def] using zeros gcd
  have second : inputValue Prod.snd columns = digitValue gcd := by
    simp [InkDivide.inputValue_map,columns,List.map_map,Function.comp_def]
  obtain ⟨middle, front, setup, cursor, loaded, _, _, _⟩ := firstSetup_reference_runs input top numerator gcd ready
  obtain ⟨output, tail, level, quotient, ran, pos, lower, width, value, _, _, stored⟩ :=
    stagedExact_runs middle top head columns numerator.reverse cursor
      (by simpa [columns] using loaded) (by simp [columns,ready.width])
      (by simpa [ready.width] using ready.nonempty) first
      (by rwa [second]) (by simpa [second,columns] using fits)
      (by simpa [second] using dvd)
  obtain ⟨actions, combined⟩ := runs_then ⟨front, setup⟩ ⟨tail,ran⟩
  refine ⟨output,actions,level,quotient,?_,?_,by omega,by simpa using width,?_,?_⟩
  · have identity (code : Code limits) : append code .stop = code := by
      induction code <;> simp [append, *]
    simpa [divideNumerator, InkGcd.seq, append_assoc, identity, append] using combined
  · rw [pos]
    exact Prod.ext (by simp [columns,head]; omega) rfl
  · simpa [second] using value
  · intro i within
    simpa [head, show ∀ u : Int, 2*u+8-2=2*u+6 by omega] using stored i within

end Grade4.InkReduction
