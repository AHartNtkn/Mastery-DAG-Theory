import InkReductionQuotientFerry

/-! Recovering a placed exact quotient onto the upper worksheet. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (Band DivisionRegion walkBy_runs south)
open InkGcd (seq)

/-- Transport clearance already present beside the staged division. -/
structure QuotientMargin (input : Board limits) (head top : Int) (width : Nat) : Prop where
  overhead : ∀ v, top < v → v ≤ top+9 → input.ink (head+(width : Int)-1,v) = none
  east : ∀ u v, head+(width : Int) < u → v ≤ top+9 →
    (v ≠ top+6 ∨ u < head+(width : Int)+5) → input.ink (u,v) = none

/-- Divide and recover the actual quotient, preserving the surrounding worksheet. -/
theorem stageThenRecover_runs (input : Board limits) (top head : Int) (columns : Columns)
    (digits : List Digit) (cursor : input.pos = (head,top))
    (loaded : Band (stageReference input head top columns.length) 0 columns digits [] false)
    (width : columns.length = digits.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0) (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (dvd : inputValue Prod.snd columns ∣ digitValue digits.reverse)
    (margin : QuotientMargin input head top columns.length) :
    ∃ out actions level quotient,
      Runs (append InkDivide.program recoverQuotient) input (out,true) actions ∧
      out.pos = (head+(columns.length : Int)+3,top+5) ∧ level ≤ -7 ∧
      quotient.length = columns.length ∧
      digitValue quotient * inputValue Prod.snd columns = digitValue digits.reverse ∧
      (∀ i ≤ quotient.length, out.ink (head+(columns.length : Int)+5+(i : Int),top+5) = quotient[i]?.map digitGlyph) ∧
      out.ink (head+(columns.length : Int)+4,top+5) = none ∧
      (∀ v, top+level-1 ≤ v → v ≤ top+5 →
        (out.ink (head+(columns.length : Int)+3,v)).isSome = decide (top+level ≤ v ∧ v < top+5)) ∧
      ∀ u v, (¬ DivisionRegion columns.length columns.length 0 (u-head,v-top) ∨ top-3 < v) →
        ¬ QuotientFerryWrites head (top+level) (top+5) columns.length u v →
        ¬ (u = head+(columns.length : Int)+3 ∧ top+level ≤ v ∧ v < top+5) →
        out.ink (u,v) = input.ink (u,v) := by
  obtain ⟨middle,first,level,quotient,division,pos,lower,qWidth,value,terminal,frame,payload⟩ :=
    stagedExact_runs input top head columns digits cursor loaded width nonempty zero positive fits dvd
  have sameWidth : quotient.length = columns.length := qWidth.trans width.symm
  have east (u v : Int) (outside : head+(columns.length : Int) < u) (below : v ≤ top+9)
      (offAnswer : v ≠ top+6 ∨ u < head+(columns.length : Int)+5) :
      middle.ink (u,v) = none := by
    rw [frame _ _ (Or.inl (by unfold DivisionRegion; omega))]
    exact margin.east _ _ outside below offAnswer
  have ferry : QuotientFerryEntry middle head (top+level) top quotient := by
    refine ⟨by simpa [sameWidth] using pos,
      ⟨payload,terminal.gap,by simpa [sameWidth] using terminal.finishEdge⟩,?_,
      by simpa [sameWidth] using terminal.covered,by simpa [sameWidth] using terminal.topMark,
      ?_,?_,?_,?_,?_⟩
    · intro u lo hi
      rw [terminal.progress _ (by simpa [sameWidth] using lo) hi]
      simp
    · intro v lo hi
      rw [sameWidth,frame _ _ (Or.inr (by omega))]
      exact margin.overhead _ lo hi
    · intro v lo hi
      rw [sameWidth]
      exact east _ _ (by omega) (by omega) (by omega)
    · intro v lo hi
      rw [sameWidth]
      exact east _ _ (by omega) hi (by omega)
    · intro i hi
      rw [sameWidth]
      exact east _ _ (by omega) (by omega) (by omega)
    · rw [sameWidth]
      exact east _ _ (by omega) (by omega) (by omega)
  obtain ⟨out,tail,carried,atTop,written,gap,guide,stable⟩ :=
    recoverQuotient_runs middle head (top+level) top quotient (by omega) (by omega) ferry
  obtain ⟨actions,ran⟩ := runs_then ⟨first,division⟩ ⟨tail,carried⟩
  refine ⟨out,actions,level,quotient,ran,by simpa [sameWidth] using atTop,lower,sameWidth,value,
    by simpa [sameWidth] using written,by simpa [sameWidth] using gap,
    by simpa [sameWidth] using guide,?_⟩
  intro u v separate moves rail
  exact (stable _ _ (by simpa [sameWidth] using moves) (by simpa [sameWidth] using rail)).trans
    (frame _ _ separate)

private theorem firstMargin (input original : Board limits) (top : Int) (numerator gcd : List Digit)
    (ready : FirstStageEntry original top numerator gcd)
    (frame : ∀ u v, ¬ FirstSetupWrites top gcd.length u v → input.ink (u,v) = original.ink (u,v)) :
    QuotientMargin input (2*(gcd.length : Int)+8) top gcd.length := by
  have nonempty := ready.nonempty
  refine ⟨?_,?_⟩
  · intro v lo hi
    rw [frame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)]
    by_cases high : top+1 < v
    · exact ready.topClear _ _ (by omega) high hi
    · exact ready.workspace _ _ (by omega) (by omega)
  · intro u v right hi _
    rw [frame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)]
    by_cases high : top+1 < v
    · exact ready.topClear _ _ (by omega) high hi
    · exact ready.workspace _ _ (by omega) (by omega)

/-- Geometry supplied by the first quotient and used by the second staging pass. -/
structure SavedFirst (output : Board limits) (top : Int) (gcd quotient : List Digit) : Prop where
  cursor : output.pos = (3*(gcd.length : Int)+11,top)
  gcdRow : ∀ i ≤ gcd.length, output.ink (2+(i : Int),top) = gcd[i]?.map digitGlyph
  gcdGap : output.ink (1,top) = none
  ruler : StageRuler output ((gcd.length : Int)+3) top gcd.length
  firstTrack : ∀ i ≤ gcd.length, output.ink (2*(gcd.length : Int)+8+(i : Int),top) =
    gcd[i]?.map (fun _ => digitGlyph 0)
  firstGap : output.ink (2*(gcd.length : Int)+7,top) = none
  saved : ∀ i ≤ gcd.length, output.ink (3*(gcd.length : Int)+13+(i : Int),top+5) =
    quotient[i]?.map digitGlyph
  savedGap : output.ink (3*(gcd.length : Int)+12,top+5) = none
  guide : ∀ v, top ≤ v → v ≤ top+5 →
    (output.ink (3*(gcd.length : Int)+11,v)).isSome = decide (v < top+5)

/-- Stage the numerator, divide, and save its quotient in the first upper row. -/
theorem saveFirst_runs (input : Board limits) (top : Int) (numerator gcd : List Digit)
    (ready : FirstStageEntry input top numerator gcd)
    (positive : 0 < digitValue gcd)
    (fits : 10 * digitValue gcd ≤ 10 ^ gcd.length)
    (dvd : digitValue gcd ∣ digitValue numerator) :
    ∃ out actions level quotient,
      Runs (append divideNumerator saveNumerator) input (out,true) actions ∧ level ≤ -7 ∧
      quotient.length = gcd.length ∧ SavedFirst out top gcd quotient ∧
      digitValue quotient * digitValue gcd = digitValue numerator ∧
      ∀ u v, ¬ FirstSetupWrites top gcd.length u v →
        (¬ DivisionRegion gcd.length gcd.length 0 (u-(2*(gcd.length : Int)+8),v-top) ∨ top-3 < v) →
        ¬ QuotientFerryWrites (2*(gcd.length : Int)+8) (top+level) (top+5) gcd.length u v →
        ¬ (u = 3*(gcd.length : Int)+11 ∧ top+level ≤ v ∧ v < top+5) →
        out.ink (u,v) = input.ink (u,v) := by
  let w := (gcd.length : Int)
  let head := 2*w+8
  let columns : Columns := gcd.map (fun d => (0,d))
  have zeros (row : List Digit) : digitValue (row.map fun _ => (0 : Digit)) = 0 := by
    induction row with
    | nil => rfl
    | cons d tail ih => simp [digitValue,ih]
  have first : inputValue Prod.fst columns = 0 := by
    simpa [InkDivide.inputValue_map,columns,List.map_map,Function.comp_def] using zeros gcd
  have second : inputValue Prod.snd columns = digitValue gcd := by
    simp [InkDivide.inputValue_map,columns,List.map_map,Function.comp_def]
  have guideX : head+w+3=3*w+11 := by dsimp [head]; omega
  have landingX : head+w+5=3*w+13 := by dsimp [head]; omega
  have gapX : head+w+4=3*w+12 := by dsimp [head]; omega
  obtain ⟨staged,front,setup,cursor,loaded,zeroRow,ruler,setupFrame⟩ :=
    firstSetup_reference_runs input top numerator gcd ready
  obtain ⟨saved,tail,level,quotient,carried,pos,lower,width,value,answer,gap,guide,carryFrame⟩ :=
    stageThenRecover_runs staged top head columns numerator.reverse cursor
      (by simpa [columns] using loaded) (by simp [columns,ready.width])
      (by simpa [ready.width] using ready.nonempty) first
      (by rwa [second]) (by simpa [second,columns] using fits) (by simpa [second] using dvd)
      (by simpa [columns,head,w] using firstMargin staged input top numerator gcd ready setupFrame)
  obtain ⟨out,walk,descended,ink,outPos⟩ := walkBy_runs south 5 saved
  obtain ⟨actions,ran⟩ := runs_then ⟨front,setup⟩ (runs_then ⟨tail,carried⟩ ⟨walk,descended⟩)
  have lifted (u v : Int)
      (off : ¬ DivisionRegion gcd.length gcd.length 0 (u-head,v-top) ∨ top-3 < v)
      (noWrite : ¬ QuotientFerryWrites head (top+level) (top+5) gcd.length u v)
      (noGuide : ¬ (u = 3*w+11 ∧ top+level ≤ v ∧ v < top+5)) :
      out.ink (u,v) = staged.ink (u,v) := by
    have count : columns.length = gcd.length := by simp [columns]
    rw [ink,carryFrame _ _ (by simpa [count] using off) (by simpa [count] using noWrite)
      (by rw [count]; change ¬ (u = head+w+3 ∧ _); rwa [guideX])]
  have preserved (u v : Int) (outside : ¬ FirstSetupWrites top gcd.length u v)
      (off : ¬ DivisionRegion gcd.length gcd.length 0 (u-head,v-top) ∨ top-3 < v)
      (noWrite : ¬ QuotientFerryWrites head (top+level) (top+5) gcd.length u v)
      (noGuide : ¬ (u = 3*w+11 ∧ top+level ≤ v ∧ v < top+5)) :
      out.ink (u,v) = input.ink (u,v) :=
    (lifted _ _ off noWrite noGuide).trans (setupFrame _ _ outside)
  refine ⟨out,actions,level,quotient,?_,lower,by simpa [columns] using width,
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by simpa [second] using value,preserved⟩
  · simpa [divideNumerator,saveNumerator,seq,append_assoc,append_stop,append] using ran
  · rw [outPos,pos]
    simp [shift,columns]
    exact ⟨guideX, by omega⟩
  · intro i hi
    rw [preserved _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
      (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by dsimp [w]; omega)]
    exact ready.gcdRow.cells i
  · rw [preserved _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
      (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by dsimp [w]; omega)]
    exact ready.gcdRow.before
  · intro u lo hi
    rw [lifted _ _ (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by omega)]
    exact ruler u lo hi
  · intro i hi
    rw [lifted _ _ (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by dsimp [w]; omega)]
    exact zeroRow i hi
  · rw [preserved _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
      (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by dsimp [w]; omega)]
    exact ready.workspace _ _ (by omega) (by omega)
  · intro i within
    have qWidth : quotient.length = gcd.length := by simpa [columns] using width
    have written := answer i (by rwa [qWidth])
    simp only [columns,List.length_map] at written
    change saved.ink (head+w+5+(i : Int),top+5) = _ at written
    rw [landingX] at written
    simpa only [ink] using written
  · rw [ink]
    simp only [columns,List.length_map] at gap
    change saved.ink (head+w+4,top+5) = none at gap
    rwa [gapX] at gap
  · intro v lo hi
    rw [ink]
    have rail := guide v (by omega) hi
    simp only [columns,List.length_map,show top+level ≤ v by omega, true_and] at rail
    change (saved.ink (head+w+3,v)).isSome = _ at rail
    rwa [guideX] at rail

end Grade4.InkReduction
