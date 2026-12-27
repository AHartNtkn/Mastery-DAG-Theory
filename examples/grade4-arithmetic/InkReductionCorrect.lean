import InkReductionFinish

/-! Unbounded raw-fraction reduction and decimal conversion on one worksheet port. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (DivisionRegion inputValue_map)
open InkGcd (seq)

theorem reduce_operands_runs (input : Board limits) (columns : Columns)
    (ready : Operands input 0 columns) (nonempty : 0 < columns.length)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (denPositive : 0 < inputValue Prod.snd columns)
    (above : ∀ u v : Int, 0 ≤ u → 4 < v → v ≤ 19 → input.ink (u,v) = none) :
    ∃ out actions result, Runs reduce input (out,true) actions ∧
      readReduced out = some result ∧
      result.ReducedValue (inputValue Prod.fst columns) (inputValue Prod.snd columns) := by
  let n := inputValue Prod.fst columns
  let d := inputValue Prod.snd columns
  let numerator := columns.map Prod.fst
  let denominator := columns.map Prod.snd
  have numValue : digitValue numerator = n := (inputValue_map Prod.fst columns).symm
  have denValue : digitValue denominator = d := (inputValue_map Prod.snd columns).symm
  obtain ⟨recovered,a,gcd,gcdRun,first,gcdValue,original,originalProgress,gcdProgress,wide⟩ :=
    recoverInput_runs input 0 columns ready nonempty fits above
  have width : gcd.length = columns.length := by simpa [numerator] using first.width.symm
  have positive : 0 < digitValue gcd := gcdValue ▸ Nat.gcd_pos_of_pos_right n denPositive
  have dividesN : digitValue gcd ∣ digitValue numerator := by
    rw [numValue,gcdValue]
    exact Nat.gcd_dvd_left n d
  have dividesD : digitValue gcd ∣ digitValue denominator := by
    rw [denValue,gcdValue]
    exact Nat.gcd_dvd_right n d
  have fitsGcd : 10 * digitValue gcd ≤ 10 ^ gcd.length := by
    rw [width]
    have factor : digitValue gcd ∣ d := by rwa [← denValue]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd denPositive factor)) fits
  obtain ⟨saved,b,level,quotient,firstRun,lower,quotientWidth,firstSaved,numEquation,saveFrame⟩ :=
    saveFirst_runs recovered 5 numerator gcd first positive fitsGcd dividesN
  have stillOriginal : BoundedDigitRow saved 0 (5-5) denominator := by
    exact original.congr (fun u hi => saveFrame _ _
      (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
      (Or.inl (by unfold DivisionRegion; simp at hi; omega))
      (by unfold QuotientFerryWrites; simp at hi; omega)
      (by simp at hi; omega))
  have second : SecondSetupEntry saved 5 denominator gcd quotient := by
    refine ⟨firstSaved,by omega,by simp [denominator,width],quotientWidth,stillOriginal,?_,?_,?_,?_,?_⟩
    · intro v lo hi
      rw [saveFrame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
        (Or.inl (by unfold DivisionRegion; omega))
        (by unfold QuotientFerryWrites; omega) (by omega)]
      exact first.guide v (by omega) hi
    · intro u lo hi
      rw [saveFrame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
        (Or.inl (by unfold DivisionRegion; omega))
        (by unfold QuotientFerryWrites; omega) (by omega)]
      exact originalProgress u lo (by rwa [← width])
    · intro u lo hi
      rw [saveFrame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
        (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by omega)]
      exact gcdProgress u lo (by rwa [← width])
    · intro u lo hi
      rw [saveFrame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
        (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by omega)]
      exact wide _ _ (by omega) (by omega)
    · intro u v hi below offGuide offQuotient
      rw [saveFrame _ _ (by unfold FirstSetupWrites RulerWrites DivisorWrites DividendWrites; omega)
        (Or.inl (by unfold DivisionRegion; omega))
        (by unfold QuotientFerryWrites; omega) (by omega)]
      exact wide _ _ (by omega) (by omega)
  obtain ⟨out,c,result,finish,decoded,numEq,denEq⟩ :=
    finishReduction_runs saved 5 denominator gcd quotient second positive (by simpa [denValue] using denPositive)
      fitsGcd dividesD
  obtain ⟨actions,ran⟩ := runs_then ⟨a,gcdRun⟩ (runs_then ⟨b,firstRun⟩ ⟨c,finish⟩)
  obtain ⟨answer, answerNum, answerDen, valid⟩ := quotients_reduced n d (digitValue gcd) result.num result.den
    denPositive gcdValue (by simpa [numEq,numValue] using numEquation) (by simpa [denValue] using denEq)
  have same : answer = result := by
    cases answer
    cases result
    simp_all
  exact ⟨out,actions,result,by simpa [reduce,seq,append_assoc,append_stop] using ran,decoded,same ▸ valid⟩

theorem zeroPaddedValue (columns : Columns) (select : Digit × Digit → Digit)
    (zero : select (0,0) = 0) :
    inputValue select (columns ++ [(0,0)]) = inputValue select columns := by
  induction columns with
  | nil => simp [inputValue,zero]
  | cons d ds ih => simp [inputValue,ih]

theorem reduce_padded_runs (input : Board limits) (columns : Columns)
    (ready : Operands input 0 (columns ++ [(0,0)]))
    (denPositive : 0 < inputValue Prod.snd columns)
    (above : ∀ u v : Int, 0 ≤ u → 4 < v → v ≤ 19 → input.ink (u,v) = none) :
    ∃ out actions result, Runs reduce input (out,true) actions ∧
      readReduced out = some result ∧
      result.ReducedValue (inputValue Prod.fst columns) (inputValue Prod.snd columns) := by
  have bound := InkSubtract.digitValue_lt (columns.map Prod.snd)
  rw [← inputValue_map,List.length_map] at bound
  have fits : 10 * inputValue Prod.snd (columns ++ [(0,0)]) ≤
      10 ^ (columns ++ [((0 : Digit),(0 : Digit))]).length := by
    rw [zeroPaddedValue _ _ rfl,show (columns ++ [((0 : Digit),(0 : Digit))]).length=columns.length+1 by simp,
      Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt bound)
  simpa [zeroPaddedValue columns Prod.fst rfl,zeroPaddedValue columns Prod.snd rfl] using
    reduce_operands_runs input _ ready (by simp) fits
      (by simpa [zeroPaddedValue columns Prod.snd rfl] using denPositive) above

theorem reduce_fraction_runs (input : FractionForm) :
    ∃ out actions result, Runs reduce (fractionDisplay input) (out,true) actions ∧
      readReduced out = some result ∧ result.ReducedValue input.num input.den := by
  have ⟨num,den⟩ := decimalColumns_values input.num input.den
  obtain ⟨out,actions,result,ran,decoded,valid⟩ :=
    reduce_padded_runs (fractionDisplay input) (decimalColumns input.num input.den)
      (fractionDisplay_operands input) (den.symm ▸ input.den_pos)
      (fun u v _ hi _ => by simp [fractionDisplay,show v ≠ -2 by omega,show v ≠ 0 by omega])
  exact ⟨out,actions,result,ran,decoded,by simpa [num,den] using valid⟩

theorem decimal_to_fraction_on_worksheet (input : DecimalForm) (original : Board limits)
    (cursor : original.pos = (0,0))
    (worksheet : ∀ u v : Int, v ≤ 4 ∨ v = 6 ∨ 0 ≤ u →
      original.ink (u,v) = (decimalDisplay input).ink (u,v)) :
    ∃ out actions result, Runs decimalToFraction original (out,true) actions ∧
      readReduced out = some result ∧ decimalToFractionCorrect input result := by
  let ds := coefficientDigits input
  let e := fractionalWidth input.scale
  let columns := ds.zip (scaleDigits ds.length e)
  obtain ⟨loaded, front, ran, ready, above⟩ := denominatorSweep_on_worksheet input original cursor worksheet
  have bound : e < ds.length := by simp [e, ds, coefficientDigits]
  have denLength : (scaleDigits ds.length e).length = ds.length := by simp [scaleDigits]
  have length : columns.length = ds.length := by simp [columns, denLength]
  have left : inputValue Prod.fst columns = input.numerator := by
    rw [inputValue_map, show columns.map Prod.fst = ds by simp [columns,List.map_fst_zip,denLength]]
    exact coefficientDigits_value input
  have denominator : inputValue Prod.snd columns = 10^e := by
    rw [inputValue_map, show columns.map Prod.snd = scaleDigits ds.length e by
      simp [columns,List.map_snd_zip,denLength]]
    exact scaleDigits_value ds.length e bound
  have fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length := by
    rw [denominator, Nat.mul_comm, ← Nat.pow_succ, length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have denScale : 10^e = input.scale.value := by
    dsimp [e]
    cases input.scale <;> decide
  have positive : 0 < inputValue Prod.snd columns := by rw [denominator]; exact Nat.pow_pos (by decide)
  obtain ⟨out,back,result,reduced,decoded,valid⟩ :=
    reduce_operands_runs loaded columns ready (by omega) fits positive above
  obtain ⟨actions,all⟩ := runs_then ⟨front,ran⟩ ⟨back,reduced⟩
  exact ⟨out,actions,result,all,decoded,by simpa [decimalToFractionCorrect,left,denominator,denScale] using valid⟩

theorem decimal_to_fraction_runs (input : DecimalForm) :
    ∃ out actions result, Runs decimalToFraction (decimalDisplay input) (out,true) actions ∧
      readReduced out = some result ∧ decimalToFractionCorrect input result :=
  decimal_to_fraction_on_worksheet input _ rfl (fun _ _ _ => rfl)

theorem prepared_reduction {mastered : Code limits → Prop}
    (gcd : Available mastered InkGcd.program) (division : Available mastered InkDivide.program) :
    Achievable weights mastered reduce 8528 16 := by
  obtain ⟨out,actions,_,ran,_,_⟩ := reduce_fraction_runs ⟨0,1,by decide⟩
  exact reduction_after_gcd_and_division gcd division ⟨_,out,actions,ran⟩

theorem prepared_decimal_reduction {mastered : Code limits → Prop}
    (gcd : Available mastered InkGcd.program) (division : Available mastered InkDivide.program) :
    Achievable weights mastered decimalToFraction 8567 16 := by
  obtain ⟨out,actions,_,ran,_,_⟩ := decimal_to_fraction_runs ⟨0,.tenths,⟨0,by decide⟩⟩
  exact decimal_after_gcd_and_division gcd division ⟨_,out,actions,ran⟩

end Grade4.InkReduction
