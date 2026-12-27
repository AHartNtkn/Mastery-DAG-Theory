import InkReductionArithmetic
import InkReductionDecimal
import InkReductionGuide
import InkGcdCorrect

/-! The common first phase of exact fraction reduction. -/

set_option autoImplicit false

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

/-- Load visible fraction operands and compute their gcd in the shared workspace. -/
def findDivisor : Code limits := append load InkGcd.program

private theorem paddedValue (columns : Columns) (select : Digit × Digit → Digit)
    (zero : select (0,0) = 0) :
    inputValue select (columns ++ [(0,0)]) = inputValue select columns := by
  induction columns with
  | nil => simp [inputValue, zero]
  | cons d rest ih => simp [inputValue, ih]

theorem findDivisor_frame_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) (nonemptyInput : 0 < columns.length)
    (fitsInput : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length) :
    ∃ output actions, Runs findDivisor input (output,true) actions ∧
      InkGcd.readDigitsResult output =
        some ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) ∧
      InkGcd.ResultTrack output columns.length
        ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) ∧
      InkGcd.Covered output ((columns.length : Int)-1) output.pos.2 y ∧
      output.pos.2+6 < y ∧ InkGcd.TerminalRows output columns.length ∧
      (∀ u v, (columns.length : Int) < u ∨ y-2 ≤ v → output.ink (u,v) = input.ink (u,v)) := by
  let divisor : Columns := columns.map (fun p => (0,p.2))
  let dividend := (columns.map Prod.fst).reverse
  obtain ⟨middle, front, level, loaded, below, band, loadGuide, loadFrame⟩ := load_frame_runs input y columns ready
  have width : dividend.length = divisor.length := by simp [dividend, divisor]
  have nonempty : 0 < dividend.length := by simpa [dividend] using nonemptyInput
  have allZero (ds : Columns) : inputValue Prod.fst (ds.map (fun p => (0,p.2))) = 0 := by
    induction ds with
    | nil => rfl
    | cons h t ih => simp [inputValue, ih]
  have zero : inputValue Prod.fst divisor = 0 := allZero columns
  have numerator : digitValue dividend.reverse = inputValue Prod.fst columns := by
    rw [show dividend.reverse = columns.map Prod.fst by simp [dividend], ← InkDivide.inputValue_map]
  have denominator : inputValue Prod.snd divisor = inputValue Prod.snd columns := by
    rw [InkDivide.inputValue_map, show divisor.map Prod.snd = columns.map Prod.snd by
      simp [divisor, List.map_map, Function.comp_def], ← InkDivide.inputValue_map]
  have fits : 10 * inputValue Prod.snd divisor ≤ 10 ^ divisor.length := by
    simpa [denominator, divisor] using fitsInput
  obtain ⟨output, tail, ran, value, lower, _, track, gcdGuide, terminal, gcdFrame⟩ := InkGcd.program_frame_runs middle level divisor dividend
    band width nonempty zero fits
  obtain ⟨actions, executed⟩ := runs_then ⟨front,loaded⟩ ⟨tail,ran⟩
  refine ⟨output, actions, executed, by simpa only [numerator, denominator] using value,
    by rw [numerator, denominator] at track; simpa [dividend] using track,
    (by simpa [divisor] using gcdGuide :
      InkGcd.Covered output ((columns.length : Int)-1) output.pos.2 level).join
        ((loadGuide nonemptyInput).keep (InkDivide.runs_keeps ran)), by omega,
    by simpa [divisor] using terminal, ?_⟩
  intro u v outside
  rw [gcdFrame u v (by simp [divisor]; omega), loadFrame u v (by omega)]

theorem findDivisor_bounded_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y columns) (nonemptyInput : 0 < columns.length)
    (fitsInput : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length) :
    ∃ output actions, Runs findDivisor input (output,true) actions ∧
      InkGcd.readDigitsResult output =
        some ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) ∧
      InkGcd.ResultTrack output columns.length
        ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) ∧
      InkGcd.Covered output ((columns.length : Int)-1) output.pos.2 y := by
  obtain ⟨out,actions,ran,value,track,covered,_,_,_⟩ :=
    findDivisor_frame_runs input y columns ready nonemptyInput fitsInput
  exact ⟨out,actions,ran,value,track,covered⟩

theorem findDivisor_runs (input : Board limits) (y : Int) (columns : Columns)
    (ready : Operands input y (columns ++ [(0,0)])) :
    ∃ output actions, Runs findDivisor input (output,true) actions ∧
      InkGcd.readDigitsResult output =
        some ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) ∧
      InkGcd.ResultTrack output (columns.length+1)
        ((inputValue Prod.fst columns).gcd (inputValue Prod.snd columns)) := by
  have bound := InkSubtract.digitValue_lt (columns.map Prod.snd)
  rw [← InkDivide.inputValue_map, List.length_map] at bound
  have fits : 10 * inputValue Prod.snd (columns ++ [(0,0)]) ≤ 10 ^ (columns ++ [((0 : Digit),(0 : Digit))]).length := by
    rw [paddedValue _ _ rfl, show (columns ++ [((0 : Digit),(0 : Digit))]).length = columns.length+1 by simp,
      Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt bound)
  obtain ⟨output, actions, ran, gcd, track, _⟩ :=
    findDivisor_bounded_runs input y _ ready (by simp) fits
  exact ⟨output, actions, ran, by simpa [paddedValue columns Prod.fst rfl, paddedValue columns Prod.snd rfl] using gcd,
    by simpa [paddedValue columns Prod.fst rfl, paddedValue columns Prod.snd rfl] using track⟩

theorem fractionDivisor_runs (input : FractionForm) :
    ∃ output actions, Runs findDivisor (fractionDisplay input) (output,true) actions ∧
      InkGcd.readDigitsResult output = some (input.num.gcd input.den) := by
  obtain ⟨output, actions, run, result, _⟩ :=
    findDivisor_runs (fractionDisplay input) 0 (decimalColumns input.num input.den)
      (fractionDisplay_operands input)
  obtain ⟨numerator, denominator⟩ := decimalColumns_values input.num input.den
  exact ⟨output, actions, run, by simpa only [numerator, denominator] using result⟩

/-- Count the displayed places and compute the gcd of the resulting fraction. -/
theorem decimalDivisor_runs (input : DecimalForm) :
    ∃ output actions, Runs (append denominatorSweep findDivisor) (decimalDisplay input)
      (output,true) actions ∧
      InkGcd.readDigitsResult output = some (input.numerator.gcd input.scale.value) := by
  let ds := coefficientDigits input
  let e := fractionalWidth input.scale
  let columns := ds.zip (scaleDigits ds.length e)
  obtain ⟨loaded, front, ran, ready, _⟩ := denominatorSweep_runs input
  have bound : e < ds.length := by simp [e, ds, coefficientDigits]
  have denLength : (scaleDigits ds.length e).length = ds.length := by simp [scaleDigits]
  have length : columns.length = ds.length := by simp [columns, denLength]
  have left : inputValue Prod.fst columns = input.numerator := by
    rw [InkDivide.inputValue_map, show columns.map Prod.fst = ds by simp [columns,List.map_fst_zip,denLength]]
    exact coefficientDigits_value input
  have denominator : inputValue Prod.snd columns = 10^e := by
    rw [InkDivide.inputValue_map, show columns.map Prod.snd = scaleDigits ds.length e by
      simp [columns,List.map_snd_zip,denLength]]
    exact scaleDigits_value ds.length e bound
  have fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length := by
    rw [denominator, Nat.mul_comm, ← Nat.pow_succ, length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨out, tail, later, answer, _, _⟩ := findDivisor_bounded_runs loaded 0 columns ready (by omega) fits
  obtain ⟨actions, both⟩ := runs_then ⟨front, ran⟩ ⟨tail, later⟩
  have scale : 10^e = input.scale.value := by
    dsimp [e]
    cases input.scale <;> rfl
  exact ⟨out, actions, both, by simpa only [left, denominator, scale] using answer⟩

end Grade4.InkReduction
