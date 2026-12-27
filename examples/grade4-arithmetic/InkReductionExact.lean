import InkWorkspace
import InkReductionFirstStage
import InkReductionReadout

/-! An exact division's visible quotient and occupied workspace trail. -/

set_option autoImplicit false

namespace Grade4.InkReduction

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkDivide

/-- For an exact quotient, the shared division program writes the full quotient
track and the zero remainder, at the last occupied rung. -/
theorem exactDivision_runs (input : Board limits) (top : Int)
    (columns : Columns) (digits : List Digit)
    (loaded : Band input top columns digits [] false) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (divisible : inputValue Prod.snd columns ∣ digitValue digits.reverse) :
    ∃ output actions last level final quotient, Runs InkDivide.program input (output,true) actions ∧
      Band last level final [] quotient false ∧ output.ink = last.ink ∧
      output.pos = ((columns.length : Int),level) ∧
      quotient.length = digits.length ∧ final.length = columns.length ∧
      level < top ∧ Rungs output columns.length level top ∧
      UpperFrame input output top ∧
      (digitValue quotient * inputValue Prod.snd columns = digitValue digits.reverse) ∧
      inputValue Prod.fst final = 0 ∧
      ∀ u v, top-3 < v → output.ink (u,v) = input.ink (u,v) := by
  obtain ⟨last, front, level, final, quotient, ran, band, _, lower, width, quotientLength, same,
      equation, remainderBound, rungs, frame, _, _, _, headFrame⟩ :=
    accumulate_confined_runs input top columns digits [] 0 loaded positive fits (by omega) (by simp [zero,digitValue])
  obtain ⟨output, tail, scanned, pos, ink⟩ := band.scanRight_runs
  obtain ⟨actions,ran⟩ := runs_then ⟨front,ran⟩ ⟨tail,scanned⟩
  have nonemptyList : digits ≠ [] := by intro eq; simp [eq] at nonempty
  have arithmetic : digitValue digits.reverse =
      digitValue quotient * inputValue Prod.snd columns + inputValue Prod.fst final := by
    simpa [fold_big_endian,same] using equation
  have bound : inputValue Prod.fst final < inputValue Prod.snd columns := by rwa [same] at remainderBound
  have modEq : digitValue digits.reverse % inputValue Prod.snd columns = inputValue Prod.fst final := by
    rw [arithmetic, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound]
  have remZero : inputValue Prod.fst final = 0 := modEq.symm.trans (Nat.mod_eq_zero_of_dvd divisible)
  have replayFrame : UpperFrame input output top := by
    rcases frame with ⟨above,margin⟩
    exact ⟨fun u v higher => by simpa [InkDecimal.read,ink] using above u v higher,
      fun v upper lower => by simpa [InkDecimal.read,ink] using margin v upper lower⟩
  obtain ⟨steps, count, occupied⟩ := rungs
  have path : Rungs output columns.length level top :=
    ⟨steps,count,fun i hi j within => by rw [ink]; exact occupied i hi j within⟩
  exact ⟨output,actions,last,level,final,quotient,ran,band,ink,by simpa [width] using pos,
    by simpa using quotientLength,width,lower nonemptyList,path,
    replayFrame,by simpa [remZero] using arithmetic.symm,remZero,fun u v above => (congrFun ink _).trans (headFrame u v above)⟩

end Grade4.InkReduction
