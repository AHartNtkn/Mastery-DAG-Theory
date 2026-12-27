import InkSuiteDisplay
import InkDivideFrame
import InkReductionDecimal
import InkCompareDecimal

/-! Recovering the written numbers, including written decimal precision. -/

set_option autoImplicit false

namespace Grade4.InkSuiteDisplay

open Ink InkDecimal InkBand InkDisplayDigits

theorem division : Function.Injective InkDivide.display := by
  intro a b equal
  have head : InkDivide.dividendDigits a = InkDivide.dividendDigits b := by
    apply mapped_digits_eq
    intro i
    have before : -(i : Int) - 2 ≤ -2 := by omega
    have index : (-(-(i : Int) - 2) - 2).toNat = i := by omega
    simpa [InkDivide.display, before, index] using cell_eq equal (-(i : Int) - 2) 0
  have left := congrArg digitValue (List.reverse_inj.mp head)
  simp only [digitValue_map, (decimalColumns_values _ _).1] at left
  have divisor (input : DivmodInput) :
      digitValue ((InkDivide.initialColumns input).map Prod.snd) = input.2.val := by
    simp [InkDivide.initialColumns, List.map_map, Function.comp_def,
      digitValue_append_zeros, digitValue_map, (decimalColumns_values _ _).2]
  have tail : (InkDivide.initialColumns a).map Prod.snd = (InkDivide.initialColumns b).map Prod.snd := by
    apply mapped_digits_eq
    intro i
    simp only [List.getElem?_map, Option.map_map]
    have nonnegative : (0 : Int) ≤ i := by omega
    simpa only [InkDivide.display, and_false, nonnegative, ite_false, ite_true, Int.toNat_natCast,
      show (-2 : Int) ≠ 0 by decide, eq_self]
      using cell_eq equal i (-2)
  have right := congrArg digitValue tail
  rw [divisor, divisor] at right
  exact Prod.ext left (Subtype.ext right)

theorem improper : Function.Injective InkDivide.displayImproper := by
  intro a b equal
  have operands := division equal
  exact Subtype.ext (fraction_eq (congrArg Prod.fst operands)
    (congrArg (fun p : DivmodInput => p.2.val) operands))

private theorem decimalForm_eq {a b : DecimalForm}
    (scale : a.scale = b.scale) (coefficient : a.numerator = b.numerator) : a = b := by
  obtain ⟨aWhole, aScale, aFraction⟩ := a
  obtain ⟨bWhole, bScale, bFraction⟩ := b
  change aScale = bScale at scale
  subst bScale
  have aBound := aFraction.isLt
  have bBound := bFraction.isLt
  change aWhole * aScale.value + aFraction.val = bWhole * aScale.value + bFraction.val at coefficient
  cases aScale <;> simp only [DecimalScale.value] at *
  all_goals
    have whole : aWhole = bWhole := by omega
    have fraction : aFraction.val = bFraction.val := by omega
    have same : aFraction = bFraction := Fin.ext fraction
    cases whole; cases same; rfl

theorem decimalToFraction : Function.Injective InkReduction.decimalDisplay := by
  intro a b equal
  have places := cell_eq equal (-3) 6
  have scale : a.scale = b.scale := by
    simp [InkReduction.decimalDisplay] at places
    generalize a.scale = aScale at *
    generalize b.scale = bScale at *
    cases aScale <;> cases bScale <;> simp_all [InkReduction.fractionalWidth]
  have digits : InkReduction.coefficientDigits a = InkReduction.coefficientDigits b := by
    apply mapped_digits_eq
    intro i
    simpa [InkReduction.decimalDisplay] using cell_eq equal i (-2)
  have coefficient := congrArg digitValue digits
  simpa only [InkReduction.coefficientDigits_value] using decimalForm_eq scale
    (by simpa only [InkReduction.coefficientDigits_value] using coefficient)

end Grade4.InkSuiteDisplay
