import Methods

/-! Concrete checks for all 22 method entry points, including representation boundaries. -/

namespace Grade4.Examples
open Grade4.Methods

private def fraction (num den : Nat) (positive : 0 < den := by decide) : FractionForm :=
  ⟨num, den, positive⟩

private def fractionPair (value : FractionForm) : Nat × Nat := (value.num, value.den)

private def tenths (whole digit : Nat) (fits : digit < 10 := by decide) : DecimalForm :=
  ⟨whole, .tenths, ⟨digit, fits⟩⟩

private def hundredths (whole digits : Nat) (fits : digits < 100 := by decide) : DecimalForm :=
  ⟨whole, .hundredths, ⟨digits, fits⟩⟩

/-- Format the whole part and the exact fractional width carried by a decimal result. -/
private def decimalText (value : DecimalForm) : String :=
  let fractional := value.fractional.val
  let zero := match value.scale with
    | .tenths => ""
    | .hundredths => if fractional < 10 then "0" else ""
  toString value.whole ++ "." ++ zero ++ toString fractional

example : add (999, 1) = 1000 := by decide +kernel
example : subtract ⟨(1000, 1), by decide⟩ = 999 := by decide +kernel
example : multiply (107, 24) = 2568 := by decide +kernel
example : divmod (503, ⟨21, by decide⟩) = (23, 20) := by decide +kernel
example : compareWhole (1000, 999) = .gt := by decide +kernel
example : roundToPlace (149, .hundreds) = 100 := by decide +kernel
example : roundToPlace (150, .hundreds) = 200 := by decide +kernel

private def groupedExpression : EvalExprInput :=
  ⟨.divide (.subtract (.literal 10) (.literal 2)) (.literal 4),
    ⟨2, .divide (.subtract (.literal 10) (.literal 2) (by decide))
      (.literal 4) (by decide) (by decide)⟩⟩

example : evalExpr groupedExpression = 2 := by decide +kernel

example : ¬ ∃ n, (Expr.divide (.literal 5) (.literal 2)).Evaluates n := by
  rintro ⟨n, derivation⟩
  cases derivation with
  | divide left right _ exactness =>
    cases left
    cases right
    omega

example : isPrime ⟨29, by decide⟩ = true := by decide +kernel
example : isPrime ⟨49, by decide⟩ = false := by decide +kernel
example : gcd (⟨48, by decide⟩, ⟨18, by decide⟩) = 6 := by decide +kernel
example : lcm (⟨12, by decide⟩, ⟨18, by decide⟩) = 36 := by decide +kernel
example : fractionPair (reduceFraction (fraction 0 6)) = (0, 1) := by decide +kernel
example : compareFraction (fraction 4 6, fraction 2 3) = .eq := by decide +kernel
example : fractionPair (addFraction (fraction 1 6, fraction 3 4)) = (11, 12) := by decide +kernel
example : fractionPair (subtractFraction
    ⟨(fraction 5 6, fraction 1 3), by decide⟩) = (1, 2) := by decide +kernel
example : fractionPair (multiplyFractionWhole (fraction 3 4, 6)) = (9, 2) := by decide +kernel

example :
    let result := improperToMixed ⟨fraction 8 6, by decide⟩
    (result.whole, result.rem, result.den) = (1, 2, 6) := by decide +kernel

example : fractionPair (mixedToImproper
    ⟨1, 2, 6, by decide, by decide, by decide⟩) = (8, 6) := by decide +kernel
example : decimalText (fractionToDecimal (5, .hundredths)) = "0.05" := by decide +kernel
example : decimalText (fractionToDecimal (10, .hundredths)) = "0.10" := by decide +kernel
example : fractionPair (decimalToFraction (hundredths 0 10)) = (1, 10) := by decide +kernel
example : compareDecimal (tenths 0 1, hundredths 0 10) = .eq := by decide +kernel
example : compareDecimal (tenths 0 1, hundredths 0 5) = .gt := by decide +kernel
example : factors ⟨36, by decide⟩ = [1, 2, 3, 4, 6, 9, 12, 18, 36] := by decide +kernel
example : placeValue (307005, .thousands) = 7000 := by decide +kernel

end Grade4.Examples
