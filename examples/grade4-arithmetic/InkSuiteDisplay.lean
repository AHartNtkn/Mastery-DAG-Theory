import InkDisplayDigits
import InkSubtract
import InkPlaces
import InkRound
import InkGcd
import InkReductionLoader

/-! The original printed input rows retain the mathematical operands. -/

set_option autoImplicit false

namespace Grade4.InkSuiteDisplay

open Ink InkDecimal InkBand InkDisplayDigits

theorem subtractionOperands : Function.Injective InkSubtract.displayOperands := by
  intro a b equal
  apply decimalColumns_eq
  apply columns_eq_of_rows <;> intro i
  · have observed := cell_eq equal i 0
    change (displayRows (decimalColumns a.1 a.2)).ink (i, 0) =
        (displayRows (decimalColumns b.1 b.2)).ink (i, 0) at observed
    simpa (disch := omega) [show ¬ (i : Int) < 0 by omega, displayRows, Function.comp_def] using observed
  · have observed := cell_eq equal i (-2)
    change (displayRows (decimalColumns a.1 a.2)).ink (i, 1) =
        (displayRows (decimalColumns b.1 b.2)).ink (i, 1) at observed
    simpa (disch := omega) [show ¬ (i : Int) < 0 by omega, displayRows, Function.comp_def] using observed

theorem subtraction : Function.Injective InkSubtract.display :=
  fun _ _ equal => Subtype.ext (subtractionOperands equal)

private theorem placeColumns_eq {left right : Columns}
    (equal : InkPlaces.displayColumns left = InkPlaces.displayColumns right) :
    left = right :=
  InkDecimal.displayRows_injective (congrArg (fun board : Board limits => {board with pos := (0, 0)}) equal)

theorem placeValue : Function.Injective InkPlaces.displayPlace := by
  intro a b equal
  have operands := decimalColumns_eq (placeColumns_eq equal)
  refine Prod.ext (congrArg (Prod.fst : Nat × Nat → Nat) operands) ?_
  have places := congrArg Prod.snd operands
  generalize a.2 = x at *
  generalize b.2 = y at *
  cases x <;> cases y <;> simp_all [Place.value]

theorem fractionToDecimal : Function.Injective InkPlaces.displayFraction := by
  intro a b equal
  have operands := decimalColumns_eq (placeColumns_eq equal)
  refine Prod.ext (congrArg (Prod.fst : Nat × Nat → Nat) operands) ?_
  have scales := congrArg Prod.snd operands
  generalize a.2 = x at *
  generalize b.2 = y at *
  cases x <;> cases y <;> simp_all [DecimalScale.value]

theorem rounding : Function.Injective InkRound.displayRound := by
  intro a b equal
  have columns : decimalColumns a.1 a.2.value = decimalColumns b.1 b.2.value := by
    apply columns_eq_of_rows <;> intro i
    · have observed := cell_eq equal i 0
      change (if (i : Int) < 0 then none else
        (decimalColumns a.1 a.2.value)[(i : Int).toNat]?.map (digitGlyph ∘ Prod.fst)) =
        (if (i : Int) < 0 then none else
        (decimalColumns b.1 b.2.value)[(i : Int).toNat]?.map (digitGlyph ∘ Prod.fst)) at observed
      simpa [show ¬ (i : Int) < 0 by omega] using observed
    · have observed := cell_eq equal i (-2)
      change (if (i : Int) < 0 then none else
        (decimalColumns a.1 a.2.value)[(i : Int).toNat]?.map (digitGlyph ∘ Prod.snd)) =
        (if (i : Int) < 0 then none else
        (decimalColumns b.1 b.2.value)[(i : Int).toNat]?.map (digitGlyph ∘ Prod.snd)) at observed
      simpa [show ¬ (i : Int) < 0 by omega] using observed
  have operands := decimalColumns_eq columns
  refine Prod.ext (congrArg (Prod.fst : Nat × Nat → Nat) operands) ?_
  have places := congrArg Prod.snd operands
  generalize a.2 = x at *
  generalize b.2 = y at *
  cases x <;> cases y <;> simp_all [RoundPlace.value]

theorem fraction_eq {a b : FractionForm} (num : a.num = b.num) (den : a.den = b.den) :
    a = b := by
  cases a; cases b; cases num; cases den; rfl

theorem reduction : Function.Injective InkReduction.fractionDisplay := by
  intro a b equal
  have columns : decimalColumns a.num a.den ++ [(0, 0)] =
      decimalColumns b.num b.den ++ [(0, 0)] := by
    apply columns_eq_of_rows <;> intro i
    · simpa [InkReduction.fractionDisplay] using cell_eq equal i (-2)
    · simpa [InkReduction.fractionDisplay] using cell_eq equal i 0
  have operands := decimalColumns_eq (List.append_cancel_right columns)
  exact fraction_eq (congrArg Prod.fst operands) (congrArg Prod.snd operands)

theorem gcdOperands {a b c d : Nat}
    (equal : InkGcd.displayOperands a b = InkGcd.displayOperands c d) : (a, b) = (c, d) := by
  let left := decimalColumns a b ++ [(0, 0)]
  let right := decimalColumns c d ++ [(0, 0)]
  have leftRow : (left.map Prod.fst).reverse = (right.map Prod.fst).reverse := by
    apply mapped_digits_eq
    intro i
    have observed := cell_eq equal (-(i : Int) - 2) 0
    have before : -(i : Int) - 2 ≤ -2 := by omega
    have index : (-(-(i : Int) - 2) - 2).toNat = i := by omega
    simpa [InkGcd.displayOperands, left, right, before, index] using observed
  have rightRow : left.map Prod.snd = right.map Prod.snd := by
    apply mapped_digits_eq
    intro i
    simpa only [InkGcd.displayOperands, left, right, List.getElem?_map, Option.map_map,
      Int.toNat_natCast, show ¬((i : Int) ≤ -2 ∧ (-2 : Int) = 0) by omega,
      show (0 : Int) ≤ i by omega, show (-2 : Int) ≠ 0 by decide, and_false,
      ite_false, ite_true, eq_self]
      using cell_eq equal i (-2)
  have columns : left = right := by
    apply columns_eq_of_rows <;> intro i
    · have row := List.reverse_inj.mp leftRow
      simpa [List.getElem?_map, Option.map_map] using
        congrArg (fun digits : List Digit => digits[i]?.map digitGlyph) row
    · simpa [List.getElem?_map, Option.map_map] using
        congrArg (fun digits : List Digit => digits[i]?.map digitGlyph) rightRow
  exact decimalColumns_eq (List.append_cancel_right columns)

theorem gcd : Function.Injective InkGcd.display := by
  intro a b equal
  have operands := gcdOperands equal
  exact Prod.ext (Subtype.ext (congrArg Prod.fst operands)) (Subtype.ext (congrArg Prod.snd operands))

end Grade4.InkSuiteDisplay
