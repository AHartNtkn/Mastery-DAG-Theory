import Std

/-!
# Grade 4 arithmetic task contracts

These 22 contracts follow the frozen task suite in
`../../benchmarks/grade4_tasks.py`. Input types carry domain
restrictions. Sampling bounds do not limit the mathematical domains.

Fractions retain numerator and denominator. Decimals retain fractional width,
with digits padded to that width. Expressions retain the ordered syntax tree
obtained by reading standard precedence, left associativity, and parentheses.
-/

namespace Grade4

abbrev PositiveNat := { n : Nat // 0 < n }
abbrev SubtractInput := { p : Nat × Nat // p.2 ≤ p.1 }
abbrev DivmodInput := Nat × PositiveNat
abbrev PrimeInput := { n : Nat // 2 ≤ n }
abbrev GcdLcmInput := PositiveNat × PositiveNat
abbrev FactorsInput := PositiveNat

def addCorrect (input : Nat × Nat) (result : Nat) : Prop :=
  result = input.1 + input.2

def subtractCorrect (input : SubtractInput) (result : Nat) : Prop :=
  input.val.1 = input.val.2 + result

def multiplyCorrect (input : Nat × Nat) (result : Nat) : Prop :=
  result = input.1 * input.2

/-- `divmodCorrect` specifies the Euclidean quotient and remainder. -/
def divmodCorrect (input : DivmodInput) (result : Nat × Nat) : Prop :=
  input.1 = result.1 * input.2.val + result.2 ∧ result.2 < input.2.val

def compareCorrect (input : Nat × Nat) (result : Ordering) : Prop :=
  match result with
  | .lt => input.1 < input.2
  | .eq => input.1 = input.2
  | .gt => input.2 < input.1

inductive RoundPlace
  | tens | hundreds | thousands
  deriving DecidableEq, Repr

def RoundPlace.value : RoundPlace → Nat
  | .tens => 10
  | .hundreds => 100
  | .thousands => 1000

abbrev RoundToPlaceInput := Nat × RoundPlace

/-- `roundToPlaceCorrect` specifies rounding to the nearest place with ties upward. -/
def roundToPlaceCorrect (input : RoundToPlaceInput) (result : Nat) : Prop :=
  let (n, place) := input
  let unit := place.value
  result = (n / unit + (if unit ≤ 2 * (n % unit) then 1 else 0)) * unit

/-- `Expr` is the syntax tree of a natural-number arithmetic expression. -/
inductive Expr
  | literal (n : Nat)
  | add (left right : Expr)
  | subtract (left right : Expr)
  | multiply (left right : Expr)
  | divide (left right : Expr)
  deriving DecidableEq, Repr

/-- `Expr.Evaluates` relates an expression to its exact natural-number value. -/
inductive Expr.Evaluates : Expr → Nat → Prop
  | literal (n : Nat) : Evaluates (.literal n) n
  | add : Evaluates left a → Evaluates right b → Evaluates (.add left right) (a + b)
  | subtract : Evaluates left a → Evaluates right b → b ≤ a →
      Evaluates (.subtract left right) (a - b)
  | multiply : Evaluates left a → Evaluates right b → Evaluates (.multiply left right) (a * b)
  | divide : Evaluates left a → Evaluates right b → 0 < b → a = q * b →
      Evaluates (.divide left right) q

/-- `EvalExprInput` is an expression with only exact divisions and nonnegative intermediates. -/
abbrev EvalExprInput := { e : Expr // ∃ n, e.Evaluates n }

def evalExprCorrect (input : EvalExprInput) (result : Nat) : Prop :=
  input.val.Evaluates result

def isPrimeCorrect (input : PrimeInput) (result : Bool) : Prop :=
  result = true ↔ ∀ d : Nat, d ∣ input.val → d = 1 ∨ d = input.val

def gcdCorrect (input : GcdLcmInput) (result : Nat) : Prop :=
  result = Nat.gcd input.1.val input.2.val

def lcmCorrect (input : GcdLcmInput) (result : Nat) : Prop :=
  result = Nat.lcm input.1.val input.2.val

/-- `FractionForm` is a displayed fraction with a positive denominator. -/
structure FractionForm where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- `FractionForm.ReducedValue` specifies a rational value in lowest terms. -/
def FractionForm.ReducedValue (result : FractionForm) (num den : Nat) : Prop :=
  Nat.gcd result.num result.den = 1 ∧ result.num * den = num * result.den

def reduceFractionCorrect (input result : FractionForm) : Prop :=
  result.ReducedValue input.num input.den

def compareFractionCorrect (input : FractionForm × FractionForm) (result : Ordering) : Prop :=
  let (left, right) := input
  compareCorrect (left.num * right.den, right.num * left.den) result

def addFractionCorrect (input : FractionForm × FractionForm) (result : FractionForm) : Prop :=
  let (left, right) := input
  result.ReducedValue (left.num * right.den + right.num * left.den) (left.den * right.den)

abbrev SubtractFractionInput := { p : FractionForm × FractionForm //
  p.2.num * p.1.den ≤ p.1.num * p.2.den }

def subtractFractionCorrect (input : SubtractFractionInput) (result : FractionForm) : Prop :=
  let (left, right) := input.val
  result.ReducedValue (left.num * right.den - right.num * left.den) (left.den * right.den)

def multiplyFractionWholeCorrect (input : FractionForm × Nat) (result : FractionForm) : Prop :=
  result.ReducedValue (input.1.num * input.2) input.1.den

abbrev ImproperInput := { f : FractionForm // 2 ≤ f.den ∧ f.den ≤ f.num }

/-- `MixedForm` is a whole part of at least one and a proper fraction of denominator at least two. -/
structure MixedForm where
  whole : Nat
  rem : Nat
  den : Nat
  whole_pos : 0 < whole
  den_ge : 2 ≤ den
  rem_lt : rem < den

def improperToMixedCorrect (input : ImproperInput) (result : MixedForm) : Prop :=
  result.den = input.val.den ∧ input.val.num = result.whole * result.den + result.rem

def mixedToImproperCorrect (input : MixedForm) (result : FractionForm) : Prop :=
  result.den = input.den ∧ result.num = input.whole * input.den + input.rem

/-- `DecimalScale` is a choice of one or two fractional digits. -/
inductive DecimalScale
  | tenths | hundredths
  deriving DecidableEq, Repr

/-- `DecimalScale.value` is the denominator associated with the fractional width. -/
def DecimalScale.value : DecimalScale → Nat
  | .tenths => 10
  | .hundredths => 100

/-- `DecimalForm` is a nonnegative decimal with one or two fractional digits. -/
structure DecimalForm where
  whole : Nat
  scale : DecimalScale
  fractional : Fin scale.value

/-- `DecimalForm.numerator` is the numerator of the decimal at its displayed scale. -/
def DecimalForm.numerator (decimal : DecimalForm) : Nat :=
  decimal.whole * decimal.scale.value + decimal.fractional.val

abbrev DecimalFractionInput := Nat × DecimalScale

def fractionToDecimalCorrect (input : DecimalFractionInput) (result : DecimalForm) : Prop :=
  result.scale = input.2 ∧ result.numerator = input.1

def decimalToFractionCorrect (input : DecimalForm) (result : FractionForm) : Prop :=
  result.ReducedValue input.numerator input.scale.value

def compareDecimalCorrect (input : DecimalForm × DecimalForm) (result : Ordering) : Prop :=
  let (left, right) := input
  compareCorrect (left.numerator * right.scale.value, right.numerator * left.scale.value) result

/-- `factorsCorrect` specifies the strictly increasing list of all positive divisors. -/
def factorsCorrect (input : FactorsInput) (result : List Nat) : Prop :=
  result.Pairwise (· < ·) ∧ ∀ d : Nat, d ∈ result ↔ 0 < d ∧ d ∣ input.val

/-- `Place` is the set of places allowed for place-value extraction. -/
inductive Place
  | ones | tens | hundreds | thousands | tenThousands | hundredThousands
  deriving DecidableEq, Repr

def Place.value : Place → Nat
  | .ones => 1
  | .tens => 10
  | .hundreds => 100
  | .thousands => 1000
  | .tenThousands => 10000
  | .hundredThousands => 100000

abbrev PlaceValueInput := Nat × Place

def placeValueCorrect (input : PlaceValueInput) (result : Nat) : Prop :=
  let (n, place) := input
  result = (n / place.value % 10) * place.value

end Grade4
