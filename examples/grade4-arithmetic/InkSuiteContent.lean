import Joint
import InkDecimalNotation
import InkExprDisplay

/-! What the Grade 4 questions and answers are about, and how this DAG writes each kind of value.
The task family fixes the kinds. The notations are the DAG's own. -/

set_option autoImplicit false

namespace Grade4.InkSuite

open Ink Contracts InkDecimal InkDecimalNotation

abbrev limits := InkDecimal.limits

/-- The kinds of value. The digits after a decimal point are a kind of their own, because 0.5 and
0.50 are different decimals. An expression is one value, so a DAG is free to choose between infix,
postfix and any other way of writing it. -/
inductive Kind where
  | number
  | places
  | order
  | truth
  | expression

def Value : Kind → Type
  | .number => Nat
  | .places => (scale : DecimalScale) × Fin scale.value
  | .order => Ordering
  | .truth => Bool
  | .expression => Expr

abbrev number (n : Nat) : Sigma Value := ⟨.number, n⟩
abbrev fractionParts (fraction : FractionForm) : List (Sigma Value) := [number fraction.num, number fraction.den]
abbrev decimalParts (value : DecimalForm) : List (Sigma Value) :=
  [number value.whole, ⟨.places, ⟨value.scale, value.fractional⟩⟩]

def ask : (tag : Suite.Tag) → Suite.Input tag → List (Sigma Value)
  | .add, input | .multiply, input | .compare, input => [number input.1, number input.2]
  | .subtract, input => [number input.val.1, number input.val.2]
  | .divmod, input => [number input.1, number input.2.val]
  | .roundToPlace, input => [number input.1, number input.2.value]
  | .placeValue, input => [number input.1, number input.2.value]
  | .fractionToDecimal, input => [number input.1, number input.2.value]
  | .evalExpr, input => [⟨.expression, input.val⟩]
  | .isPrime, input | .factors, input => [number input.val]
  | .gcd, input | .lcm, input => [number input.1.val, number input.2.val]
  | .reduceFraction, input => fractionParts input
  | .compareFraction, input | .addFraction, input => fractionParts input.1 ++ fractionParts input.2
  | .subtractFraction, input => fractionParts input.val.1 ++ fractionParts input.val.2
  | .multiplyFractionWhole, input => fractionParts input.1 ++ [number input.2]
  | .improperToMixed, input => fractionParts input.val
  | .mixedToImproper, input => [number input.whole, number input.rem, number input.den]
  | .decimalToFraction, input => decimalParts input
  | .compareDecimal, input => decimalParts input.1 ++ decimalParts input.2

def reply : (tag : Suite.Tag) → Suite.Answer tag → List (Sigma Value)
  | .add, answer | .subtract, answer | .multiply, answer | .roundToPlace, answer | .evalExpr, answer
  | .gcd, answer | .lcm, answer | .placeValue, answer => [number answer]
  | .divmod, answer => [number answer.1, number answer.2]
  | .compare, answer | .compareFraction, answer | .compareDecimal, answer => [⟨.order, answer⟩]
  | .isPrime, answer => [⟨.truth, answer⟩]
  | .reduceFraction, answer | .addFraction, answer | .subtractFraction, answer
  | .multiplyFractionWhole, answer | .mixedToImproper, answer | .decimalToFraction, answer =>
      fractionParts answer
  | .improperToMixed, answer => [number answer.whole, number answer.rem, number answer.den]
  | .fractionToDecimal, answer => decimalParts answer
  | .factors, answer => answer.map number

/-- The digits after the point, lowest first, with as many as the scale has. -/
def placeDigits (value : Value .places) : List (Glyph limits) :=
  (List.range (InkReduction.fractionalWidth value.1)).map fun i => digitGlyph (InkMultiply.digitAt value.2.val i)

def orderMark : Ordering → Glyph limits
  | .lt => glyph (by decide) (0 : Fin 3)
  | .eq => glyph (by decide) (1 : Fin 3)
  | .gt => glyph (by decide) (2 : Fin 3)

def truthMark : Bool → Glyph limits
  | true => InkFactors.outcomeGlyph 0
  | false => InkFactors.outcomeGlyph 2

/-- A postfix token: a number behind a number sign, or an operation sign alone. -/
def tokenWord : InkExpr.Token → List (Glyph limits)
  | .literal n => 10 :: decimal n
  | .operator kind => [InkExpr.opcode kind]

/-- The home writing of a value. -/
def write : (value : Sigma Value) → Words limits
  | ⟨.number, n⟩ => [decimal n]
  | ⟨.places, value⟩ => [placeDigits value]
  | ⟨.order, order⟩ => [[orderMark order]]
  | ⟨.truth, value⟩ => [[truthMark value]]
  | ⟨.expression, tree⟩ => (InkExpr.postorder tree).map tokenWord

private theorem tokenWord_injective : Function.Injective tokenWord := by
  intro first second same
  match first, second with
  | .literal a, .literal b => exact congrArg _ (decimal_injective (List.cons.inj same).2)
  | .operator a, .operator b =>
    refine congrArg _ ?_
    revert same
    cases a <;> cases b <;> simp [tokenWord, InkExpr.opcode]
  | .literal _, .operator b =>
    cases b <;> exact absurd (List.cons.inj same).1 (by decide)
  | .operator a, .literal _ =>
    cases a <;> exact absurd (List.cons.inj same).1 (by decide)

theorem placeDigits_injective {first second : Value .places}
    (same : placeDigits first = placeDigits second) : first = second := by
  obtain ⟨scale, value⟩ := first
  obtain ⟨other, digits⟩ := second
  have length := congrArg List.length same
  obtain rfl : scale = other := by
    revert length
    cases scale <;> cases other <;> simp [placeDigits, InkReduction.fractionalWidth]
  refine congrArg (Sigma.mk scale) (Fin.ext ?_)
  have bound : ∀ digits : Fin scale.value, digits.val < 10 ^ InkReduction.fractionalWidth scale := by
    intro digits
    have := digits.isLt
    revert digits
    cases scale <;> exact fun digits less => less
  refine InkDisplayDigits.eq_of_digits (bound value) (bound digits) fun i less => ?_
  have cell := congrArg (fun word => word[i]?) same
  simpa [placeDigits, less] using cell

theorem write_injective (kind : Kind) {first second : Value kind}
    (same : write ⟨kind, first⟩ = write ⟨kind, second⟩) : first = second := by
  cases kind with
  | number => exact decimal_injective (List.cons.inj same).1
  | places => exact placeDigits_injective (List.cons.inj same).1
  | order =>
    have same := (List.cons.inj (List.cons.inj same).1).1
    revert same
    cases first <;> cases second <;> first
      | exact fun _ => rfl
      | exact fun marks => absurd marks (by decide)
  | truth =>
    have same := (List.cons.inj (List.cons.inj same).1).1
    revert same
    cases first <;> cases second <;> first
      | exact fun _ => rfl
      | exact fun marks => absurd marks (by decide)
  | expression =>
    exact InkExpr.postorder_injective ((List.map_inj_right fun _ _ same => tokenWord_injective same).mp same)

/-- The home notations. -/
def home (kind : Kind) : Notation limits (Value kind) where
  writes value words := words = write ⟨kind, value⟩
  writable _ := ⟨_, rfl⟩
  readable first second := write_injective kind (first.symm.trans second)

theorem spells_home {values : List (Sigma Value)} {written : List (Words limits)} :
    Spells home values written ↔ written = values.map write := by
  induction values generalizing written with
  | nil => cases written <;> simp [Spells]
  | cons value values ih => cases written <;> simp [Spells, ih, home]

/-- Every digit of listed numbers has a cell once each number's digits have one. -/
theorem displays_numbers {holds : Site → Cell limits → Prop} {numbers : List Nat}
    (each : ∀ value n, numbers[value]? = some n → ∀ place < InkMultiply.width n,
      ∃ site filler, holds site (.glyph value 0 place filler)) :
    Displays holds ((numbers.map number).map write) := by
  intro value word place present
  cases found : numbers[value]? with
  | none =>
    simp [glyphAt, found] at present
  | some n =>
    match word with
    | 0 =>
      refine each value n found place ?_
      simpa [glyphAt, found, write, decimal_length] using present
    | word + 1 => simp [glyphAt, found, write] at present

theorem fst_cell (a b i : Nat) : (decimalColumns a b)[i]?.map (digitGlyph ∘ Prod.fst) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) then
      some (digitGlyph (InkMultiply.digitAt a i)) else none := by
  by_cases inside : i < max (InkMultiply.width a) (InkMultiply.width b)
  · rw [columns_length a b i (by rwa [length_max])]; simp [inside]
  · rw [List.getElem?_eq_none (by rw [length_max]; omega)]; simp [inside]

theorem snd_cell (a b i : Nat) : (decimalColumns a b)[i]?.map (digitGlyph ∘ Prod.snd) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) then
      some (digitGlyph (InkMultiply.digitAt b i)) else none := by
  by_cases inside : i < max (InkMultiply.width a) (InkMultiply.width b)
  · rw [columns_length a b i (by rwa [length_max])]; simp [inside]
  · rw [List.getElem?_eq_none (by rw [length_max]; omega)]; simp [inside]

theorem any_cell (a b i : Nat) (mark : Glyph limits) : (decimalColumns a b)[i]?.map (fun _ => mark) =
    if i < max (InkMultiply.width a) (InkMultiply.width b) then some mark else none := by
  by_cases inside : i < max (InkMultiply.width a) (InkMultiply.width b)
  · rw [columns_length a b i (by rwa [length_max])]; simp [inside]
  · rw [List.getElem?_eq_none (by rw [length_max]; omega)]; simp [inside]

end Grade4.InkSuite
