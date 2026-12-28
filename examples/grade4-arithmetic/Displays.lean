import Board
import Suite

/-! The question side of the Grade 4 worksheets: where each printed mark stands. -/

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

namespace Grade4.InkDecimal

open Ink

abbrev Digit := Fin 10
abbrev Carry := Fin 2
abbrev limits : Limits := ⟨20⟩

def glyph {n : Nat} (bound : n ≤ 20) (x : Fin n) : Glyph limits :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt bound⟩

private theorem glyph_injective {n : Nat} (bound : n ≤ 20) {a b : Fin n}
    (equal : glyph bound a = glyph bound b) : a = b :=
  Fin.ext (congrArg (fun x : Glyph limits => x.val) equal)

def read (board : Board limits) (x y : Int) : Option (Glyph limits) :=
  board.ink (x,y)

abbrev Columns := List (Digit × Digit)

abbrev digitGlyph (d : Digit) : Glyph limits := glyph (by decide) d
abbrev carryGlyph (c : Carry) : Glyph limits := glyph (by decide) c

/-- The positional value of one of the two digit rows. -/
def inputValue (select : Digit × Digit → Digit) : Columns → Nat
  | [] => 0
  | next :: remaining => (select next).val + 10 * inputValue select remaining

def units (n : Nat) : Digit := ⟨n % 10, by omega⟩

/-- Pair the digits of the two operands, padding the shorter row with zeros. -/
def decimalColumns (a b : Nat) : Columns :=
  if a < 10 ∧ b < 10 then [(units a, units b)]
  else (units a, units b) :: decimalColumns (a / 10) (b / 10)
termination_by a + b
decreasing_by omega

theorem decimalColumns_values (a b : Nat) :
    inputValue Prod.fst (decimalColumns a b) = a ∧
    inputValue Prod.snd (decimalColumns a b) = b := by
  rw [decimalColumns]
  split
  · simp [inputValue, units]
    omega
  · have next := decimalColumns_values (a / 10) (b / 10)
    simp [inputValue, units, next.1, next.2]
    omega
termination_by a + b
decreasing_by omega

def displayRows (cols : Columns) : Board limits :=
  ⟨fun (x,y) =>
    if x < 0 then none else
    if y = 0 then (cols[x.toNat]?).map (fun d => digitGlyph d.1) else
    if y = 1 then (cols[x.toNat]?).map (fun d => digitGlyph d.2) else
    if y = 2 ∧ x = 0 then some (carryGlyph 0) else
    if y = 5 ∧ x.toNat = cols.length then some 19 else none,
    (0,0)⟩

/-- Display aligned operand rows, an end marker, and the initial zero carry. -/
def display (input : Nat × Nat) : Board limits :=
  displayRows (decimalColumns input.1 input.2)

/-- The operand-row board uniquely determines its columns. -/
theorem displayRows_injective {left right : Columns} (equal : displayRows left = displayRows right) :
    left = right := by
  apply List.ext_getElem?
  intro index
  have first := congrArg (fun board => read board index 0) equal
  have second := congrArg (fun board => read board index 1) equal
  have nonnegative : ¬ (index : Int) < 0 := by omega
  simp [read, displayRows, nonnegative] at first second
  cases l : left[index]? <;> cases r : right[index]? <;> simp_all
  rename_i a b
  exact Prod.ext (glyph_injective _ first) (glyph_injective _ second)

/-- The canonical decimal worksheet determines both operands. -/
theorem display_injective {first second : Nat × Nat} (same : display first = display second) :
    first = second := by
  have columns := displayRows_injective same
  have firstValues := decimalColumns_values first.1 first.2
  have secondValues := decimalColumns_values second.1 second.2
  rw [columns] at firstValues
  exact Prod.ext (firstValues.1.symm.trans secondValues.1)
    (firstValues.2.symm.trans secondValues.2)

end Grade4.InkDecimal

namespace Grade4.InkBand

open Ink InkDecimal

/-- The positional value of little-endian decimal digits. -/
def digitValue : List Digit → Nat
  | [] => 0
  | digit :: rest => digit.val + 10 * digitValue rest

end Grade4.InkBand

namespace Grade4.InkMultiply

open Ink InkDecimal InkBand

def digitAt (value index : Nat) : Digit := units (value / 10 ^ index)

theorem digitAt_succ (value index : Nat) : digitAt value (index+1) = digitAt (value/10) index := by
  unfold digitAt
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem digitAt_zero (value : Nat) : digitAt value 0 = units value := by simp [digitAt]

def height (i : Nat) : Int := 7 * (i : Int)

def width (n : Nat) := (decimalColumns n 0).length

theorem width_pos (n : Nat) : 0 < width n := by
  unfold width
  rw [decimalColumns]
  split <;> simp

private theorem inputValue_bound (columns : Columns) (select : Digit × Digit → Digit) :
    inputValue select columns < 10 ^ columns.length := by
  induction columns with
  | nil => simp [inputValue]
  | cons p tail ih =>
    have digit := (select p).isLt
    simp only [inputValue, List.length_cons, Nat.pow_succ]
    omega

theorem width_bound (n : Nat) : n < 10 ^ width n := by
  calc
    n = inputValue Prod.fst (decimalColumns n 0) := (decimalColumns_values n 0).1.symm
    _ < 10 ^ width n := inputValue_bound _ _

/-- The left operand is printed once on the bottom row. The right operand is printed once
in the left margin, one digit per band. The accumulator is printed above the left operand. -/
def displayOperands (a b initial w m : Nat) : Board limits :=
  ⟨fun (x,y) =>
    if y = -4 ∧ 0 ≤ x ∧ x % 2 = 0 ∧ x < 2 * (w : Int) then
      some (digitGlyph (digitAt a (x/2).toNat))
    else if y = -3 ∧ 0 ≤ x ∧ x % 2 = 0 ∧ x < 2 * (w : Int) then
      some (digitGlyph (digitAt initial (x/2).toNat))
    else if x = 0 ∧ 0 ≤ y+4 ∧ y+4 ≤ height m ∧ (y+4)%7 = 0 then
      some (digitGlyph 0)
    else if x = 0 ∧ 0 ≤ y+2 ∧ y+2 < height m ∧ (y+2)%7 = 0 then
      some (digitGlyph 0)
    else if x = 0 ∧ 0 ≤ y ∧ y < height m ∧ y%7 = 0 then
      some (digitGlyph (digitAt b (y/7).toNat))
    else none,
  (0,0)⟩

def display (input : Nat × Nat) : Board limits :=
  displayOperands input.1 input.2 0 (width input.1 + width input.2) (width input.2)

end Grade4.InkMultiply

namespace Grade4.InkDisplayDigits

open Ink InkDecimal InkBand

theorem cell_eq {left right : Board limits} (equal : left = right) (x y : Int) :
    left.ink (x, y) = right.ink (x, y) :=
  congrArg (fun board => board.ink (x, y)) equal

@[simp] theorem digitGlyph_eq {a b : Digit} : digitGlyph a = digitGlyph b ↔ a = b :=
  ⟨fun equal => Fin.ext (congrArg (fun g : Glyph limits => g.val) equal), congrArg digitGlyph⟩

theorem mapped_digits_eq {left right : List Digit}
    (equal : ∀ i : Nat, left[i]?.map digitGlyph = right[i]?.map digitGlyph) :
    left = right := by
  apply List.ext_getElem?
  intro i
  specialize equal i
  cases hl : left[i]? <;> cases hr : right[i]? <;> simp_all

theorem digitValue_map (select : Digit × Digit → Digit) (columns : Columns) :
    digitValue (columns.map select) = inputValue select columns := by
  induction columns with
  | nil => rfl
  | cons _ rest ih => simp [digitValue, inputValue, ih]

theorem digitValue_append_zeros (digits : List Digit) (padding : Nat) :
    digitValue (digits ++ List.replicate padding 0) = digitValue digits := by
  induction digits with
  | nil =>
    simp only [List.nil_append, digitValue]
    induction padding with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, digitValue, ih]
  | cons _ _ ih => simp [digitValue, ih]

theorem columns_eq_of_rows {left right : Columns}
    (first : ∀ i : Nat, left[i]?.map (digitGlyph ∘ Prod.fst) =
      right[i]?.map (digitGlyph ∘ Prod.fst))
    (second : ∀ i : Nat, left[i]?.map (digitGlyph ∘ Prod.snd) =
      right[i]?.map (digitGlyph ∘ Prod.snd)) :
    left = right := by
  apply List.ext_getElem?
  intro i
  specialize first i
  specialize second i
  cases hl : left[i]? <;> cases hr : right[i]? <;> simp_all [Prod.ext_iff]

theorem decimalColumns_eq {a b c d : Nat} (equal : decimalColumns a b = decimalColumns c d) :
    (a, b) = (c, d) := by
  have first := congrArg (inputValue Prod.fst) equal
  have second := congrArg (inputValue Prod.snd) equal
  rw [(decimalColumns_values a b).1, (decimalColumns_values c d).1] at first
  rw [(decimalColumns_values a b).2, (decimalColumns_values c d).2] at second
  exact Prod.ext first second

theorem eq_of_digits {a b length : Nat}
    (smallA : a < 10 ^ length) (smallB : b < 10 ^ length)
    (equal : ∀ i < length, InkMultiply.digitAt a i = InkMultiply.digitAt b i) :
    a = b := by
  induction length generalizing a b with
  | zero => simp at smallA smallB; omega
  | succ n ih =>
    have power : 10 ^ (n + 1) = 10 ^ n * 10 := Nat.pow_succ ..
    have head := congrArg Fin.val (equal 0 (by omega))
    simp [InkMultiply.digitAt, units] at head
    have tail : a / 10 = b / 10 := by
      apply ih (by rw [power] at smallA; omega) (by rw [power] at smallB; omega)
      intro i hi
      simpa only [InkMultiply.digitAt_succ] using equal (i + 1) (by omega)
    omega

/-- Equal worksheet rows of decimal digits with sufficient width encode equal values. -/
theorem eq_of_padded_row {a b leftWidth rightWidth : Nat}
    (smallA : a < 10 ^ leftWidth) (smallB : b < 10 ^ rightWidth)
    (equal : ∀ i : Nat,
      (if i < leftWidth then some (digitGlyph (InkMultiply.digitAt a i)) else none) =
      (if i < rightWidth then some (digitGlyph (InkMultiply.digitAt b i)) else none)) :
    a = b := by
  have widths : leftWidth = rightWidth := by
    rcases Nat.lt_trichotomy leftWidth rightWidth with less | equalWidth | greater
    · simpa [less] using equal leftWidth
    · exact equalWidth
    · simpa [greater] using equal rightWidth
  subst rightWidth
  apply eq_of_digits smallA smallB
  intro i hi
  simpa [hi] using equal i

end Grade4.InkDisplayDigits

namespace Grade4.InkSubtract

open Ink InkDecimal

def displayRows (cols : Columns) : Board limits :=
  let addition := InkDecimal.displayRows cols
  { addition with ink := fun (x,y) =>
      if y = -2 then InkDecimal.read addition x 1 else
      if y = 1 then none else
      if y = 2 then none else InkDecimal.read addition x y }

/-- Display the unchanged operands and their width. -/
def displayOperands (input : Nat × Nat) : Board limits :=
  displayRows (decimalColumns input.1 input.2)

def display (input : SubtractInput) : Board limits := displayOperands input.val

end Grade4.InkSubtract

namespace Grade4.InkCompare

open Ink InkDecimal

def display := InkSubtract.displayOperands

end Grade4.InkCompare

namespace Grade4.InkCompareDecimal

open Ink InkDecimal InkBand

abbrev Printed := Fin 11
abbrev PrintedColumns := List (Printed × Printed)
def printDigit (d : Digit) : Printed := ⟨d.val, by omega⟩
private def align (d : Printed) : Digit := if h : d.val < 10 then ⟨d.val,h⟩ else 0
abbrev inkDigit (d : Printed) : Glyph limits := glyph (by decide) d

def hundredths (d : DecimalForm) : Printed :=
  match d.scale with
  | .tenths => 10
  | .hundredths => printDigit (units d.fractional.val)

def tenths (d : DecimalForm) : Printed :=
  printDigit (units (match d.scale with
    | .tenths => d.fractional.val
    | .hundredths => d.fractional.val / 10))

def printed (input : DecimalForm × DecimalForm) : PrintedColumns :=
  (hundredths input.1, hundredths input.2) :: (tenths input.1, tenths input.2) ::
    (decimalColumns input.1.whole input.2.whole).map (fun p => (printDigit p.1, printDigit p.2))

def canvas (cols : PrintedColumns) (written : Nat) (cursor : Site) : Board limits :=
  ⟨fun (x,y) => if x < 0 then none else
    if y = -5 then cols[x.toNat]?.map (inkDigit ∘ Prod.fst) else
    if y = -6 then cols[x.toNat]?.map (inkDigit ∘ Prod.snd) else
    if y = -7 ∧ x = 2 then some 19 else
    if y = -8 ∧ x = 2 then some 19 else
    if y = 5 ∧ x.toNat = cols.length then some 19 else
    if x.toNat < written ∧ y = 0 then cols[x.toNat]?.map (digitGlyph ∘ align ∘ Prod.fst) else
    if x.toNat < written ∧ y = -2 then cols[x.toNat]?.map (digitGlyph ∘ align ∘ Prod.snd) else none,
    cursor⟩

/-- The hundredths cell holds blank-place glyph 10 when the number displays only tenths. -/
def display (input : DecimalForm × DecimalForm) : Board limits := canvas (printed input) 0 (0,-2)

private def aligned (cols : PrintedColumns) : Columns :=
  cols.map fun p => (align p.1, align p.2)

private theorem align_digit (d : Digit) : align (printDigit d) = d := by
  apply Fin.ext
  simp [align, printDigit, d.isLt]

private theorem forward_value (input : DecimalForm × DecimalForm) :
    inputValue Prod.fst (aligned (printed input)) =
      input.1.numerator * (100 / input.1.scale.value) ∧
    inputValue Prod.snd (aligned (printed input)) =
      input.2.numerator * (100 / input.2.scale.value) := by
  have sameRow (cols : Columns) :
      aligned (cols.map fun p => (printDigit p.1, printDigit p.2)) = cols := by
    induction cols with
    | nil => rfl
    | cons head tail ih =>
      change (align (printDigit head.1), align (printDigit head.2)) ::
        aligned (tail.map fun p => (printDigit p.1, printDigit p.2)) = _
      rw [ih, align_digit, align_digit]
  have unpack :
      aligned (printed input) = (align (hundredths input.1), align (hundredths input.2)) ::
        (align (tenths input.1), align (tenths input.2)) :: decimalColumns input.1.whole input.2.whole := by
    change _ :: _ :: aligned _ = _
    rw [sameRow]
  rw [unpack]
  obtain ⟨left, right⟩ := decimalColumns_values input.1.whole input.2.whole
  obtain ⟨⟨lw, ls, lf⟩, ⟨rw, rs, rf⟩⟩ := input
  constructor
  · cases ls <;> simp [inputValue, left, hundredths, tenths, align_digit, DecimalForm.numerator,
      DecimalScale.value, units, show align 10 = 0 by decide] <;>
      have bound := lf.isLt <;> simp [DecimalScale.value] at bound <;> omega
  · cases rs <;> simp [inputValue, right, hundredths, tenths, align_digit, DecimalForm.numerator,
      DecimalScale.value, units, show align 10 = 0 by decide] <;>
      have bound := rf.isLt <;> simp [DecimalScale.value] at bound <;> omega

/-- The written columns determine both decimal forms, including their displayed scales. -/
theorem display_injective : Function.Injective display := by
  intro a b equal
  have printedEqual : printed a = printed b := by
    apply List.ext_getElem?
    intro i
    have left := congrArg (fun board : Board limits => board.ink (i, -5)) equal
    have right := congrArg (fun board : Board limits => board.ink (i, -6)) equal
    simp [display, canvas, show ¬ (i : Int) < 0 by omega] at left right
    cases ha : (printed a)[i]? <;> cases hb : (printed b)[i]? <;>
      simp_all [Prod.ext_iff]
    exact ⟨Fin.ext (congrArg (fun g : Glyph limits => g.val) left),
      Fin.ext (congrArg (fun g : Glyph limits => g.val) right)⟩
  have first : hundredths a.1 = hundredths b.1 :=
    congrArg (fun cols : PrintedColumns => (cols.headD (0, 0)).1) printedEqual
  have second : hundredths a.2 = hundredths b.2 :=
    congrArg (fun cols : PrintedColumns => (cols.headD (0, 0)).2) printedEqual
  have decimal_eq (x y : DecimalForm) (p : hundredths x = hundredths y)
      (value : x.numerator * (100 / x.scale.value) = y.numerator * (100 / y.scale.value)) :
      x = y := by
    obtain ⟨xw, xs, xf⟩ := x
    obtain ⟨yw, ys, yf⟩ := y
    have xBound := xf.isLt
    have yBound := yf.isLt
    have place := congrArg (fun d : Printed => d.val) p
    cases xs <;> cases ys <;> simp [hundredths, printDigit, units,
      DecimalForm.numerator, DecimalScale.value] at place value xBound yBound
    all_goals
      first
      | omega
      | have sameWhole : xw = yw := by omega
        have sameFraction : xf = yf := Fin.ext (by omega)
        cases sameWhole; cases sameFraction; rfl
  apply Prod.ext
  · apply decimal_eq a.1 b.1 first
    rw [← (forward_value a).1, ← (forward_value b).1, printedEqual]
  · apply decimal_eq a.2 b.2 second
    rw [← (forward_value a).2, ← (forward_value b).2, printedEqual]

end Grade4.InkCompareDecimal

namespace Grade4.InkDivide

open Ink InkDecimal InkBand

/-- The dividend is written once, most significant digit first. -/
def dividendDigits (input : DivmodInput) : List Digit :=
  ((decimalColumns input.1 0).map Prod.fst).reverse

/-- Align the divisor against the zero remainder, reserving an extra high place. -/
def initialColumns (input : DivmodInput) : Columns :=
  let divisor := (decimalColumns 0 input.2.val).map Prod.snd
  let width := max (dividendDigits input).length divisor.length + 1
  (divisor ++ List.replicate (width - divisor.length) 0).map (fun d => (0,d))

/-- Print each operand once and leave the work area empty. -/
def display (input : DivmodInput) : Board limits :=
  let digits := dividendDigits input
  let columns := initialColumns input
  ⟨fun (x,y) =>
    if x ≤ -2 ∧ y = 0 then digits[(-x-2).toNat]?.map digitGlyph
    else if 0 ≤ x then
      if y = 0 then columns[x.toNat]?.map (digitGlyph ∘ Prod.fst)
      else if y = -2 then columns[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

/-- The same long division is used when converting an improper fraction. -/
def asDivisionInput (input : ImproperInput) : DivmodInput :=
  (input.val.num, ⟨input.val.den, by have h := input.property.1; omega⟩)

def displayImproper (input : ImproperInput) : Board limits := display (asDivisionInput input)

end Grade4.InkDivide

namespace Grade4.InkTranslate

open Ink

variable {bound : Limits}

/-- Shift both the marks and the cursor by the same displacement. -/
def translate (east north : Int) (board : Board bound) : Board bound :=
  ⟨fun (x,y) => board.ink (x-east,y-north), (board.pos.1+east,board.pos.2+north)⟩

end Grade4.InkTranslate

namespace Grade4.InkDivide

open Ink InkDecimal

theorem inputValue_map (get : Digit × Digit → Digit) (cols : Columns) :
    inputValue get cols = InkBand.digitValue (cols.map get) := by
  induction cols with
  | nil => rfl
  | cons head tail ih => simp [inputValue, InkBand.digitValue, ih]

end Grade4.InkDivide

namespace Grade4.InkGcd

open Ink InkDecimal InkDivide InkBand

/-- Write the two input operands with an extra high place for long division. -/
def displayOperands (a b : Nat) : Board limits :=
  let cols := decimalColumns a b ++ [(0,0)]
  let left := (cols.map Prod.fst).reverse
  ⟨fun (x,y) =>
    if x ≤ -2 ∧ y = 0 then left[(-x-2).toNat]?.map digitGlyph
    else if 0 ≤ x then
      if y = 0 then cols[x.toNat]?.map (fun _ => digitGlyph 0)
      else if y = -2 then cols[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

def display (input : GcdLcmInput) : Board limits :=
  displayOperands input.1.val input.2.val

end Grade4.InkGcd

namespace Grade4.InkReduction

open Ink InkDecimal InkBand

/-- Display an unreduced fraction with a spare high place for division. -/
def fractionDisplay (input : FractionForm) : Board limits :=
  let columns := decimalColumns input.num input.den ++ [(0,0)]
  ⟨fun (x,y) =>
    if 0 ≤ x then
      if y = -2 then columns[x.toNat]?.map (digitGlyph ∘ Prod.fst)
      else if y = 0 then columns[x.toNat]?.map (digitGlyph ∘ Prod.snd)
      else none
    else none, (0,0)⟩

/-- The displayed fractional width is one or two places. -/
def fractionalWidth : DecimalScale → Nat
  | .tenths => 1
  | .hundredths => 2

/-- Little-endian digits of the displayed coefficient, retaining its fractional
places and one spare high cell. -/
def coefficientDigits (input : DecimalForm) : List Digit :=
  let places := fractionalWidth input.scale
  let whole := (decimalColumns input.whole 0).map Prod.fst
  let fraction := (List.range places).map (fun i => units (input.fractional.val / 10^i))
  fraction ++ whole ++ [0]

/-- Write the raw coefficient digits and mark the fractional places on a separate
guide row. The denominator row starts blank. -/
def decimalDisplay (input : DecimalForm) : Board limits :=
  let places := fractionalWidth input.scale
  let coefficient := coefficientDigits input
  ⟨fun (x,y) =>
    if y = -2 ∧ 0 ≤ x then coefficient[x.toNat]?.map digitGlyph
    else if y = 6 ∧ -4 ≤ x ∧ (x+4).toNat < places then some (digitGlyph 0)
    else none, (0,0)⟩

private theorem digitValue_append (front rest : List Digit) :
    digitValue (front ++ rest) = digitValue front + 10 ^ front.length * digitValue rest := by
  induction front with
  | nil => simp [digitValue]
  | cons d ds ih =>
    simp [digitValue, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

/-- The raw coefficient digits are the decimal's value at its displayed scale. -/
theorem coefficientDigits_value (input : DecimalForm) :
    digitValue (coefficientDigits input) = input.numerator := by
  have whole := (decimalColumns_values input.whole 0).1
  rw [InkDivide.inputValue_map] at whole
  cases input with
  | mk wholePart scale fractional =>
    cases scale with
    | tenths =>
      have bound : fractional.val < 10 := fractional.isLt
      simp [coefficientDigits, fractionalWidth, digitValue_append, digitValue, units,
        DecimalForm.numerator, DecimalScale.value, List.range_succ, whole, Nat.mod_eq_of_lt bound]
      omega
    | hundredths =>
      have bound : fractional.val < 100 := fractional.isLt
      have small : fractional.val / 10 < 10 := by omega
      have split := Nat.mod_add_div fractional.val 10
      simp [coefficientDigits, fractionalWidth, digitValue_append, digitValue, units,
        DecimalForm.numerator, DecimalScale.value, List.range_succ, whole, Nat.mod_eq_of_lt small]
      omega

end Grade4.InkReduction

namespace Grade4.InkExpr

open Ink InkDecimal InkMultiply InkBand InkDisplayDigits

inductive Operator where
  | add | subtract | multiply | divide
  deriving DecidableEq, Repr

inductive Token where
  | literal (value : Nat)
  | operator (kind : Operator)
  deriving DecidableEq, Repr

def postorder : Expr → List Token
  | .literal n => [.literal n]
  | .add left right => postorder left ++ postorder right ++ [.operator .add]
  | .subtract left right => postorder left ++ postorder right ++ [.operator .subtract]
  | .multiply left right => postorder left ++ postorder right ++ [.operator .multiply]
  | .divide left right => postorder left ++ postorder right ++ [.operator .divide]

def literalWidths (tokens : List Token) : Nat :=
  (tokens.map fun
    | .literal n => InkMultiply.width n
    | .operator _ => 0).sum

/-- Width uses only digits already present in the syntax. -/
def worksheetWidth (e : Expr) := 1 + literalWidths (postorder e)

def opcode : Operator → Glyph limits
  | .add => 11
  | .subtract => 12
  | .multiply => 13
  | .divide => 14

def tokenGlyph : Token → Glyph limits
  | .literal _ => 10
  | .operator kind => opcode kind

/-- Anchor positions leave an independent arithmetic workspace around each token. -/
def pitch (width : Nat) : Int := 4 * (width : Int) + 30
def anchor (width index : Nat) : Int := pitch width * (index : Int)

def displayTokens (width : Nat) (tokens : List Token) : Board limits :=
  { pos := (0,0)
    ink := fun (x,y) =>
      let k := (x / pitch width).toNat
      let i := x % pitch width
      if x < 0 then none else
      if y = 0 then
        if i = 0 then
          if k = tokens.length then some 15 else tokens[k]?.map tokenGlyph
        else if k < tokens.length then some 16 else none
      else if y = 1 then
        if i = 0 ∧ k < tokens.length then some 17 else none
      else if y = 2 ∧ i < (width : Int) then
        match tokens[k]? with
        | some (.literal n) => some (digitGlyph (digitAt n i.toNat))
        | _ => none
      else none }

def display (input : EvalExprInput) : Board limits :=
  displayTokens (worksheetWidth input.val) (postorder input.val)

abbrev gap : Glyph limits := 16
abbrev terminator : Glyph limits := 15

/-- The immutable horizontal track consists of token cells, with marked gaps
between successive tokens and a visible ending cell. -/
structure Rail (board : Board limits) (width : Nat) (tokens : List Token) : Prop where
  token : ∀ i ≤ tokens.length, board.ink (anchor width i, 0) =
    if i = tokens.length then some terminator else tokens[i]?.map tokenGlyph
  gapCell : ∀ i < tokens.length, ∀ dx : Int, 0 < dx → dx < pitch width →
    board.ink (anchor width i + dx, 0) = some gap

theorem pitch_pos (width : Nat) : 0 < pitch width := by simp [pitch]; omega

theorem anchor_coordinate (width i : Nat) (dx : Int) (lower : 0 ≤ dx)
    (upper : dx < pitch width) :
    0 ≤ anchor width i + dx ∧
    ((anchor width i + dx) / pitch width).toNat = i ∧
    (anchor width i + dx) % pitch width = dx := by
  have positive := pitch_pos width
  have nonnegative : 0 ≤ anchor width i := Int.mul_nonneg (by omega : 0 ≤ pitch width)
    (Int.natCast_nonneg _)
  have divide : (anchor width i + dx) / pitch width = (i : Int) := by
    rw [anchor, Int.mul_comm, Int.add_comm, Int.add_mul_ediv_right _ _ (by omega : pitch width ≠ 0),
      Int.ediv_eq_zero_of_lt lower upper, Int.zero_add]
  refine ⟨by omega, by simp [divide], ?_⟩
  rw [anchor, Int.mul_comm, Int.add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt lower upper]

theorem display_rail (width : Nat) (tokens : List Token) :
    Rail (displayTokens width tokens) width tokens := by
  constructor
  · intro i within
    have h := anchor_coordinate width i 0 (by decide) (pitch_pos width)
    simp only [Int.add_zero] at h
    simp [displayTokens, Int.not_lt.mpr h.1, h.2.1, h.2.2]
  · intro i hi dx lo up
    obtain ⟨xNonneg, block, cell⟩ := anchor_coordinate width i dx (by omega) up
    simp [displayTokens, xNonneg, block, cell, hi, show dx ≠ 0 by omega]

theorem display_literal_cell (width i place : Nat) (tokens : List Token) (n : Nat)
    (literal : tokens[i]? = some (.literal n)) (belowPitch : (place : Int) < pitch width) :
    (displayTokens width tokens).ink (anchor width i+(place : Int),2) =
      if place < width then some (digitGlyph (InkMultiply.digitAt n place)) else none := by
  obtain ⟨nonnegative, index, atPlace⟩ :=
    anchor_coordinate width i (place : Int) (by omega) belowPitch
  simp [displayTokens, Int.not_lt.mpr nonnegative, index, atPlace, literal]

private def parse : List Token → List Expr → Option (List Expr)
  | [], stack => some stack
  | .literal n :: tail, stack => parse tail (.literal n :: stack)
  | .operator kind :: tail, right :: left :: stack =>
    parse tail ((match kind with
      | .add => .add left right
      | .subtract => .subtract left right
      | .multiply => .multiply left right
      | .divide => .divide left right) :: stack)
  | .operator _ :: _, _ => none

private theorem parse_postorder (expr : Expr) (tail : List Token) (stack : List Expr) :
    parse (postorder expr ++ tail) stack = parse tail (expr :: stack) := by
  induction expr generalizing tail stack with
  | literal => rfl
  | add left right ihLeft ihRight | subtract left right ihLeft ihRight
  | multiply left right ihLeft ihRight | divide left right ihLeft ihRight =>
    simp [postorder, List.append_assoc, ihLeft, ihRight, parse]

theorem postorder_injective : Function.Injective postorder := by
  intro a b equal
  have parsed := congrArg (fun tokens => parse (tokens ++ []) []) equal
  simpa only [parse_postorder, parse, Option.some.injEq, List.cons.injEq, and_true] using parsed

private theorem starts_literal (e : Expr) : ∃ n, (postorder e)[0]? = some (.literal n) := by
  induction e with
  | literal n => exact ⟨n, rfl⟩
  | add l _ ih _ | subtract l _ ih _ | multiply l _ ih _ | divide l _ ih _ =>
    obtain ⟨n, first⟩ := ih
    have positive : 0 < (postorder l).length := List.getElem?_eq_some_iff.mp first |>.choose
    exact ⟨n, by simp [postorder, List.append_assoc, List.getElem?_append_left positive, first]⟩

private theorem first_cell (e : Expr) (i n : Nat)
    (start : (postorder e)[0]? = some (.literal n))
    (below : i < pitch (worksheetWidth e)) :
    (displayTokens (worksheetWidth e) (postorder e)).ink (i, 2) =
      if i < worksheetWidth e then some (digitGlyph (digitAt n i)) else none := by
  simpa [anchor] using display_literal_cell (worksheetWidth e) 0 i (postorder e) n start below

private theorem width_eq {a b : Expr}
    (equal : displayTokens (worksheetWidth a) (postorder a) =
      displayTokens (worksheetWidth b) (postorder b)) :
    worksheetWidth a = worksheetWidth b := by
  obtain ⟨x, hx⟩ := starts_literal a
  obtain ⟨y, hy⟩ := starts_literal b
  rcases Nat.lt_trichotomy (worksheetWidth a) (worksheetWidth b) with smaller | same | larger
  · have observed := cell_eq equal (worksheetWidth a : Nat) 2
    rw [first_cell a _ x hx (by simp [pitch]; omega),
      first_cell b _ y hy (by simp [pitch]; omega)] at observed
    simp [smaller] at observed
  · exact same
  · have observed := cell_eq equal (worksheetWidth b : Nat) 2
    rw [first_cell a _ x hx (by simp [pitch]; omega),
      first_cell b _ y hy (by simp [pitch]; omega)] at observed
    simp [larger] at observed

private theorem end_distinct (token : Token) : tokenGlyph token ≠ terminator := by
  cases token with
  | literal => change (10 : Glyph limits) ≠ terminator; decide
  | operator kind => cases kind <;> decide

theorem literal_width_le {tokenList : List Token} {n : Nat} (member : Token.literal n ∈ tokenList) :
    width n ≤ literalWidths tokenList := by
  induction tokenList with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | rest
    · simp [literalWidths]
    · have smaller := ih rest
      unfold literalWidths at *
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem literal_fits {tokenList : List Token} {i n : Nat}
    (literal : tokenList[i]? = some (.literal n)) : n < 10 ^ (1 + literalWidths tokenList) := by
  have widthLe := literal_width_le (List.mem_of_getElem? literal)
  exact Nat.lt_of_lt_of_le (width_bound n) (Nat.pow_le_pow_right (by decide) (by omega))

theorem display_injective : Function.Injective display := by
  intro a b equal
  apply Subtype.ext
  apply postorder_injective
  let left := postorder a.val
  let right := postorder b.val
  let w := worksheetWidth a.val
  change displayTokens w left = displayTokens (worksheetWidth b.val) right at equal
  have widths : worksheetWidth b.val = w := (width_eq equal).symm
  rw [widths] at equal
  have railA := display_rail w left
  have railB := display_rail w right
  have lengths : left.length = right.length := by
    rcases Nat.lt_trichotomy left.length right.length with less | same | greater
    · have observed := cell_eq equal (anchor w left.length) 0
      rw [railA.token _ (by omega), railB.token _ (by omega)] at observed
      rw [ite_eq_left rfl, ite_eq_right (by omega), List.getElem?_eq_getElem less] at observed
      exact (end_distinct right[left.length] (by simpa using observed.symm)).elim
    · exact same
    · have observed := cell_eq equal (anchor w right.length) 0
      rw [railA.token _ (by omega), railB.token _ (by omega)] at observed
      rw [ite_eq_left rfl, ite_eq_right (by omega), List.getElem?_eq_getElem greater] at observed
      exact (end_distinct left[right.length] (by simpa using observed)).elim
  change left = right
  apply List.ext_getElem?
  intro i
  by_cases within : i < left.length
  · have inRight : i < right.length := by omega
    have printed := cell_eq equal (anchor w i) 0
    rw [railA.token _ (by omega), railB.token _ (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)] at printed
    have ha : left[i]? = some left[i] := List.getElem?_eq_getElem within
    have hb : right[i]? = some right[i] := List.getElem?_eq_getElem inRight
    rw [ha, hb] at printed ⊢
    cases ta : left[i] with
    | literal n =>
      cases tb : right[i] with
      | literal m =>
        apply congrArg (some ∘ Token.literal)
        have nFits : n < 10 ^ w := literal_fits (ha.trans (congrArg some ta))
        have mFits : m < 10 ^ w := by
          rw [← widths]
          exact literal_fits (hb.trans (congrArg some tb))
        apply eq_of_digits nFits mFits
        intro j hj
        have observed := cell_eq equal (anchor w i + (j : Int)) 2
        have below : (j : Int) < pitch w := by simp [pitch]; omega
        rw [display_literal_cell w i j left n (ha.trans (congrArg some ta)) below,
          display_literal_cell w i j right m (hb.trans (congrArg some tb)) below] at observed
        simpa [hj] using observed
      | operator op =>
        rw [ta, tb] at printed
        cases op <;> simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed <;>
          exfalso <;> revert printed <;> decide
    | operator op =>
      cases tb : right[i] with
      | literal m =>
        rw [ta, tb] at printed
        cases op <;> simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed <;>
          exfalso <;> revert printed <;> decide
      | operator kind =>
        rw [ta, tb] at printed
        cases op <;> cases kind <;> first
        | rfl
        | simp only [Option.map_some, Option.some.injEq, tokenGlyph, opcode] at printed
          exfalso
          revert printed
          decide
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Grade4.InkExpr

namespace Grade4.InkFractionOrder

open Ink InkBand InkDecimal

abbrev OrderMark := Fin 3

end Grade4.InkFractionOrder

namespace Grade4.InkFactors

open Ink InkDecimal InkBand InkDivide

private abbrev Outcome := Fin 4

def outcomeGlyph (mark : Outcome) : Glyph limits :=
  ⟨14 + mark.val, by change 14 + mark.val < 20; have := mark.isLt; omega⟩

def displayFactors (input : FactorsInput) : Board limits := InkGcd.displayOperands input.val 1

def displayPrime (input : PrimeInput) : Board limits := InkGcd.displayOperands input.val 2

end Grade4.InkFactors

namespace Grade4.InkFractionCompare

open Ink InkBand InkDecimal
open InkMultiply (digitAt width)

def columns (input : FractionForm × FractionForm) : Nat :=
  max (width input.1.num) (width input.2.num) + max (width input.1.den) (width input.2.den)

def bands (input : FractionForm × FractionForm) : Nat :=
  max (width input.1.den) (width input.2.den)

/-- Each fraction's numerator lies along the bottom of its track. Its denominator lies
along the left margin of that same track. Neutral zero padding matches the track sizes. -/
def displayCell (input : FractionForm × FractionForm) (x y : Int) : Option (Glyph limits) :=
  let w := columns input
  let top := 7 * (bands input : Int)
    let right := x%4 = 2
    let f := if right then input.2 else input.1
    let margin := x = 0 ∨ x = 2
    let digitColumn := 0 ≤ x ∧ x < 4*(w : Int) ∧ (x%4 = 0 ∨ right)
    if y = -4 ∧ digitColumn then
      some (digitGlyph (digitAt f.num (x/4).toNat))
    else if y = -3 ∧ digitColumn then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y+4 ∧ y+4 ≤ top ∧ (y+4)%7 = 0 then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y+2 ∧ y+2 < top ∧ (y+2)%7 = 0 then some (digitGlyph 0)
    else if margin ∧ 0 ≤ y ∧ y < top ∧ y%7 = 0 then
      some (digitGlyph (digitAt f.den (y/7).toNat))
    else if x = 0 ∧ y = top - 2 then some (glyph (by decide) (1 : InkFractionOrder.OrderMark))
    else none

def display (input : FractionForm × FractionForm) : Board limits :=
  ⟨fun (x,y) => displayCell input x y, (0,0)⟩

end Grade4.InkFractionCompare

namespace Grade4.InkFractionArithmetic

open Ink InkDecimal InkBand

abbrev origin : Int := 30
private abbrev railMark : Glyph limits := 19
private abbrev upperRailMark : Glyph limits := 18

def worksheetRails (top panel : Int) (x y : Int) : Option (Glyph limits) :=
  if x = -10 ∧ 5 ≤ y ∧ y ≤ top then
    some (if 20 ≤ y then upperRailMark else railMark)
  else if y = 20 ∧ -10 ≤ x ∧ x ≤ panel then some railMark
  else if y = top+4 ∧ -10 ≤ x ∧ x ≤ panel then some (if x ≤ 0 then railMark else upperRailMark)
  else if x = panel-3 ∧ origin ≤ y ∧ y ≤ top then some railMark
  else none

def panelWidth (input : FractionForm × FractionForm) : Nat :=
  max (InkFractionCompare.columns input+1) (2*InkFractionCompare.bands input)

def panelX (input : FractionForm × FractionForm) : Int := 4*(panelWidth input : Int)+10

/-- The second panel starts blank apart from neutral zeros and routing guides
determined from the displayed operand widths. -/
def display (input : FractionForm × FractionForm) : Board limits :=
  let raw := InkTranslate.translate 0 origin (InkFractionCompare.display input)
  let w := panelWidth input
  let m := InkFractionCompare.bands input
  let panel := panelX input
  let top := origin + InkMultiply.height m
  let empty := InkTranslate.translate panel origin (InkMultiply.displayOperands 0 0 0 w m)
  ⟨fun (x,y) =>
    if x ≥ panel then
      if (x = panel ∧ origin ≤ y ∧ y < top ∧ (y-origin)%7 = 0) ∨
          (y = origin-4 ∧ x-panel < 2*(m : Int)) then none
      else (empty.ink (x,y)).or (worksheetRails top panel x y)
    else (raw.ink (x,y)).or (worksheetRails top panel x y),
    (0,origin)⟩

def wholeDisplay (input : FractionForm × Nat) : Board limits :=
  let w := InkMultiply.width input.1.num + InkMultiply.width input.2 + InkMultiply.width input.1.den
  let m := InkMultiply.width input.2
  let top := origin+InkMultiply.height m
  let multiplication := InkTranslate.translate 0 origin
    (InkMultiply.displayOperands input.1.num input.2 0 w m)
  ⟨fun (x,y) =>
    if y = top+3 ∧ 0 ≤ x ∧ x < 4*(w : Int) ∧ x%4 = 0 then
      some (digitGlyph (InkMultiply.digitAt input.1.den (x/4).toNat))
    else (multiplication.ink (x,y)).or (worksheetRails top 0 x y),
    (0,origin)⟩

def subtractDisplay (input : SubtractFractionInput) : Board limits := display input.val

end Grade4.InkFractionArithmetic

namespace Grade4.InkLcm

open Ink InkDecimal
open InkMultiply (width digitAt)

def worksheetWidth (a b : Nat) : Nat := width a + width b

/-- The two initial entries are the given bases. The same printed digits
identify each list's fixed increment. -/
def display (input : GcdLcmInput) : Board limits :=
  let a := input.1.val
  let b := input.2.val
  let w := worksheetWidth a b
  ⟨fun (x,y) =>
    if (y = -4 ∨ y = -3) ∧ 0 ≤ x ∧ x < 4*(w : Int) ∧ (x%4 = 0 ∨ x%4 = 2) then
      some (digitGlyph (digitAt (if x%4 = 0 then a else b) (x/4).toNat))
    else none,
    (0,0)⟩

end Grade4.InkLcm

namespace Grade4.InkPlaces

open Ink InkDecimal InkBand

def displayColumns (columns : Columns) : Board limits :=
  { (displayRows columns) with pos := (0,4) }

def displayPlace (input : PlaceValueInput) : Board limits :=
  displayColumns (decimalColumns input.1 input.2.value)

def displayFraction (input : DecimalFractionInput) : Board limits :=
  displayColumns (decimalColumns input.1 input.2.value)

end Grade4.InkPlaces

namespace Grade4.InkRound

open Ink InkDecimal InkBand InkPlaces

def roundColumns (cols : Columns) : Board limits :=
  ⟨fun (x,y) => if x < 0 then none else
    if y = 0 then cols[x.toNat]?.map (digitGlyph ∘ Prod.fst) else
    if y = 1 then cols[x.toNat]?.map (fun _ => digitGlyph 0) else
    if y = -2 then cols[x.toNat]?.map (digitGlyph ∘ Prod.snd) else
    if y = 5 ∧ x.toNat = cols.length then some 19 else none, (0,0)⟩

def displayRound (input : RoundToPlaceInput) : Board limits :=
  roundColumns (decimalColumns input.1 input.2.value)

end Grade4.InkRound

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

namespace Grade4.InkMixed

open Ink InkMultiply
open InkDecimal (limits)

private def responseWidth (input : MixedForm) : Nat :=
  width input.whole + width input.den

def display (input : MixedForm) : Board limits :=
  displayOperands input.whole input.den input.rem (responseWidth input) (width input.den)

end Grade4.InkMixed

namespace Grade4.InkSuiteDisplay

open Ink InkDecimal InkBand InkMultiply InkDisplayDigits
open InkFractionArithmetic (origin panelX panelWidth worksheetRails)
open InkFractionCompare (columns bands displayCell)

theorem fits {n count : Nat} (enough : width n ≤ count) : n < 10 ^ count :=
  Nat.lt_of_lt_of_le (width_bound n) (Nat.pow_le_pow_right (by decide) enough)

theorem multiplication_bottom (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (2 * (i : Int), -4) =
      if i < w then some (digitGlyph (digitAt a i))
      else if i = 0 then some (digitGlyph 0) else none := by
  have start : 2 * (i : Int) = 0 ↔ i = 0 := by omega
  simp [displayOperands, height, start, show (0 : Int) ≤ 7 * m by omega, show (0 : Int) ≤ 2 * i by omega]

theorem multiplication_margin (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (0, height i) =
      if i < m then some (digitGlyph (digitAt b i)) else none := by
  simp [displayOperands, height,
    show 7 * (i : Int) ≠ -4 by omega, show 7 * (i : Int) ≠ -3 by omega,
    show (0 : Int) ≤ 7 * i by omega]

private theorem multiplication_initial (a b initial w m i : Nat) :
    (displayOperands a b initial w m).ink (2 * (i : Int), -3) =
      if i < w then some (digitGlyph (digitAt initial i)) else none := by
  simp [displayOperands, show (0 : Int) ≤ 2 * i by omega]

private theorem sameMultiplication
    {a b initial w m a' b' initial' w' m' : Nat}
    (leftFits : width a ≤ w) (rightFits : width a' ≤ w')
    (leftHeader : width b ≤ m) (rightHeader : width b' ≤ m')
    (equal : displayOperands a b initial w m = displayOperands a' b' initial' w' m') :
    a = a' ∧ b = b' := by
  constructor
  · apply eq_of_padded_row (fits leftFits) (fits rightFits)
    intro i
    have observed := cell_eq equal (2 * (i : Int)) (-4)
    rw [multiplication_bottom, multiplication_bottom] at observed
    have leftPositive := width_pos a
    have rightPositive := width_pos a'
    by_cases zero : i = 0
    · subst i
      simpa [show 0 < w by omega, show 0 < w' by omega] using observed
    · simpa [zero] using observed
  · apply eq_of_padded_row (fits leftHeader) (fits rightHeader)
    intro i
    simpa only [multiplication_margin] using cell_eq equal 0 (height i)

theorem multiply : Function.Injective InkMultiply.display := by
  intro a b equal
  have operands := sameMultiplication (Nat.le_add_right ..) (Nat.le_add_right ..)
    (Nat.le_refl _) (Nat.le_refl _) equal
  exact Prod.ext operands.1 operands.2

theorem mixed : Function.Injective InkMixed.display := by
  intro a b equal
  have leftWidth : width a.whole ≤ (width a.whole + width a.den) := by
    omega
  have rightWidth : width b.whole ≤ (width b.whole + width b.den) := by
    omega
  have operands := sameMultiplication leftWidth rightWidth (Nat.le_refl _) (Nat.le_refl _) equal
  have remainder : a.rem = b.rem := by
    apply eq_of_padded_row
    · exact Nat.lt_trans a.rem_lt (fits (Nat.le_add_left (width a.den) (width a.whole)))
    · exact Nat.lt_trans b.rem_lt (fits (Nat.le_add_left (width b.den) (width b.whole)))
    · intro i
      have observed := cell_eq equal (2 * (i : Int)) (-3)
      change (displayOperands a.whole a.den a.rem (width a.whole + width a.den) (width a.den)).ink (2 * (i : Int), -3) =
        (displayOperands b.whole b.den b.rem (width b.whole + width b.den) (width b.den)).ink (2 * (i : Int), -3) at observed
      simpa only [multiplication_initial] using observed
  rcases a with ⟨_, _, _, _, _, _⟩
  rcases b with ⟨_, _, _, _, _, _⟩
  obtain ⟨whole, den⟩ := operands
  cases whole; cases den; cases remainder; rfl

private theorem lcmCell (a b : PositiveNat) (i offset : Nat) (lane : offset = 0 ∨ offset = 2) :
    (InkLcm.display (a,b)).ink (4 * (i : Int) + offset, -4) =
      if i < InkLcm.worksheetWidth a.val b.val
      then some (digitGlyph (digitAt (if offset = 0 then a.val else b.val) i)) else none := by
  rcases lane with rfl | rfl <;>
    simp (disch := omega) [InkLcm.display,
      show (0 : Int) ≤ 4 * i by omega,
      show (0 : Int) ≤ 4 * i + 2 by omega,
      show ((4 * (i : Int) + 2) / 4).toNat = i by omega,
      show 4 * (i : Int) + 2 < 4 * (InkLcm.worksheetWidth a.val b.val : Int) ↔
        i < InkLcm.worksheetWidth a.val b.val by omega]

theorem lcm : Function.Injective InkLcm.display := by
  intro a b equal
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  apply Prod.ext <;> apply Subtype.ext
  · apply eq_of_padded_row (fits (Nat.le_add_right (width a₁.val) (width a₂.val)))
      (fits (Nat.le_add_right (width b₁.val) (width b₂.val)))
    intro i
    have observed := cell_eq equal (4 * (i : Int) + (0 : Nat)) (-4)
    rw [lcmCell a₁ a₂ i 0 (Or.inl rfl), lcmCell b₁ b₂ i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_padded_row (fits (Nat.le_add_left (width a₂.val) (width a₁.val)))
      (fits (Nat.le_add_left (width b₂.val) (width b₁.val)))
    intro i
    have observed := cell_eq equal (4 * (i : Int) + (2 : Nat)) (-4)
    rw [lcmCell a₁ a₂ i 2 (Or.inr rfl), lcmCell b₁ b₂ i 2 (Or.inr rfl)] at observed
    exact observed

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

private theorem eq_of_rows_through_edge {a b l r : Nat}
    (smallA : a < 10 ^ l) (smallB : b < 10 ^ r)
    (equal : ∀ i ≤ min l r,
      (if i < l then some (digitGlyph (digitAt a i)) else none) =
      (if i < r then some (digitGlyph (digitAt b i)) else none)) :
    a = b := by
  have widths : l = r := by
    rcases Nat.lt_trichotomy l r with less | same | greater
    · have seen := equal l (by omega)
      simp [less] at seen
    · exact same
    · have seen := equal r (by omega)
      simp [greater] at seen
  subst r
  apply eq_of_digits smallA smallB
  intro i hi
  simpa [hi] using equal i (by omega)

private theorem numeratorCell (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    displayCell input (4 * (i : Int) + lane) (-4) =
      if i < columns input then
        some (digitGlyph (digitAt (if lane = 0 then input.1.num else input.2.num) i))
      else none := by
  have positive : 0 < columns input := by
    have low := width_pos input.1.num
    unfold columns; omega
  have top : (0 : Int) ≤ 7 * (bands input : Int) := by omega
  have noMark : (-4 : Int) ≠ 7 * (bands input : Int) - 2 := by omega
  rcases side with rfl | rfl <;>
    simp [displayCell, top, noMark,
      show (4 * (i : Int) = 0 ↔ i = 0) by omega,
      show 4 * (i : Int) ≠ 2 by omega,
      show 4 * (i : Int) + 2 ≠ 0 by omega,
      show (4 * (i : Int) + 2 = 2 ↔ i = 0) by omega,
      show (0 : Int) ≤ 4 * i by omega, show (0 : Int) ≤ 4 * i + 2 by omega,
      show ((4 * (i : Int) + 2) / 4).toNat = i by omega,
      show 4 * (i : Int) + 2 < 4 * (columns input : Int) ↔ i < columns input by omega] <;>
    (by_cases zero : i = 0 <;> simp [zero, positive])

private theorem denominatorCell (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    displayCell input lane (height i) =
      if i < bands input then
        some (digitGlyph (digitAt (if lane = 0 then input.1.den else input.2.den) i))
      else none := by
  rcases side with rfl | rfl <;>
    simp [displayCell, height,
      show 7 * (i : Int) ≠ -4 by omega, show 7 * (i : Int) ≠ -3 by omega,
      show (0 : Int) ≤ 7 * i by omega,
      show 7 * (i : Int) ≠ 7 * (bands input : Int) - 2 by omega]

private theorem pairedOperands
    {left right : FractionForm × FractionForm}
    (numerators : ∀ i ≤ min (columns left) (columns right), ∀ lane : Nat, lane = 0 ∨ lane = 2 →
        displayCell left (4 * (i : Int) + lane) (-4) =
        displayCell right (4 * (i : Int) + lane) (-4))
    (denominators : ∀ i ≤ min (bands left) (bands right), ∀ lane : Nat, lane = 0 ∨ lane = 2 →
        displayCell left lane (height i) = displayCell right lane (height i)) :
    left = right := by
  have numLeft (input : FractionForm × FractionForm) : width input.1.num ≤ columns input := by
    unfold columns; omega
  have numRight (input : FractionForm × FractionForm) : width input.2.num ≤ columns input := by
    unfold columns; omega
  apply Prod.ext <;> apply fraction_eq
  · apply eq_of_rows_through_edge (fits (numLeft left)) (fits (numLeft right))
    intro i hi
    have observed := numerators i hi 0 (Or.inl rfl)
    rw [numeratorCell left i 0 (Or.inl rfl), numeratorCell right i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (Nat.le_max_left (width left.1.den) (width left.2.den)))
      (fits (Nat.le_max_left (width right.1.den) (width right.2.den)))
    intro i hi
    have observed := denominators i hi 0 (Or.inl rfl)
    rw [denominatorCell left i 0 (Or.inl rfl), denominatorCell right i 0 (Or.inl rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (numRight left)) (fits (numRight right))
    intro i hi
    have observed := numerators i hi 2 (Or.inr rfl)
    rw [numeratorCell left i 2 (Or.inr rfl), numeratorCell right i 2 (Or.inr rfl)] at observed
    exact observed
  · apply eq_of_rows_through_edge (fits (Nat.le_max_right (width left.1.den) (width left.2.den)))
      (fits (Nat.le_max_right (width right.1.den) (width right.2.den)))
    intro i hi
    have observed := denominators i hi 2 (Or.inr rfl)
    rw [denominatorCell left i 2 (Or.inr rfl), denominatorCell right i 2 (Or.inr rfl)] at observed
    exact observed

theorem compareFraction : Function.Injective InkFractionCompare.display := by
  intro left right equal
  exact pairedOperands (fun i _ lane _ => cell_eq equal (4 * (i : Int) + lane) (-4))
    (fun i _ lane _ => cell_eq equal lane (height i))

private theorem routingNumerator (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) (within : i ≤ columns input) :
    (InkFractionArithmetic.display input).ink (4 * (i : Int) + lane, origin - 4) =
      displayCell input (4 * (i : Int) + lane) (-4) := by
  have enough : columns input + 1 ≤ panelWidth input := Nat.le_max_left ..
  have laneSmall : lane ≤ 2 := by rcases side with rfl | rfl <;> omega
  have before : 4 * (i : Int) + lane < panelX input := by unfold panelX; omega
  have high : 0 ≤ height (bands input) := by simp [height]; omega
  simp [InkFractionArithmetic.display, ge_iff_le, Int.not_le.mpr before, InkTranslate.translate,
    InkFractionCompare.display, worksheetRails, origin,
    show 4 * (i : Int) + lane ≠ -10 by omega,
    show (26 : Int) ≠ 30 + height (bands input) + 4 by omega]

private theorem routingDenominator (input : FractionForm × FractionForm) (i lane : Nat)
    (side : lane = 0 ∨ lane = 2) :
    (InkFractionArithmetic.display input).ink (lane, origin + height i) =
      displayCell input lane (height i) := by
  have enough : columns input + 1 ≤ panelWidth input := Nat.le_max_left ..
  have laneSmall : lane ≤ 2 := by rcases side with rfl | rfl <;> omega
  have before : (lane : Int) < panelX input := by unfold panelX; omega
  have rail : (lane : Int) ≠ panelX input - 3 := by unfold panelX; omega
  simp [InkFractionArithmetic.display, ge_iff_le, Int.not_le.mpr before, InkTranslate.translate,
    InkFractionCompare.display, worksheetRails, origin, height, rail,
    show (lane : Int) ≠ -10 by omega, show (30 : Int) + 7 * i ≠ 20 by omega,
    show (30 : Int) + 7 * i ≠ 30 + 7 * (bands input : Int) + 4 by omega,
    show (30 : Int) + 7 * i - 30 = 7 * i by omega]

theorem fractionArithmetic : Function.Injective InkFractionArithmetic.display := by
  intro left right equal
  apply pairedOperands
  · intro i within lane side
    have observed := cell_eq equal (4 * (i : Int) + lane) (origin - 4)
    rwa [routingNumerator left i lane side (by omega),
      routingNumerator right i lane side (by omega)] at observed
  · intro i _ lane side
    have observed := cell_eq equal lane (origin + height i)
    rwa [routingDenominator left i lane side, routingDenominator right i lane side] at observed

private abbrev wholeWidth (input : FractionForm × Nat) :=
  width input.1.num + width input.2 + width input.1.den

private theorem wholeNumerator (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (2 * (i : Int), origin - 4) =
      if i < wholeWidth input then some (digitGlyph (digitAt input.1.num i)) else none := by
  have high : 0 ≤ height (width input.2) := by simp [height]; omega
  have wide : 0 < wholeWidth input := by unfold wholeWidth; have h := width_pos input.2; omega
  simp only [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, Int.sub_zero]
  have y : origin - 4 - origin = -4 := by omega
  have noDen : ¬ (origin - 4 = origin + height (width input.2) + 3) := by omega
  rw [ite_eq_right (fun condition => noDen condition.1), y, multiplication_bottom]
  have noRail : worksheetRails (origin + height (width input.2)) 0
      (2 * (i : Int)) (origin - 4) = none := by
    simp [worksheetRails, origin, show 2 * (i : Int) ≠ -10 by omega,
      show 2 * (i : Int) ≠ -3 by omega, show (26 : Int) ≠ 30 + height (width input.2) + 4 by omega]
  rw [noRail, Option.or_none]
  by_cases zero : i = 0 <;> simp [zero, wide]

private theorem wholeMultiplier (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (0, origin + height i) =
      if i < width input.2 then some (digitGlyph (digitAt input.2 i)) else none := by
  simp only [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, Int.sub_zero]
  have y : origin + height i - origin = height i := by omega
  have noDen : ¬ (origin + height i = origin + height (width input.2) + 3) := by
    simp [height]; omega
  rw [ite_eq_right (fun condition => noDen condition.1), y, multiplication_margin]
  have noRail : worksheetRails (origin + height (width input.2)) 0 0 (origin + height i) = none := by
    simp [worksheetRails, origin, height, show (30 : Int) + 7 * i ≠ 20 by omega,
      show (30 : Int) + 7 * i ≠ 30 + 7 * (width input.2 : Int) + 4 by omega]
  rw [noRail, Option.or_none]

private theorem wholeDenominator (input : FractionForm × Nat) (i : Nat) :
    (InkFractionArithmetic.wholeDisplay input).ink (4 * (i : Int), origin + height (width input.2) + 3) =
      if i < wholeWidth input then some (digitGlyph (digitAt input.1.den i)) else none := by
  have high : 0 ≤ height (width input.2) := by simp [height]; omega
  simp [InkFractionArithmetic.wholeDisplay, InkTranslate.translate, displayOperands, wholeWidth,
    worksheetRails, origin, show (0 : Int) ≤ 4 * i by omega,
    show 4 * (i : Int) ≠ -10 by omega, show 4 * (i : Int) ≠ -3 by omega,
    show (30 : Int) + height (width input.2) + 3 ≠ 20 by omega,
    show (30 : Int) + height (width input.2) + 3 ≠ 30 + height (width input.2) + 4 by omega,
    show ¬ (30 ≤ (30 : Int) + height (width input.2) + 3 ∧
      (30 : Int) + height (width input.2) + 3 ≤ 30 + height (width input.2)) by omega,
    show (30 : Int) + height (width input.2) + 3 - 30 = height (width input.2) + 3 by omega,
    show height (width input.2) + 3 ≠ -4 by omega,
    show height (width input.2) + 3 ≠ -3 by omega,
    show ¬ (height (width input.2) + 3 + 4 ≤ height (width input.2)) by omega,
    show ¬ (height (width input.2) + 3 + 2 < height (width input.2)) by omega,
    show ¬ (height (width input.2) + 3 < height (width input.2)) by omega]
  norm_cast

theorem wholeFraction : Function.Injective InkFractionArithmetic.wholeDisplay := by
  intro a b equal
  have multiplier : a.2 = b.2 := by
    apply eq_of_padded_row (width_bound a.2) (width_bound b.2)
    intro i
    simpa only [wholeMultiplier] using cell_eq equal 0 (origin + height i)
  have num (input : FractionForm × Nat) : width input.1.num ≤ wholeWidth input := by unfold wholeWidth; omega
  have den (input : FractionForm × Nat) : width input.1.den ≤ wholeWidth input := by unfold wholeWidth; omega
  refine Prod.ext (fraction_eq ?_ ?_) multiplier
  · apply eq_of_padded_row (fits (num a)) (fits (num b))
    intro i
    simpa only [wholeNumerator] using cell_eq equal (2 * (i : Int)) (origin - 4)
  · apply eq_of_padded_row (fits (den a)) (fits (den b))
    intro i
    have observed := cell_eq equal (4 * (i : Int)) (origin + height (width a.2) + 3)
    rw [wholeDenominator a i, show origin + height (width a.2) + 3 =
      origin + height (width b.2) + 3 by rw [multiplier], wholeDenominator b i] at observed
    exact observed

end Grade4.InkSuiteDisplay

namespace Grade4.Joint

open Ink

abbrev limits := InkDecimal.limits

abbrev Tag := Suite.Tag
abbrev Input := Suite.Input

def display : (tag : Tag) → Input tag → Board limits
  | .add => InkDecimal.display
  | .subtract => InkSubtract.display
  | .compare => InkCompare.display
  | .placeValue => InkPlaces.displayPlace
  | .fractionToDecimal => InkPlaces.displayFraction
  | .multiply => InkMultiply.display
  | .mixedToImproper => InkMixed.display
  | .roundToPlace => InkRound.displayRound
  | .compareDecimal => InkCompareDecimal.display
  | .divmod => InkDivide.display
  | .improperToMixed => InkDivide.displayImproper
  | .gcd => InkGcd.display
  | .compareFraction => InkFractionCompare.display
  | .factors => InkFactors.displayFactors
  | .isPrime => InkFactors.displayPrime
  | .lcm => InkLcm.display
  | .evalExpr => InkExpr.display
  | .reduceFraction => InkReduction.fractionDisplay
  | .decimalToFraction => InkReduction.decimalDisplay
  | .addFraction => InkFractionArithmetic.display
  | .subtractFraction => InkFractionArithmetic.subtractDisplay
  | .multiplyFractionWhole => InkFractionArithmetic.wholeDisplay

theorem display_injective (tag : Tag) : Function.Injective (display tag) := by
  cases tag with
  | add => exact fun _ _ equal => InkDecimal.display_injective equal
  | subtract => exact InkSuiteDisplay.subtraction
  | multiply => exact InkSuiteDisplay.multiply
  | divmod => exact InkSuiteDisplay.division
  | compare => exact InkSuiteDisplay.subtractionOperands
  | roundToPlace => exact InkSuiteDisplay.rounding
  | evalExpr => exact InkExpr.display_injective
  | isPrime => exact fun _ _ equal => Subtype.ext (congrArg Prod.fst (InkSuiteDisplay.gcdOperands equal))
  | gcd => exact InkSuiteDisplay.gcd
  | lcm => exact InkSuiteDisplay.lcm
  | reduceFraction => exact InkSuiteDisplay.reduction
  | compareFraction => exact InkSuiteDisplay.compareFraction
  | addFraction => exact InkSuiteDisplay.fractionArithmetic
  | subtractFraction => exact fun _ _ equal => Subtype.ext (InkSuiteDisplay.fractionArithmetic equal)
  | multiplyFractionWhole => exact InkSuiteDisplay.wholeFraction
  | improperToMixed => exact InkSuiteDisplay.improper
  | mixedToImproper => exact InkSuiteDisplay.mixed
  | fractionToDecimal => exact InkSuiteDisplay.fractionToDecimal
  | decimalToFraction => exact InkSuiteDisplay.decimalToFraction
  | compareDecimal => exact InkCompareDecimal.display_injective
  | factors => exact fun _ _ equal => Subtype.ext (congrArg Prod.fst (InkSuiteDisplay.gcdOperands equal))
  | placeValue => exact InkSuiteDisplay.placeValue

end Grade4.Joint
