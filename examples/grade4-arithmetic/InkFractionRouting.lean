import InkFractionNumerator
import InkReductionFerry
import InkTranslate

/-! Charged routing from fraction arithmetic to a reduction worksheet. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Grade4.InkFractionArithmetic
open Ink Ink.Preparation InkDecimal InkBand
open InkDivide (walkBy south)
open InkGcd (seq scan)
open InkReduction (stampAt forDigits)

abbrev origin : Int := 30
private abbrev railMark : Glyph limits := 19
private abbrev upperRailMark : Glyph limits := 18
private abbrev walk := @walkBy

def guided (port : Offset limits) (mark : Glyph limits) (d : UnitStep) : Code limits :=
  .sweep (.isGlyph port mark) (.move d .stop) .stop

def reachPanel : Code limits := scan (offset 1 0) east
def leavePanel : Code limits := scan (offset (-1) 0) west
def descendToFloor : Code limits := guided (offset 0 (-1)) upperRailMark south

def rawDenominator (right : Bool) (d : Digit) : Code limits :=
  let consumed := if right then offset (-4) 0 else offset (-1) 0
  let rawX := if right then 2 else 0
  let destination := if right then
    seq [walk north 10, .sweep (.occupied (offset 0 0)) (walk north 7) .stop,
      stampAt (offset 0 0) d, walk west 3, scan (offset 0 (-1)) south, walk south 10, walk east 3]
    else
    seq [walk north 6, .sweep (.occupied (offset 0 0)) (walk east 2) .stop,
      stampAt (offset 0 0) d, .sweep (.occupied (offset (-2) 0)) (walk west 2) .stop, walk south 6]
  seq [stampAt consumed 1, walk west (10+rawX), descendToFloor,
    reachPanel, destination, leavePanel, walk north 10, walk east (10+rawX),
    .sweep (.occupied consumed) (walk north 7) .stop]

def enterDenominatorPanel : Code limits :=
  seq [forDigits (offset 0 0) (rawDenominator false),
    walk west 10, descendToFloor, walk north 10, walk east 12,
    forDigits (offset 0 0) (rawDenominator true),
    walk west 12, descendToFloor, reachPanel, walk north 10]

def previousProduct (numerator : Bool) : Offset limits :=
  if numerator then offset (-4) 3 else offset (-2) (-3)

def rewindProduct (numerator : Bool) : Code limits :=
  .sweep (.occupied (previousProduct numerator)) (walk west (if numerator then 4 else 2)) .stop

/-- Bring a selected result digit to the next blank of a reduction operand row. -/
def ferryDigit (upper numerator : Bool) (d : Digit) : Code limits :=
  let consumed := if upper then offset 1 3 else offset 1 (-3)
  let target := if numerator then offset 0 (-2) else offset 0 0
  let previousTarget := if numerator then offset (-1) (-2) else offset (-1) 0
  let stride := if upper then 4 else 2
  let home := if upper then guided (offset 1 4) railMark east else scan (offset 1 4) east
  seq [
    stampAt consumed 1, rewindProduct upper,
    scan (offset (-1) 4) west,
    scan (offset 0 (-1)) south, walk south 5, walk east 10,
    scan target east, stampAt target d, scan previousTarget west,
    walk west 10, walk north 5, scan (offset 0 1) north,
    home, .sweep (.occupied consumed) (walk east stride) .stop]

def ferry (upper numerator : Bool) : Code limits :=
  forDigits (if upper then offset 0 3 else offset 0 (-3)) (ferryDigit upper numerator)

def finishOperands : Code limits :=
  seq [rewindProduct true, walk west 10, scan (offset 0 (-1)) south, walk south 5, walk east 10,
    scan (offset 0 (-2)) east,
    .sweep (.occupied (offset 0 0))
      (append (stampAt (offset 0 (-2)) 0) (.move east .stop)) .stop,
    stampAt (offset 0 0) 0, stampAt (offset 0 (-2)) 0,
    scan (offset (-1) 0) west]

def reachRawHeaders : Code limits :=
  seq [rewindProduct true, walk west 10, descendToFloor, walk north 10, walk east 10]

def shipProducts : Code limits :=
  seq [rewindProduct false, ferry false false, rewindProduct false,
    scan (offset (-1) 4) west, walk east 10, ferry true true, finishOperands]

/-- Add and subtract use this identical denominator and transfer suffix. -/
def denominatorAndHandoff : Code limits :=
  seq [reachRawHeaders, enterDenominatorPanel, InkMultiply.program, shipProducts]

/-- The work above the reduction strip consists of both cross-products, their
sum or difference, a separate denominator multiplication, and the transfers. -/
def operandsProgram (operation : InkFractionNumerator.Operation) : Code limits :=
  append (InkFractionNumerator.numeratorProgram operation) denominatorAndHandoff

/-- The working columns, the side guide, and the rows used by the ferry. -/
def routingCells (x y : Int) : Prop :=
  -4 ≤ x ∨ x = -10 ∨ y ≤ origin ∨ y % 7 ≠ 0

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

/-- The source-digit routing obligation for the denominator panel. It specifies
only the two original denominators and the neutral accumulator. -/
def DenominatorPanel (input : FractionForm × FractionForm) (board : Board limits) : Prop :=
  board.pos = (panelX input,origin) ∧
    InkMultiply.OnWorksheet (InkTranslate.translate (-panelX input) (-origin) board)
      (InkMultiply.displayOperands input.1.den input.2.den 0 (panelWidth input) (InkFractionCompare.bands input))
      (InkFractionCompare.bands input)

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

/-- Multiply the displayed numerator by the whole number, ferry the unchanged
denominator, and reduce the resulting pair. -/
def wholeOperandsProgram : Code limits :=
  seq [InkMultiply.program, rewindProduct false, ferry false true, rewindProduct false,
    ferry true false, finishOperands]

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

/-- Once the two original denominators have arrived at the panel, the original
multiplication program writes their exact product at the physical panel location. -/
theorem denominatorPanel_runs (input : FractionForm × FractionForm) (board : Board limits)
    (ready : DenominatorPanel input board) :
    ∃ out actions, Ink.Procedure.Runs InkMultiply.program board (out,true) actions ∧
      out.pos = (panelX input+2*(panelWidth input : Int),origin+InkMultiply.height (InkFractionCompare.bands input)) ∧
      InkMultiply.Accumulator (InkTranslate.translate (-panelX input) (-origin) out)
        (InkMultiply.height (InkFractionCompare.bands input)) (panelWidth input)
        (input.1.den*input.2.den) ∧
      (∀ u v : Int, u < panelX input → read out u v = read board u v) ∧
      (∀ u v : Int, (∀ j < InkFractionCompare.bands input,
        ¬ InkMultiply.Writes 0 (InkMultiply.height j) (panelWidth input) (u-panelX input) (v-origin)) →
        read out u v = read board u v) := by
  let x := panelX input
  let m := InkFractionCompare.bands input
  let w := panelWidth input
  let localBoard := InkTranslate.translate (-x) (-origin) board
  have start : localBoard.pos = (0,0) := by
    simp [localBoard, InkTranslate.translate, ready.1, x, origin] <;> omega
  have mPositive : 0 < m :=
    Nat.lt_of_lt_of_le (InkMultiply.width_pos input.1.den) (Nat.le_max_left _ _)
  have rightFits : input.2.den < 10^m :=
    Nat.lt_of_lt_of_le (InkMultiply.width_bound input.2.den)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have leftFits : input.1.den < 10^m :=
    Nat.lt_of_lt_of_le (InkMultiply.width_bound input.1.den)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have capacity : 2*m ≤ w := Nat.le_max_right _ _
  have widthPositive : 0 < w := Nat.lt_of_lt_of_le (by omega : 0 < InkFractionCompare.columns input+1)
    (Nat.le_max_left _ _)
  have productFits : input.1.den*input.2.den+0 < 10^w := by
    rw [Nat.add_zero]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt leftFits rightFits)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨localOut, acts, ran, _, pos, row, _, frame, exactFrame⟩ :=
    InkMultiply.solves_on_worksheet input.1.den input.2.den 0 w m localBoard start ready.2
      mPositive rightFits widthPositive productFits
  let out := InkTranslate.translate x origin localOut
  obtain ⟨actions, executed⟩ := InkTranslate.translate_runs x origin ran
  have enter : InkTranslate.translate x origin localBoard = board :=
    InkTranslate.translate_inverse x origin board
  have exit : InkTranslate.translate (-x) (-origin) out = localOut := by
    simpa [out] using InkTranslate.translate_inverse (-x) (-origin) localOut
  refine ⟨out,actions,enter ▸ executed,?_,?_,?_,?_⟩
  · simp [out, InkTranslate.translate, pos, InkMultiply.columnX, x, w, m, Int.add_comm]
  · rw [show -panelX input = -x from rfl, exit]
    simpa [m,w] using row
  · intro u v westOfPanel
    have same := frame (u-x) (v-origin) (.inl (by dsimp [x]; omega))
    simpa [out,localBoard,InkTranslate.translate,InkDecimal.read] using same
  · intro u v safe
    simpa [out,localBoard,InkTranslate.translate,InkDecimal.read] using exactFrame (u-x) (v-origin) safe

/-- Contract at the reduction boundary. The input rows have the unreduced values
and include a spare high zero. The downstream algorithm is independent. -/
structure UnreducedHandoff (board : Board limits) (numerator denominator : Nat) : Prop where
  rows : ∃ columns : Columns,
    InkReduction.Operands board 0 (columns ++ [(0,0)]) ∧
      inputValue Prod.fst columns = numerator ∧ inputValue Prod.snd columns = denominator
  denominatorPositive : 0 < denominator

end Grade4.InkFractionArithmetic
