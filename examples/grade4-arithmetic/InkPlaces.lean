import InkBand

/-! Local decimal place selection using the two printed operand rows. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Grade4.InkPlaces
open Ink Ink.Procedure Grade4.InkDecimal Grade4.InkBand

abbrev placePort := offset 0 (-3)

def selectDigit (digit place : Digit) : Digit := if place = 1 then digit else 0

private def selectBit (digit : Digit) (place : Fin 2) : Digit := if place = 1 then digit else 0

def selectTable : Table limits :=
  ⟨outputPort, [sourcePort, placePort], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) selectBit, by decide, by decide +kernel⟩

def selectStep : Code limits := .inferAt selectTable (.move east .stop)

def placeProgram : Code limits := .sweep hasDigit selectStep .stop

def displayColumns (columns : Columns) : Board limits :=
  { (displayRows columns) with pos := (0,4) }

def displayPlace (input : PlaceValueInput) : Board limits :=
  displayColumns (decimalColumns input.1 input.2.value)

/-- Read a fixed-width span of visible decimal digits. -/
def readSpan (board : Board limits) (y : Int) : Int → Nat → Option Nat
  | _, 0 => some 0
  | x, width+1 => do
      let glyph ← read board x y
      guard (glyph.val < 10)
      let rest ← readSpan board y (x+1) width
      pure (glyph.val + 10 * rest)

/-- Read the positional value of a row and check its right endpoint. -/
def readDigits (board : Board limits) (y x : Int) (width : Nat) : Option Nat :=
  if read board (x + (width : Int)) y = none then readSpan board y x width else none

def readPlace (board : Board limits) : Option Nat :=
  if board.pos.2 = 4 ∧ 0 < board.pos.1 ∧ read board (-1) 8 = none then
    readDigits board 8 0 board.pos.1.toNat
  else none

private theorem readSpan_eq (board : Board limits) (x y : Int) (digits : List Digit)
    (cells : ∀ i : Nat, i < digits.length → read board (x + i) y = digits[i]?.map digitGlyph) :
    readSpan board y x digits.length = some (digitValue digits) := by
  induction digits generalizing x with
  | nil => rfl
  | cons digit rest ih =>
    have head : read board x y = some (digitGlyph digit) := by simpa using cells 0 (by simp)
    have shifted (i : Nat) (inside : i < rest.length) :
        read board (x + 1 + i) y = rest[i]?.map digitGlyph := by
      have same : x + 1 + (i : Int) = x + ((i+1 : Nat) : Int) := by omega
      simpa [same] using cells (i+1) (by simp; omega)
    simp [readSpan, head, digitGlyph, glyph, digit.isLt, ih _ shifted, digitValue,
      bind, Option.bind, guard, pure]

private theorem readDigits_eq (board : Board limits) (x y : Int) (digits : List Digit)
    (right : read board (x + (digits.length : Int)) y = none)
    (cells : ∀ i : Nat, i < digits.length → read board (x + i) y = digits[i]?.map digitGlyph) :
    readDigits board y x digits.length = some (digitValue digits) := by
  simp [readDigits, right, readSpan_eq _ _ _ _ cells]

private theorem select_runs (board : Board limits) (x : Int) (a : Digit) (b : Fin 2)
    (cursor : board.pos = (x,4))
    (source : read board x 0 = some (digitGlyph a))
    (place : read board x 1 = some (carryGlyph b)) (fresh : read board x 8 = none) :
    ∃ next actions, Runs selectStep board (next, true) actions ∧
      next.pos = (x+1,4) ∧ ∀ u v, read next u v =
        if (u,v) = (x,8) then some (digitGlyph (selectBit a b)) else read board u v := by
  let written := write board outputPort (digitGlyph (selectBit a b))
  have filled : fill selectTable board = some written := by
    apply binary_fill (apply := selectBit) rfl
    · simpa [selectTable, sample, shift, cursor, InkDecimal.read] using fresh
    · have first : sample board sourcePort = some (digitGlyph a) := by
        simpa [sample, shift, cursor, InkDecimal.read] using source
      have second : sample board placePort = some (carryGlyph b) := by
        simpa [sample, shift, cursor, InkDecimal.read] using place
      change (do let a ← sample board sourcePort; let b ← sample board placePort; some [a,b]) = _
      rw [first,second]
      rfl
  refine ⟨moveBy east written, [.lookup outputPort [sourcePort,placePort] (sample written outputPort),
    .move east], ⟨3, [lookup selectTable, walk], ?_⟩, ?_, ?_⟩
  · simp only [selectStep, evaluate, filled, bind, Option.bind, pure]
    rfl
  · simp [moveBy, written, write, shift, cursor]
  · simp [moveBy, written, write, InkDecimal.read, shift, cursor]

theorem placeProgram_runs (columns : Columns) (nonempty : 0 < columns.length)
    (binary : ∀ i : Nat, (inside : i < columns.length) → columns[i].2.val < 2) :
    ∃ output actions, Runs placeProgram (displayColumns columns) (output, true) actions ∧
      readPlace output = some (digitValue (columns.map fun p => selectDigit p.1 p.2)) := by
  let input := displayColumns columns
  let result (p : Digit × Digit) := selectDigit p.1 p.2
  have row : DigitRow input 0 0 (columns.map Prod.fst) := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [input, displayColumns, displayRows, InkDecimal.read]
    · intro i _
      simp [input, displayColumns, displayRows, InkDecimal.read, List.getElem?_map, Option.map_map, Function.comp_def, show ¬(i : Int) < 0 by omega]
  obtain ⟨out, acts, ran, position, written, _⟩ := rowPass_runs Prod.fst result selectStep
    input 0 0 columns rfl row (fun _ _ => by simp [input, displayColumns, displayRows, InkDecimal.read])
    rfl (by simp [input, displayColumns, displayRows, InkDecimal.read]) (by
      intro i inside board cursor frame source fresh
      let bit : Fin 2 := ⟨columns[i].2.val, binary i inside⟩
      have place : read board (0+i) 1 = some (carryGlyph bit) := by
        rw [frame _ _ (.inl (by decide))]
        simp [input, displayColumns, displayRows, InkDecimal.read, List.getElem?_eq_getElem inside]
        rfl
      have selected : selectBit columns[i].1 bit = result columns[i] := by
        have same : bit = 1 ↔ columns[i].2 = 1 := by
          change _ ↔ _
          simp only [Fin.ext_iff]
          rfl
        simp [selectBit, result, selectDigit, same]
      simpa [selected] using select_runs board i columns[i].1 bit (by simpa using cursor)
        (by simpa using source) (by simpa using place) (by simpa using fresh))
  refine ⟨out, acts, ran, ?_⟩
  have resultRead := readDigits_eq out 0 8 (columns.map result) written.2.1 written.2.2
  have left : read out (-1) 8 = none := by simpa using written.1
  simpa [readPlace, position, left, result, nonempty] using resultRead

private theorem selected_zero (n : Nat) :
    digitValue ((decimalColumns n 0).map fun p => selectDigit p.1 p.2) = 0 := by
  rw [decimalColumns]
  split
  · simp [digitValue, selectDigit, show units 0 ≠ 1 by decide]
  · change (selectDigit (units n) (units 0)).val + 10 *
      digitValue ((decimalColumns (n/10) 0).map fun p => selectDigit p.1 p.2) = _
    rw [selected_zero]
    simp [selectDigit, show units 0 ≠ 1 by decide]
termination_by n
decreasing_by omega

private theorem selected_power (n exponent : Nat) :
    digitValue ((decimalColumns n (10^exponent)).map fun p => selectDigit p.1 p.2) =
      (n / 10^exponent % 10) * 10^exponent := by
  induction exponent generalizing n with
  | zero =>
    rw [Nat.pow_zero, decimalColumns]
    split
    · simp [digitValue, selectDigit, units]
    · change (selectDigit (units n) (units 1)).val + 10 *
        digitValue ((decimalColumns (n/10) 0).map fun p => selectDigit p.1 p.2) = _
      rw [selected_zero]
      simp [selectDigit, units]
  | succ exponent ih =>
    have positive : 0 < 10^exponent := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, decimalColumns]
    rw [ite_eq_right (show ¬ (n < 10 ∧ 10^exponent * 10 < 10) by omega)]
    have last : units (10^exponent * 10) = 0 := by
      apply Fin.ext
      simp [units]
    simp only [List.map_cons, digitValue, last]
    rw [show selectDigit (units n) 0 = 0 by simp [selectDigit],
      show 10^exponent * 10 / 10 = 10^exponent by omega, ih]
    simp [Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.mul_assoc]

private theorem right_binary (n b : Nat)
    (digits : ∀ j : Nat, (b / 10^j) % 10 < 2) :
    ∀ i : Nat, (inside : i < (decimalColumns n b).length) →
      (decimalColumns n b)[i].2.val < 2 := by
  rw [decimalColumns]
  split
  · intro i inside
    have : i = 0 := by simp at inside; omega
    subst i
    simpa [units] using digits 0
  · intro i inside
    cases i with
    | zero => simpa [units] using digits 0
    | succ i =>
      exact right_binary (n / 10) (b / 10) (fun j => by
        simpa [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using digits (j+1)) i
        (by simpa using inside)
termination_by n + b
decreasing_by omega

private theorem power_digit_binary (e j : Nat) : (10^e / 10^j) % 10 < 2 := by
  by_cases before : j ≤ e
  · have factor : 10^e = 10^(e-j) * 10^j := by rw [← Nat.pow_add, show e-j+j = e by omega]
    rw [factor, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    cases gap : e-j with
    | zero => decide
    | succ gap => simp [Nat.pow_succ]
  · have lower : 10^e < 10^j := Nat.pow_lt_pow_right (by decide) (by omega)
    simp [Nat.div_eq_of_lt lower]

theorem solves_placeValue (input : PlaceValueInput) :
    ∃ output actions answer, Runs placeProgram (displayPlace input) (output, true) actions ∧
      readPlace output = some answer ∧ placeValueCorrect input answer := by
  rcases input with ⟨n, place⟩
  have value : ∃ exponent : Nat, place.value = 10^exponent := by
    cases place
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
  obtain ⟨exponent, value⟩ := value
  have nonempty : 0 < (decimalColumns n place.value).length := by
    rw [decimalColumns]
    split <;> simp
  obtain ⟨out, acts, ran, result⟩ := placeProgram_runs (decimalColumns n place.value) nonempty
    (right_binary _ _ (by rw [value]; exact power_digit_binary exponent))
  refine ⟨out, acts, _, ran, result, ?_⟩
  change _ = (n / place.value % 10) * place.value
  rw [value]
  exact selected_power n exponent


open Ink.Preparation

private abbrev zeroPlace : Sensor limits := .isGlyph placePort (digitGlyph 0)
private def eastStep : Code limits := .move east .stop
private def seekPoint : Code limits := .sweep zeroPlace eastStep .stop
private def scanEnd : Code limits := .sweep hasDigit eastStep .stop

private def pointTable : Table limits :=
  ⟨outputPort, [placePort], by decide, by decide, by decide,
    [(19, [digitGlyph 1])], by decide, by decide⟩

/-- Skip denominator zeros, mark the decimal point, and walk to the end of the numerator. -/
def fractionProgram : Code limits :=
  append seekPoint (append (.inferAt pointTable .stop) scanEnd)

def displayFraction (input : DecimalFractionInput) : Board limits :=
  displayColumns (decimalColumns input.1 input.2.value)

/-- The end cursor bounds the output and the written point determines the decimal scale. -/
def readFraction (board : Board limits) : Option DecimalForm := do
  guard (board.pos.2 = 4)
  let (scale, width) ←
    if read board 1 8 = some 19 ∧ read board 2 8 = none then
      some (DecimalScale.tenths, (1 : Nat))
    else if read board 2 8 = some 19 ∧ read board 1 8 = none then
      some (DecimalScale.hundredths, (2 : Nat))
    else none
  guard (Int.ofNat width < board.pos.1)
  let whole ← readDigits board 0 width (board.pos.1.toNat - width)
  let fractional ← readSpan board 0 0 width
  if bound : fractional < scale.value then
    some ⟨whole, scale, ⟨fractional, bound⟩⟩
  else none

private theorem east_sweep (sensor : Sensor limits) (board : Board limits) (x : Int) (width : Nat)
    (cursor : board.pos = (x,4))
    (seen : ∀ i : Nat, i < width →
      sees { board with pos := (x+i,4) } sensor = true)
    (stop : sees { board with pos := (x+width,4) } sensor = false) :
    ∃ output actions, Runs (.sweep sensor eastStep .stop) board (output,true) actions ∧
      output.ink = board.ink ∧ output.pos = (x+width,4) := by
  let invariant (i : Nat) (current : Board limits) :=
    current.ink = board.ink ∧ current.pos = (x+i,4)
  have same (i : Nat) (current : Board limits) (valid : invariant i current) :
      current = { board with pos := (x+i,4) } := by
    cases current
    congr
    · exact valid.1
    · exact valid.2
  exact sweep_runs sensor eastStep invariant width
    (fun i hi current valid => ⟨by rw [same i current valid]; exact seen i hi,
      moveBy east current, [.move east], ⟨2, [walk], rfl⟩, valid.1, by
        simp [moveBy, shift, valid.2, Int.add_assoc]⟩)
    (fun current valid => by rw [same width current valid]; exact stop)
    board ⟨rfl, by simpa using cursor⟩

private theorem column_cell (columns : Columns) (i : Nat) :
    read (displayColumns columns) i 0 = columns[i]?.map (digitGlyph ∘ Prod.fst) ∧
    read (displayColumns columns) i 1 = columns[i]?.map (digitGlyph ∘ Prod.snd) := by
  simp [displayColumns, displayRows, InkDecimal.read, Function.comp_def, show ¬(i : Int) < 0 by omega]

private theorem denominator_columns (n e : Nat) :
    let columns := decimalColumns n (10^e)
    e < columns.length ∧
      (columns[e]?).map Prod.snd = some 1 ∧
      ∀ i : Nat, i < e → (columns[i]?).map Prod.snd = some 0 := by
  induction e generalizing n with
  | zero =>
    rw [Nat.pow_zero, decimalColumns]
    split <;> simp [units]
  | succ e ih =>
    have positive : 0 < 10^e := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, decimalColumns, ite_eq_right (show ¬ (n < 10 ∧ 10^e * 10 < 10) by omega)]
    have last : units (10^e * 10) = 0 := by
      apply Fin.ext
      simp [units]
    rw [last, show 10^e * 10 / 10 = 10^e by omega]
    obtain ⟨width, mark, lower⟩ := ih (n/10)
    refine ⟨by simp [width], by simpa using mark, ?_⟩
    intro i inside
    cases i with
    | zero => rfl
    | succ i => simpa using lower i (by omega)

private theorem stamp_point (input : Board limits) (point : Nat)
    (cursor : input.pos = ((point : Int),4))
    (unit : read input point 1 = some (digitGlyph 1))
    (fresh : read input point 8 = none) :
    let output := write input outputPort 19
    ∃ actions, Runs (.inferAt pointTable .stop) input (output,true) actions := by
  have entry : sample input placePort = some (digitGlyph 1) := by
    simpa [sample, shift, cursor, InkDecimal.read] using unit
  have blank : sample input outputPort = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using fresh
  have fillPoint : fill pointTable input = some (write input outputPort 19) := by
    change (do guard (sample input outputPort).isNone
               let value ← [placePort].mapM (sample input)
               let glyph ← unanimous ((([(19, [digitGlyph 1])] : List (Row limits)).filter
                 fun (row : Row limits) => value == row.2).map Prod.fst)
               some (write input outputPort glyph)) = _
    simp [entry, blank, List.mapM, List.mapM.loop, unanimous, guard, bind, Option.bind, pure]
  exact ⟨_, standalone_lookup_runs fillPoint⟩


private theorem fractionProgram_runs (n e : Nat) :
    let columns := decimalColumns n (10^e)
    let input := displayColumns columns
    ∃ output actions, Runs fractionProgram input (output,true) actions ∧
      output.pos = ((columns.length : Int),4) ∧
      ∀ u v, read output u v = if (u,v) = ((e : Int),8) then some 19 else read input u v := by
  let columns := decimalColumns n (10^e)
  let input := displayColumns columns
  obtain ⟨fits, one, zeroes⟩ := denominator_columns n e
  have denominator (i : Nat) : read input i 1 =
      ((columns[i]?).map Prod.snd).map digitGlyph := by
    simpa [Function.comp_def, Option.map_map] using (column_cell columns i).2
  have placeZero (i : Nat) (bound : i < e) : read input i 1 = some (digitGlyph 0) := by
    rw [denominator, zeroes i bound]
    rfl
  have placeOne : read input e 1 = some (digitGlyph 1) := by
    rw [denominator, one]
    rfl
  obtain ⟨atPoint, seekActions, sought, same, cursor⟩ := east_sweep zeroPlace input 0 e rfl
    (fun i hi => by simpa [sees, sample, shift, InkDecimal.read] using placeZero i hi)
    (by
      have seen : sample { input with pos := (0 + (e : Int),4) } placePort =
          some (digitGlyph 1) := by simpa [sample, shift, InkDecimal.read] using placeOne
      change (sample { input with pos := (0 + (e : Int),4) } placePort == some (digitGlyph 0)) = false
      rw [seen]
      decide)
  have atPointRead (u v : Int) : read atPoint u v = read input u v := by
    change atPoint.ink (u,v) = input.ink (u,v)
    rw [same]
  have markerBlank (u : Int) : read input u 8 = none := by
    simp [input, displayColumns, displayRows, InkDecimal.read]
  have position : atPoint.pos = ((e : Int),4) := by simpa using cursor
  obtain ⟨pointActions, stamped⟩ := stamp_point atPoint e position
    ((atPointRead _ _).trans placeOne) ((atPointRead _ _).trans (markerBlank _))
  let marked := write atPoint outputPort 19
  have markedRead (u v : Int) : read marked u v =
      if (u,v) = ((e : Int),8) then some 19 else read input u v := by
    simp [marked, write, InkDecimal.read, shift, position, same]
  have lastColumn : (e : Int) + ((columns.length - e : Nat) : Int) = (columns.length : Int) := by
    change e < columns.length at fits
    omega
  have occupied (i : Nat) (hi : i < columns.length - e) :
      read marked ((e : Int) + i) 0 = some (digitGlyph columns[e+i].1) := by
    have bound : e+i < columns.length := by omega
    rw [markedRead]
    simp only [Prod.mk.injEq, show (0 : Int) ≠ 8 by decide, and_false, ite_false, ← Int.natCast_add]
    change read (displayColumns columns) ((e+i : Nat) : Int) 0 = _
    rw [(column_cell columns (e+i)).1]
    simp [List.getElem?_eq_getElem bound, Function.comp_def]
  have lastBlank : read marked (columns.length : Int) 0 = none := by
    rw [markedRead]
    simp only [Prod.mk.injEq, show (0 : Int) ≠ 8 by decide, and_false, ite_false]
    change read (displayColumns columns) (columns.length : Int) 0 = _
    rw [(column_cell columns columns.length).1]
    simp
  obtain ⟨output, scanActions, scanned, ink, endCursor⟩ :=
    east_sweep hasDigit marked e (columns.length - e) position
      (fun i hi => by
        have seen : sample { marked with pos := ((e : Int)+i,4) } sourcePort =
            some (digitGlyph columns[e+i].1) := by
          simpa [sample, shift, InkDecimal.read] using occupied i hi
        simp [sees, seen])
      (by
        have blank : sample { marked with pos := ((e : Int)+(columns.length-e : Nat),4) }
            sourcePort = none := by
          simpa [sample, shift, InkDecimal.read, lastColumn] using lastBlank
        simp [sees, blank])
  obtain ⟨restActions, rest⟩ := runs_then ⟨pointActions, stamped⟩ ⟨scanActions, scanned⟩
  obtain ⟨actions, complete⟩ := runs_then ⟨seekActions, sought⟩ ⟨restActions, rest⟩
  refine ⟨output, actions, complete, by simpa [lastColumn] using endCursor, ?_⟩
  intro u v
  have unchanged : read output u v = read marked u v := by
    change output.ink (u,v) = marked.ink (u,v)
    rw [ink]
  exact unchanged.trans (markedRead u v)


private theorem value_first (columns : Columns) :
    digitValue (columns.map Prod.fst) = inputValue Prod.fst columns := by
  induction columns with
  | nil => rfl
  | cons head rest ih => simp [digitValue, inputValue, ih]

private theorem value_bound (digits : List Digit) : digitValue digits < 10^digits.length := by
  induction digits with
  | nil => decide
  | cons head rest ih =>
    have small := head.isLt
    simp [digitValue, Nat.pow_succ]
    omega

private theorem value_split (digits : List Digit) (width : Nat) (fits : width ≤ digits.length) :
    digitValue digits = digitValue (digits.take width) + 10^width * digitValue (digits.drop width) := by
  induction width generalizing digits with
  | zero => simp [digitValue]
  | succ width ih =>
    cases digits with
    | nil => simp at fits
    | cons digit rest =>
      have value := ih rest (by simp at fits; omega)
      simp only [List.take_succ_cons, List.drop_succ_cons, digitValue, Nat.pow_succ]
      rw [value]
      simp only [Nat.mul_add, Nat.add_assoc]
      congr 2
      ac_rfl

private theorem read_fraction_result (output : Board limits) (digits : List Digit) (e : Nat)
    (scale : DecimalScale) (scaleValue : scale.value = 10^e)
    (width : match scale with | .tenths => e = 1 | .hundredths => e = 2)
    (fits : e < digits.length) (cursor : output.pos = ((digits.length : Int),4))
    (mark : ∀ u : Int, read output u 8 = if u = (e : Int) then some 19 else none)
    (cells : ∀ i : Nat, read output i 0 = (digits[i]?).map digitGlyph) :
    ∃ result, readFraction output = some result ∧ result.scale = scale ∧
      result.numerator = digitValue digits := by
  have lowLength : (digits.take e).length = e := by simp [Nat.min_eq_left (Nat.le_of_lt fits)]
  have low : readSpan output 0 0 e = some (digitValue (digits.take e)) := by
    have span := readSpan_eq output 0 0 (digits.take e) (by
      intro i hi
      simpa [List.getElem?_take, show i < e by omega] using cells i)
    simpa only [lowLength] using span
  have high : readDigits output 0 e (digits.length-e) = some (digitValue (digits.drop e)) := by
    rw [← List.length_drop]
    apply readDigits_eq
    · have endIndex : (e : Int) + ((digits.drop e).length : Int) = (digits.length : Int) := by
        rw [List.length_drop]
        omega
      rw [endIndex, cells]
      simp
    · intro i _
      simpa [← Int.natCast_add, List.getElem?_drop, Nat.add_comm] using cells (e+i)
  have bound : digitValue (digits.take e) < scale.value := by
    simpa [lowLength, scaleValue] using value_bound (digits.take e)
  refine ⟨⟨digitValue (digits.drop e), scale, ⟨digitValue (digits.take e), bound⟩⟩, ?_, rfl, ?_⟩
  · have intFits : (e : Int) < (digits.length : Int) := by omega
    cases scale <;> simp at width <;> subst e <;> simp at high intFits <;>
      simp [readFraction, mark, cursor, low, high, bound, intFits, guard, bind, Option.bind, pure]
  · simp [DecimalForm.numerator, scaleValue]
    rw [value_split digits e (by omega)]
    ac_rfl

theorem solves_fractionToDecimal (input : DecimalFractionInput) :
    ∃ output actions answer, Runs fractionProgram (displayFraction input) (output, true) actions ∧
      readFraction output = some answer ∧ fractionToDecimalCorrect input answer := by
  obtain ⟨n, scale⟩ := input
  let e : Nat := match scale with | .tenths => 1 | .hundredths => 2
  have scaleValue : scale.value = 10^e := by cases scale <;> rfl
  have scaleWidth : match scale with | .tenths => e = 1 | .hundredths => e = 2 := by cases scale <;> rfl
  let columns := decimalColumns n (10^e)
  obtain ⟨output, actions, ran, cursor, written⟩ := fractionProgram_runs n e
  have run : Runs fractionProgram (displayFraction (n,scale)) (output, true) actions := by
    simpa [displayFraction, scaleValue] using ran
  have marker (u : Int) : read output u 8 = if u = (e : Int) then some 19 else none := by
    rw [written]
    simp [displayColumns, displayRows, InkDecimal.read]
  have numeral (i : Nat) : read output i 0 = ((columns.map Prod.fst)[i]?).map digitGlyph := by
    rw [written]
    simp only [Prod.mk.injEq, show (0 : Int) ≠ 8 by decide, and_false, ite_false]
    change read (displayColumns columns) i 0 = _
    simpa [List.getElem?_map, Function.comp_def, Option.map_map] using (column_cell columns i).1
  have fits : e < (columns.map Prod.fst).length := by
    simpa [columns] using (denominator_columns n e).1
  obtain ⟨answer, decoded, correctScale, exactValue⟩ :=
    read_fraction_result output (columns.map Prod.fst) e scale scaleValue scaleWidth
      fits (by simpa [columns] using cursor) marker numeral
  refine ⟨output, actions, answer, run, decoded, correctScale, ?_⟩
  rw [exactValue, value_first]
  exact (decimalColumns_values n (10^e)).1

/-- Cold study binds the selector and establishes its sweep. -/
theorem place_cold {mastered : Code limits → Prop} :
    Achievable weights mastered placeProgram 29 25 :=
  ⟨placeProgram, Equivalent.refl _, .sweep (.lookup (Or.inl rfl) (.move .stop)) .stop⟩

/-- Cold study binds the point lookup and the two movement sweeps. -/
theorem fraction_cold {mastered : Code limits → Prop} :
    Achievable weights mastered fractionProgram 14 3 :=
  ⟨fractionProgram, Equivalent.refl _, .sweep (.move .stop)
    (.lookup (Or.inl rfl) (.sweep (.move .stop) .stop))⟩

end Grade4.InkPlaces
