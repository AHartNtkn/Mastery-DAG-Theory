import InkFactorsCompare
import InkDivideFrame
import InkGcd

/-! Factor-pair search on the same division worksheet used for divmod. Trial
divisors increase by a decimal carry. Each exact division marks its factor pair. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Grade4.InkFactors
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkDivide
open InkGcd (seq scan copyRightRow)

private abbrev nextRail := offset 0 (-3)
private abbrev outputTag := offset (-1) 3
private abbrev continueTag := offset (-1) 4
private abbrev divisorZeroBit := offset 0 2

private def constant (target : Offset limits) (value : Glyph limits) : Code limits :=
  .inferAt ⟨target, [], by simp, by simp, by decide, [(value, [])],
    by decide +revert, by simp⟩ .stop

private def bitStep (state : Carry) (digit : Digit) : Carry :=
  if digit.val = 0 then state else 1

private def remainderTable : Table limits :=
  ⟨offset 1 (-1), [offset 0 (-1), leftPort], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) bitStep, by decide, by decide +kernel⟩

private def moveBitTable : Table limits :=
  ⟨offset (-1) 2, [offset 0 2], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) (id : Carry → Carry), by decide, by decide +kernel⟩

private def seedBit : Table limits :=
  ⟨offset 0 2, [offset 0 (-1)], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) (id : Carry → Carry), by decide, by decide +kernel⟩

/-- Mark a remainder as nonzero exactly when a written digit is nonzero. -/
def inspectRemainder : Code limits :=
  seq [
    constant (offset 0 (-1)) (carryGlyph 0),
    .sweep hasColumn (.inferAt remainderTable (.move east .stop)) .stop,
    .inferAt seedBit .stop,
    .sweep (.occupied (offset (-1) (-2))) (.inferAt moveBitTable (.move west .stop)) .stop
  ]

private abbrev Outcome := Fin 4

/-- The mark records stop, continue, a square, or a distinct factor pair. -/
def outcome (order : Sign) (nonzero : Carry) : Outcome :=
  if order = less then 0
  else if nonzero = 0 then
    if order = same then 2 else 3
  else 1

def outcomeGlyph (mark : Outcome) : Glyph limits :=
  ⟨14 + mark.val, by change 14 + mark.val < 20; have := mark.isLt; omega⟩

private def outcomeTable : Table limits :=
  ⟨outputTag, [offset (-1) 2, divisorZeroBit], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) (fun order bit => outcomeGlyph (outcome order bit)), by decide, by decide +kernel⟩

def inspectTrial : Code limits :=
  seq [compareQuotient, inspectRemainder, .inferAt outcomeTable .stop]

/-- Divide the live pair and mark the factor-pair outcome on the resulting worksheet. -/
def testTrial : Code limits := append InkDivide.program inspectTrial

private def copyLeft (source target : Offset limits) (different : target ≠ source)
    (rewindPort : Offset limits) : Code limits :=
  seq [walkBy west 2, transferRow source target different west, rewindLeft rewindPort]

/-- Restore the head of the previous division by following its right edge rail. -/

private def restoreInput : Code limits :=
  seq [
    walkBy north 3,
    .sweep (.occupied (offset 0 4)) (walkBy north 7) .stop,
    walkBy south 6,
    copyLeft (offset 0 3) (offset 0 1) (by decide) (offset 1 3),
    .move south .stop
  ]

private def sendDividend : Code limits :=
  .sweep (.occupied nextRail)
    (seq [
      .move south .stop,
      copyLeft (offset 0 3) (offset 0 (-4)) (by decide) (offset 1 3),
      walkBy south 6
    ]) .stop

private def sendTrial : Code limits :=
  seq [
    copyRightRow (offset 0 2) (offset 0 1) (by decide),
    .sweep (.occupied nextRail)
      (seq [
        walkBy south 2,
        copyRightRow (offset 0 3) (offset 0 (-4)) (by decide),
        walkBy south 5
      ]) .stop
  ]

private def addingDigit (carry : Carry) (digit : Digit) : Digit :=
  units (carry.val + digit.val)

private def addingCarry (carry : Carry) (digit : Digit) : Carry :=
  ⟨(carry.val + digit.val) / 10, by have := carry.isLt; have := digit.isLt; omega⟩

private def incrementDigitTable : Table limits :=
  ⟨offset 0 (-4), [offset 0 1, offset 0 2], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) addingDigit, by decide, by decide +kernel⟩

private def incrementCarryTable : Table limits :=
  ⟨offset 1 1, [offset 0 1, offset 0 2], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) addingCarry, by decide, by decide +kernel⟩

private def incrementTrial : Code limits :=
  seq [
    constant (offset 0 1) (carryGlyph 1),
    .sweep (.occupied (offset 0 2))
      (.inferAt incrementDigitTable (.inferAt incrementCarryTable (.move east .stop))) .stop,
    scan (offset (-1) 2) west
  ]

/-- At four rows below the last comparison band, move the dividend and trial into
the next division worksheet. The new partial remainder is zero. -/
private def layoutTrial : Code limits :=
  seq [
    .move south .stop,
    incrementTrial,
    walkBy south 7,
    copyRightRow (offset 0 3) (offset 0 (-4)) (by decide),
    walkBy south 8,
    copyRightRow (offset 0 4) (offset 0 (-4)) (by decide),
    copyRightRow (offset 0 4) (offset 0 (-2)) (by decide) (fun _ => 0)
  ]

private def layoutDividend : Code limits :=
  seq [
    walkBy north 14,
    copyLeft (offset 0 4) (offset 0 (-2)) (by decide) (offset 1 4),
    walkBy south 6,
    copyLeft (offset 0 4) (offset 0 (-2)) (by decide) (offset 1 4),
    walkBy south 6,
    copyLeft (offset 0 4) (offset 0 (-4)) (by decide) (offset 1 4),
    walkBy south 4
  ]

private def layoutNext : Code limits := append layoutTrial layoutDividend

private def rewindComparison : Code limits :=
  .sweep (.isGlyph (offset 0 4) 19) (walkBy north 7) .stop

/-- Rebuild the next trial with the original dividend and the incremented divisor. -/
def reloadTrial : Code limits :=
  seq [restoreInput, sendDividend, rewindComparison, sendTrial, layoutNext]

private def continueFactors (mark : Outcome) : Carry :=
  if mark = 1 ∨ mark = 3 then 1 else 0

def continuePrime (mark : Outcome) : Carry :=
  if mark = 1 then 1 else 0

private def continuationTable (prime : Bool) : Table limits :=
  ⟨continueTag, [outputTag], by decide, by decide, by decide,
    if prime then
      [(carryGlyph 0, [outcomeGlyph 0]), (carryGlyph 0, [outcomeGlyph 2]),
        (carryGlyph 0, [outcomeGlyph 3]), (carryGlyph 1, [outcomeGlyph 1])]
    else
      [(carryGlyph 0, [outcomeGlyph 0]), (carryGlyph 0, [outcomeGlyph 2]),
        (carryGlyph 1, [outcomeGlyph 1]), (carryGlyph 1, [outcomeGlyph 3])],
    by cases prime <;> decide, by cases prime <;> decide +kernel⟩

/-- Apply the search's stopping rule to a written trial outcome. -/
def afterTest (prime : Bool) : Code limits :=
  .inferAt (continuationTable prime)
    (.sweep (.isGlyph continueTag (carryGlyph 1)) reloadTrial .stop)

/-- Inspect the result of the shared division, then load a fresh trial if needed. -/
def afterDivision (prime : Bool) : Code limits := append inspectTrial (afterTest prime)

/-- The division is the first, literal shared segment of either search. -/
def searchStep (prime : Bool) : Code limits := append InkDivide.program (afterDivision prime)

/-- Test trial divisors through the square-root boundary. -/
def factorsProgram : Code limits := .sweep (.occupied unread) (searchStep false) .stop

/-- Stop as soon as a nontrivial divisor has been written. -/
def primeProgram : Code limits := .sweep (.occupied unread) (searchStep true) .stop

def displayFactors (input : FactorsInput) : Board limits := InkGcd.displayOperands input.val 1

def displayPrime (input : PrimeInput) : Board limits := InkGcd.displayOperands input.val 2



/-- Decode the width of the written divisor without reading or interpreting the input. -/
def rowWidth (board : Board limits) (x y : Int) : Nat → Option Nat
  | 0 => if InkDecimal.read board x y = none then some 0 else none
  | fuel + 1 =>
    if (InkDecimal.read board x y).isSome then
      (rowWidth board (x+1) y fuel).map (· + 1)
    else some 0

/-- Read exactly the requested number of digits and check the terminal blank. -/
def readRow (board : Board limits) (x y step : Int) : Nat → Option Nat
  | 0 => if InkDecimal.read board x y = none then some 0 else none
  | width + 1 => do
    let d ← InkDecimal.read board x y
    guard (d.val < 10)
    let higher ← readRow board (x+step) y step width
    return d.val + 10 * higher

/-- Read one written factor pair. The square mark contributes its small factor once. -/
def readPairAt (board : Board limits) (y : Int) (depth : Nat) : Option (Option Nat × Option Nat) := do
  let mark := InkDecimal.read board (-1) (y+3)
  if mark = some (outcomeGlyph 2) ∨ mark = some (outcomeGlyph 3) then
    let width ← rowWidth board 0 (y-2) depth
    guard (0 < width)
    let factor ← readRow board 0 (y-2) 1 width
    if mark = some (outcomeGlyph 2) then
      return (some factor, none)
    else
      let partner ← readRow board (-2) (y+1) (-1) width
      return (some factor, some partner)
  else return (none, none)

/-- Small factors are read down the worksheet. Their partners are read back up. -/
def readPairs (board : Board limits) (y : Int) (depth : Nat) : Nat → Option (List Nat × List Nat)
  | 0 => some ([], [])
  | steps + 1 => do
    let (factor, partner) ← readPairAt board y depth
    let (front, back) ← readPairs board (y-1) depth steps
    return (factor.toList ++ front, back ++ partner.toList)

def readFactors (board : Board limits) : Option (List Nat) := do
  let bottom := board.pos.2
  guard (board.pos.1 = 0 ∧ bottom < 0)
  let last ← InkDecimal.read board (-1) (bottom+3)
  guard (last = outcomeGlyph 0 ∨ last = outcomeGlyph 2)
  let depth := (-bottom).toNat
  let (front, partners) ← readPairs board 0 depth (depth+1)
  return front ++ partners

/-- Decode the final prime-search outcome. -/
def readPrime (board : Board limits) : Option Bool := do
  guard (board.pos.1 = 0 ∧ board.pos.2 < 0)
  let mark ← InkDecimal.read board (-1) (board.pos.2+3)
  if mark = outcomeGlyph 0 then some true
  else if mark = outcomeGlyph 2 ∨ mark = outcomeGlyph 3 then some false
  else none


private def remainderColumn : Code limits :=
  .inferAt remainderTable (.move east .stop)

private def remainderSweep : Code limits :=
  .sweep hasColumn remainderColumn .stop

private theorem remainderColumn_runs (board : Board limits) (x y : Int)
    (digit : Digit) (incoming : Carry)
    (cursor : board.pos = (x,y))
    (stored : InkDecimal.read board x y = some (digitGlyph digit))
    (state : InkDecimal.read board x (y-1) = some (carryGlyph incoming))
    (fresh : InkDecimal.read board (x+1) (y-1) = none) :
    ∃ output actions, Runs remainderColumn board (output,true) actions ∧
      output.pos = (x+1,y) ∧
      ∀ u v, InkDecimal.read output u v =
        if (u,v) = (x+1,y-1) then some (carryGlyph (bitStep incoming digit)) else InkDecimal.read board u v := by
  let target := offset 1 (-1)
  let written := write board target (carryGlyph (bitStep incoming digit))
  have loadedDigit : sample board leftPort = some (digitGlyph digit) := by
    simpa [sample, InkDecimal.read, cursor, shift] using stored
  have loadedBit : sample board (offset 0 (-1)) = some (carryGlyph incoming) := by
    simpa [sample, InkDecimal.read, cursor, shift, Int.sub_eq_add_neg] using state
  have blank : sample board target = none := by
    simpa [sample, InkDecimal.read, cursor, shift, target, Int.sub_eq_add_neg] using fresh
  have filled : fill remainderTable board = some written := by
    apply binary_fill rfl
    · exact blank
    · simp [remainderTable, List.mapM, List.mapM.loop, loadedBit, loadedDigit]
  let output := moveBy east written
  refine ⟨output, [.lookup target [offset 0 (-1), leftPort] (sample written target), .move east],
    ⟨3, [lookup remainderTable, Ink.walk], ?_⟩, ?_, ?_⟩
  · simp only [remainderColumn, evaluate, filled, bind, Option.bind, pure]
    rfl
  · simp [output, moveBy, written, write, shift, cursor]
  · intro u v
    simp [output, moveBy, written, write, shift, cursor, InkDecimal.read, target, Int.sub_eq_add_neg]

/-- Fold the row of actual remainder digits from units to greatest place.
Only the row of nonzero-status bits is written. -/
theorem remainderSweep_runs (board : Board limits) (x y : Int) (digits : List Digit)
    (incoming : Carry)
    (cursor : board.pos = (x,y))
    (digitRow : ∀ i : Nat, InkDecimal.read board (x+i) y = digits[i]?.map digitGlyph)
    (state : InkDecimal.read board x (y-1) = some (carryGlyph incoming))
    (clear : ∀ u : Int, x < u → InkDecimal.read board u (y-1) = none) :
    ∃ output actions, Runs remainderSweep board (output,true) actions ∧
      output.pos = (x+(digits.length : Int),y) ∧
      InkDecimal.read output (x+(digits.length : Int)) (y-1) =
        some (carryGlyph (digits.foldl bitStep incoming)) ∧
      ∀ u v, u ≤ x ∨ x+(digits.length : Int) < u ∨ v ≠ y-1 →
        InkDecimal.read output u v = InkDecimal.read board u v := by
  induction digits generalizing board x incoming with
  | nil =>
    have first := digitRow 0
    have off : sees board hasColumn = false := by
      have blank : sample board leftPort = none := by
        simpa [sample, shift, cursor, InkDecimal.read] using first
      simp [sees, blank]
    obtain ⟨actions, ran⟩ := repeat_stop hasColumn remainderColumn board off
    exact ⟨board, actions, ran, by simpa using cursor, by simpa using state, fun _ _ _ => rfl⟩
  | cons head tail ih =>
    have first : InkDecimal.read board x y = some (digitGlyph head) := by simpa using digitRow 0
    obtain ⟨middle, front, one, next, update⟩ :=
      remainderColumn_runs board x y head incoming cursor first state (clear (x+1) (by omega))
    have address (i : Nat) : x+1+(i : Int) = x + ((i+1 : Nat) : Int) := by omega
    have tailRow (i : Nat) :
        InkDecimal.read middle (x+1+(i : Int)) y = tail[i]?.map digitGlyph := by
      rw [update, ite_eq_right (by simp; omega), address]
      exact digitRow (i+1)
    obtain ⟨output, actions, later, endpoint, carryFound, preserved⟩ :=
      ih middle (x+1) (bitStep incoming head) next tailRow (by simp [update])
        (fun u beyond => by rw [update, ite_eq_right (by simp; omega)]; exact clear u (by omega))
    have enabled : sees board hasColumn = true := by
      have present : sample board leftPort = some (digitGlyph head) := by
        simpa [sample, shift, cursor, InkDecimal.read] using first
      simp [sees, present]
    obtain ⟨allActions, ran⟩ := repeat_step hasColumn remainderColumn enabled ⟨front,one⟩ ⟨actions,later⟩
    have endColumn : x+1+(tail.length : Int) = x+(((head :: tail).length : Nat) : Int) := by
      simp
      omega
    refine ⟨output, allActions, ran, by simpa [endColumn] using endpoint,
      by simpa [endColumn] using carryFound, ?_⟩
    intro u v outside
    rw [preserved _ _ (by omega), update, ite_eq_right (by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      simp at outside
      omega)]

/-- The remainder mark is the logical OR of the nonzero digit tests. -/
theorem remainder_fold_eq_zero (digits : List Digit) (incoming : Carry) :
    digits.foldl bitStep incoming = 0 ↔ incoming = 0 ∧ digitValue digits = 0 := by
  induction digits generalizing incoming with
  | nil => simp [digitValue]
  | cons digit digits ih =>
    simp only [List.foldl_cons, ih, bitStep, digitValue]
    by_cases zero : digit.val = 0
    · simp [zero]; omega
    ·
      simp [zero, show (1 : Carry) ≠ 0 by decide]


private theorem constant_runs (target : Offset limits) (value : Glyph limits)
    (board : Board limits) (fresh : sample board target = none) :
    ∃ actions, Runs (constant target value) board (write board target value,true) actions := by
  let table : Table limits :=
    ⟨target, [], by simp, by simp, by decide, [(value, [])], by decide +revert, by simp⟩
  have filled : fill table board = some (write board target value) := by
    simp [fill, table, fresh, unanimous, bind, Option.bind, pure, guard, write]
  exact ⟨[.lookup target [] (sample (write board target value) target)],
    ⟨2, [lookup table], by simp [constant, evaluate, table, filled, bind, Option.bind, pure]⟩⟩

private theorem reverseBit_runs (board : Board limits) (y : Int) (width : Nat) (value : Carry)
    (cursor : board.pos = ((width : Int),y))
    (rail : ∀ i : Nat, i < width → (InkDecimal.read board i (y-2)).isSome = true)
    (edge : InkDecimal.read board (-1) (y-2) = none)
    (state : InkDecimal.read board width (y+2) = some (carryGlyph value))
    (fresh : ∀ u : Int, 0 ≤ u → u < width → InkDecimal.read board u (y+2) = none) :
    ∃ output actions,
      Runs (.sweep (.occupied (offset (-1) (-2))) (.inferAt moveBitTable (.move west .stop)) .stop)
        board (output,true) actions ∧ output.pos = (0,y) ∧
      InkDecimal.read output 0 (y+2) = some (carryGlyph value) ∧
      ∀ u v, v ≠ y+2 ∨ u < 0 ∨ (width : Int) ≤ u →
        InkDecimal.read output u v = InkDecimal.read board u v := by
  let previous : Sensor limits := .occupied (offset (-1) (-2))
  let body : Code limits := .inferAt moveBitTable (.move west .stop)
  let invariant (i : Nat) (current : Board limits) :=
    current.pos = (((width-i : Nat) : Int),y) ∧
    InkDecimal.read current ((width-i : Nat) : Int) (y+2) = some (carryGlyph value) ∧
    ∀ u v, v ≠ y+2 ∨ u < ((width-i : Nat) : Int) ∨ (width : Int) ≤ u →
      InkDecimal.read current u v = InkDecimal.read board u v
  have step (i : Nat) (before : i < width) (current : Board limits) (valid : invariant i current) :
      sees current previous = true ∧
      ∃ out actions, Runs body current (out,true) actions ∧ invariant (i+1) out := by
    let col := width-(i+1)
    have here : current.pos = ((col : Int)+1,y) := by
      rw [valid.1]
      congr 1
      dsimp [col]
      omega
    have atLeft : (col : Int)+1+(-1) = col := by omega
    have beforeEnd : col < width := by dsimp [col]; omega
    have occupied : sees current previous = true := by
      change (InkDecimal.read current _ _).isSome = true
      rw [here]
      simp only
      rw [atLeft]
      change (InkDecimal.read current col (y-2)).isSome = true
      rw [valid.2.2 _ _ (.inl (by omega))]
      exact rail col beforeEnd
    let mark := offset (-1) 2
    let written := write current mark (carryGlyph value)
    have available : sample current (offset 0 2) = some (carryGlyph value) := by
      simpa [sample, InkDecimal.read, shift, valid.1] using valid.2.1
    have vacant : sample current mark = none := by
      change InkDecimal.read current _ _ = none
      rw [here]
      simp only
      rw [atLeft, valid.2.2 _ _ (.inr (.inl (by dsimp [col]; omega)))]
      exact fresh _ (by omega) (by exact_mod_cast beforeEnd)
    have filled : fill moveBitTable current = some written := by
      apply unary_fill (apply := (id : Carry → Carry)) rfl
      · exact vacant
      · simp [moveBitTable, List.mapM, List.mapM.loop, available]
    let next := moveBy west written
    have cells (u v : Int) : InkDecimal.read next u v =
        if (u,v) = ((col : Int),y+2) then some (carryGlyph value) else InkDecimal.read current u v := by
      simp [next, moveBy, written, write, mark, InkDecimal.read, here, shift, atLeft]
    refine ⟨occupied, next, [.lookup mark [offset 0 2] (sample written mark), .move west],
      ⟨3, [lookup moveBitTable, Ink.walk], ?_⟩, ?_, ?_, ?_⟩
    · simp only [body, evaluate, filled, bind, Option.bind, pure]
      rfl
    · simp [next, moveBy, written, write, here, shift, atLeft, col]
    · simp [cells, col]
    · intro u v outside
      have off : (u,v) ≠ ((col : Int),y+2) := by
        intro equal
        have ⟨hx,hy⟩ := Prod.mk.inj equal
        change v ≠ y+2 ∨ u < (col : Int) ∨ (width : Int) ≤ u at outside
        omega
      rw [cells, ite_eq_right off]
      apply valid.2.2
      change v ≠ y+2 ∨ u < (col : Int) ∨ (width : Int) ≤ u at outside
      dsimp [col] at outside
      omega
  have halt (current : Board limits) (valid : invariant width current) :
      sees current previous = false := by
    have here : current.pos = (0,y) := by simpa using valid.1
    have blank : sample current (offset (-1) (-2)) = none := by
      change InkDecimal.read current _ _ = _
      rw [here]
      change InkDecimal.read current (-1) (y-2) = none
      exact (valid.2.2 _ _ (.inl (by omega))).trans edge
    simp [previous, sees, blank]
  obtain ⟨output, actions, ran, here, bit, frame⟩ :=
    sweep_runs previous body invariant width step halt board
      ⟨by simpa using cursor, by simpa using state, fun _ _ _ => rfl⟩
  exact ⟨output, actions, ran, by simpa using here, by simpa using bit, by simpa using frame⟩


/-- A charged zero test reads every remainder digit and returns the resulting bit
to the units column. No input or output track is changed. -/
theorem inspectRemainder_runs (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y))
    (row : ∀ i : Nat, InkDecimal.read input i y = digits[i]?.map digitGlyph)
    (rail : ∀ i : Nat, i < digits.length → (InkDecimal.read input i (y-2)).isSome = true)
    (westBlank : InkDecimal.read input (-1) (y-2) = none)
    (below : ∀ u : Int, 0 ≤ u → InkDecimal.read input u (y-1) = none)
    (above : ∀ u : Int, 0 ≤ u → u ≤ (digits.length : Int) →
      InkDecimal.read input u (y+2) = none) :
    ∃ (output : Board limits) (actions : List (Action limits)) (bit : Carry), Runs inspectRemainder input (output,true) actions ∧
      output.pos = (0,y) ∧ InkDecimal.read output 0 (y+2) = some (carryGlyph bit) ∧
      (bit = 0 ↔ digitValue digits = 0) ∧
      ∀ u v, (u < 0 ∨ (digits.length : Int) < u) ∨ (v ≠ y-1 ∧ v ≠ y+2) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let start := write input (offset 0 (-1)) (carryGlyph 0)
  have startBlank : sample input (offset 0 (-1)) = none := by
    simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using below 0 (by decide)
  have startRan : ∃ actions, Runs (constant (offset 0 (-1)) (carryGlyph 0)) input (start,true) actions :=
    constant_runs _ _ _ startBlank
  have startEffect (u v : Int) : InkDecimal.read start u v =
      if (u,v) = (0,y-1) then some (carryGlyph 0) else InkDecimal.read input u v := by
    simp [start, write, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg]
  obtain ⟨last, front, swept, atLast, written, sweptFrame⟩ :=
    remainderSweep_runs start 0 y digits 0 cursor
      (fun i => by simpa [startEffect, show y ≠ y-1 by omega] using row i)
      (by simp [startEffect])
      (fun u hu => by simp [startEffect, show u ≠ 0 by omega, below u (by omega)])
  let bit := digits.foldl bitStep 0
  have lastPos : last.pos = ((digits.length : Int),y) := by simpa using atLast
  have oldMark : sample last (offset 0 (-1)) = some (carryGlyph bit) := by
    simpa [sample, shift, lastPos, InkDecimal.read, Int.sub_eq_add_neg, bit] using written
  have preserved (u v : Int) (away : u < 0 ∨ (digits.length : Int) < u ∨ v ≠ y-1) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    rw [sweptFrame _ _ (by omega), startEffect, ite_eq_right (by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      omega)]
  have blank : sample last (offset 0 2) = none := by
    change InkDecimal.read last _ _ = _
    rw [lastPos]
    change InkDecimal.read last digits.length (y+2) = none
    rw [preserved _ _ (Or.inr (Or.inr (by omega)))]
    exact above _ (by omega) (by omega)
  let returning := write last (offset 0 2) (carryGlyph bit)
  have seeded : fill seedBit last = some returning := by
    apply unary_fill (apply := (id : Carry → Carry)) rfl
    · exact blank
    · simp [seedBit, List.mapM, List.mapM.loop, oldMark] <;> rfl
  have seedRan : ∃ actions, Runs (.inferAt seedBit .stop) last (returning,true) actions := by
    refine ⟨[.lookup seedBit.target seedBit.inputs (sample returning seedBit.target)],
      ⟨2, [lookup seedBit], ?_⟩⟩
    simp [evaluate, seeded, bind, Option.bind, pure]
  have seedEffect (u v : Int) : InkDecimal.read returning u v =
      if (u,v) = ((digits.length : Int), y+2) then some (carryGlyph bit) else InkDecimal.read last u v := by
    simp [returning, write, shift, lastPos, InkDecimal.read]
  have seedFrame (u v : Int) (away : v ≠ y+2 ∨ u < (digits.length : Int)) :
      InkDecimal.read returning u v = InkDecimal.read last u v := by
    rw [seedEffect, ite_eq_right (by
      intro hit
      have ⟨hx,hy⟩ := Prod.mk.inj hit
      omega)]
  obtain ⟨output, back, reversed, atHead, finalBit, reverseFrame⟩ :=
    reverseBit_runs returning y digits.length bit lastPos
      (fun i inside => by
        rw [seedFrame _ _ (Or.inl (by omega)), preserved _ _ (Or.inr (Or.inr (by omega)))]
        exact rail i inside)
      (by rw [seedFrame _ _ (Or.inl (by omega)), preserved _ _ (Or.inr (Or.inr (by omega)))]
          exact westBlank)
      (by simp [seedEffect])
      (fun u lo hi => by
        rw [seedFrame _ _ (Or.inr hi), preserved _ _ (Or.inr (Or.inr (by omega)))]
        exact above _ lo (by omega))
  obtain ⟨actions, ran⟩ := runs_then startRan (runs_then ⟨front,swept⟩ (runs_then seedRan ⟨back,reversed⟩))
  refine ⟨output, actions, bit, ran, atHead, finalBit, by simp [bit, remainder_fold_eq_zero], ?_⟩
  intro u v outside
  rw [reverseFrame _ _ (by omega), seedEffect, ite_eq_right (by
    intro hit
    have ⟨hx,hy⟩ := Prod.mk.inj hit
    omega), preserved _ _ (by omega)]


private theorem outcome_lookup_runs (input : Board limits) (y : Int) (order : Sign) (nonzero : Carry)
    (cursor : input.pos = (0,y))
    (orderMark : InkDecimal.read input (-1) (y+2) = some (glyph (by decide) order))
    (remMark : InkDecimal.read input 0 (y+2) = some (carryGlyph nonzero))
    (fresh : InkDecimal.read input (-1) (y+3) = none) :
    ∃ output actions, Runs (.inferAt outcomeTable .stop) input (output,true) actions ∧
      output.pos = (0,y) ∧
      ∀ u v, InkDecimal.read output u v =
        if (u,v) = (-1,y+3) then some (outcomeGlyph (outcome order nonzero)) else InkDecimal.read input u v := by
  let mark := outcomeGlyph (outcome order nonzero)
  let output := write input outputTag mark
  have signSeen : sample input (offset (-1) 2) = some (glyph (by decide) order) := by
    simpa [sample, shift, cursor, InkDecimal.read] using orderMark
  have remSeen : sample input divisorZeroBit = some (carryGlyph nonzero) := by
    simpa [sample, shift, cursor, InkDecimal.read] using remMark
  have markBlank : sample input outputTag = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using fresh
  have filled : fill outcomeTable input = some output := by
    change fill outcomeTable input = some (write input outputTag (glyph (by decide) mark))
    apply binary_fill (apply := fun order bit => outcomeGlyph (outcome order bit)) rfl
    · exact markBlank
    · simp [outcomeTable, List.mapM, List.mapM.loop, signSeen, remSeen]
  refine ⟨output, [.lookup outcomeTable.target outcomeTable.inputs (sample output outcomeTable.target)],
    ⟨2, [lookup outcomeTable], ?_⟩, cursor, ?_⟩
  · simp [evaluate, filled, bind, Option.bind, pure]
  · intro u v
    simp [output, write, shift, cursor, InkDecimal.read, mark]

/-- Compare and test a completed division. Its factor digits remain on the three
result tracks, and only the written tests choose the pair mark. -/
theorem inspectTrial_runs (band input : Board limits) (y : Int) (columns : Columns)
    (quotient : List Digit) (ready : Band band y columns [] quotient false)
    (cursor : input.pos = ((columns.length : Int),y)) (ink : input.ink = band.ink)
    (width : quotient.length = columns.length) :
    ∃ (output : Board limits) (actions : List (Action limits)) (bit : Carry), Runs inspectTrial input (output,true) actions ∧
      output.pos = (0,y) ∧
      (bit = 0 ↔ digitValue (columns.map Prod.fst) = 0) ∧
      InkDecimal.read output (-1) (y+3) =
        some (outcomeGlyph
          (outcome ((quotient.zip (columns.map Prod.snd)).foldl
            (fun old (a,b) => moreSignificant old (digitOrder a b)) same) bit)) ∧
      (∀ i : Nat, InkDecimal.read output i y = columns[i]?.map (digitGlyph ∘ Prod.fst)) ∧
      (∀ i : Nat, InkDecimal.read output i (y-2) = columns[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      LeftTrack output (y+1) quotient ∧
      ComparisonLanes output y quotient.length ∧ InkDecimal.read output (-1) (y+4) = none ∧
      InkDecimal.read output (-2) y = none ∧
      (∀ u v, v = y-2 ∨ y+4 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, v ≠ y+3 → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) := by
  let order := (quotient.zip (columns.map Prod.snd)).foldl
    (fun old (a,b) => moreSignificant old (digitOrder a b)) same
  obtain ⟨comp, first, compared, atHead, sign, compLanes, compFrame, compMarks⟩ :=
    compareQuotient_runs band input y columns quotient ready cursor ink width
  have compPreserves (u v : Int) (above : y-2 ≤ v)
      (away : u ≠ -1 ∨ (v ≠ y-1 ∧ v ≠ y ∧ v ≠ y+2)) :
      InkDecimal.read comp u v = InkDecimal.read band u v := by
    rw [compFrame u v above away]
    simp [InkDecimal.read, ink]
  let remainder := columns.map Prod.fst
  obtain ⟨checked, second, bitMark, check, checkedPos, nonzero, test, checkFrame⟩ :=
    inspectRemainder_runs comp y remainder atHead
      (fun i => by rw [compPreserves _ _ (by omega) (.inl (by omega))]
                   simp [remainder, ready.remainder, List.getElem?_map, Option.map_map])
      (fun i hi => by
        rw [compPreserves _ _ (by omega) (.inl (by omega)), ready.divisor]
        simp [List.getElem?_eq_getElem (show i < columns.length by simpa [remainder] using hi)])
      (by rw [compPreserves _ _ (by omega) (.inr (by omega))]
          exact ready.blank _ _ (by omega) (by unfold BandSlots; omega))
      (fun u low => by rw [compPreserves _ _ (by omega) (.inl (by omega))]
                       exact ready.blank _ _ (by omega) (by unfold BandSlots; omega))
      (fun u low _ => by rw [compPreserves _ _ (by omega) (.inl (by omega))]
                         exact ready.blank _ _ (by omega) (by unfold BandSlots; omega))
  have signStill : InkDecimal.read checked (-1) (y+2) = some (glyph (by decide) order) := by
    rw [checkFrame _ _ (.inl (.inl (by decide)))]
    exact sign
  have outcomeFresh : InkDecimal.read checked (-1) (y+3) = none := by
    rw [checkFrame _ _ (.inl (.inl (by decide))), compPreserves _ _ (by omega) (.inr (by omega))]
    exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  obtain ⟨output, third, marked, atEnd, effect⟩ :=
    outcome_lookup_runs checked y order bitMark checkedPos signStill nonzero outcomeFresh
  obtain ⟨actions, ran⟩ := runs_then ⟨first,compared⟩ (runs_then ⟨second,check⟩ ⟨third,marked⟩)
  have lowerFrame (u v : Int) (lower : v ≤ y-2) :
      InkDecimal.read output u v = InkDecimal.read comp u v := by
    rw [effect, ite_eq_right (by simp; omega), checkFrame _ _ (.inr (by omega))]
  refine ⟨output, actions, bitMark, ran, atEnd, test, by simp [effect, order], ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [effect, ite_eq_right (by simp), checkFrame _ _ (.inr (by omega)),
      compPreserves _ _ (by omega) (.inl (by omega))]
    exact ready.remainder i
  · intro i
    rw [effect, ite_eq_right (by simp), checkFrame _ _ (.inr (by omega)),
      compPreserves _ _ (by omega) (.inl (by omega))]
    exact ready.divisor i
  · intro i
    rw [effect, ite_eq_right (by simp), checkFrame _ _ (.inr (by omega)),
      compPreserves _ _ (by omega) (.inl (by omega))]
    exact ready.quotientTrack i


  · intro i pos within
    rw [lowerFrame _ _ (by omega)]
    exact compLanes.rails i pos within
  · intro i within u w
    rw [lowerFrame _ _ (by omega)]
    exact compLanes.leftSpare i within u w
  · intro i within u
    rw [lowerFrame _ _ (by omega)]
    exact compLanes.trialSpare i within u
  · intro u v low
    rw [lowerFrame _ _ (by omega)]
    exact compLanes.below u v low
  · rw [effect, ite_eq_right (by simp), checkFrame _ _ (.inr (by omega)),
      compPreserves _ _ (by omega) (.inr (by omega))]
    exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  · rw [effect, ite_eq_right (by simp), checkFrame _ _ (.inl (.inl (by decide))),
      compPreserves _ _ (by omega) (.inl (by decide))]
    exact ready.unreadTrack 0
  · intro u v untouched
    rw [effect, ite_eq_right (by simp; omega), checkFrame _ _ (.inr (by omega)),
      compFrame _ _ (by omega) (.inr (by omega))]

  · intro v mark away low high written
    rw [effect, ite_eq_right (by simp [away]), checkFrame _ _ (.inl (.inl (by decide)))] at written
    exact compMarks v mark low high written

private def incrementColumn : Code limits :=
  .inferAt incrementDigitTable (.inferAt incrementCarryTable (.move east .stop))

/-- The decimal digits and outgoing carry of a units increment. -/
def incrementDigits (carry : Carry) : List Digit → List Digit × Carry
  | [] => ([],carry)
  | digit::higher =>
    let result := incrementDigits (addingCarry carry digit) higher
    (addingDigit carry digit :: result.1, result.2)

/-- One decimal increment preserves the full value when the final carry is counted. -/
theorem incrementDigits_value (carry : Carry) (digits : List Digit) :
    digitValue (incrementDigits carry digits).1 +
      10 ^ digits.length * (incrementDigits carry digits).2.val = digitValue digits + carry.val := by
  induction digits generalizing carry with
  | nil => simp [incrementDigits, digitValue]
  | cons digit higher ih =>
    have next := ih (addingCarry carry digit)
    have split : (addingDigit carry digit).val + 10 * (addingCarry carry digit).val =
        carry.val + digit.val := by
      exact Nat.mod_add_div _ _
    simp only [incrementDigits, digitValue, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (10 ^ higher.length) 10, Nat.mul_assoc]
    omega

private theorem incrementColumn_runs (input : Board limits) (x y : Int) (carry : Carry) (digit : Digit)
    (cursor : input.pos = (x,y))
    (stored : InkDecimal.read input x (y+2) = some (digitGlyph digit))
    (incoming : InkDecimal.read input x (y+1) = some (carryGlyph carry))
    (freshDigit : InkDecimal.read input x (y-4) = none)
    (freshCarry : InkDecimal.read input (x+1) (y+1) = none) :
    ∃ output actions, Runs incrementColumn input (output,true) actions ∧ output.pos = (x+1,y) ∧
      ∀ u v, InkDecimal.read output u v =
        if (u,v) = (x+1,y+1) then some (carryGlyph (addingCarry carry digit))
        else if (u,v) = (x,y-4) then some (digitGlyph (addingDigit carry digit))
        else InkDecimal.read input u v := by
  let low := write input (offset 0 (-4)) (digitGlyph (addingDigit carry digit))
  let high := write low (offset 1 1) (carryGlyph (addingCarry carry digit))
  let output := moveBy east high
  have inputDigit : sample input (offset 0 2) = some (digitGlyph digit) := by
    simpa [sample, shift, cursor, InkDecimal.read] using stored
  have inputCarry : sample input (offset 0 1) = some (carryGlyph carry) := by
    simpa [sample, shift, cursor, InkDecimal.read] using incoming
  have digitBlank : sample input (offset 0 (-4)) = none := by
    simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using freshDigit
  have digitFilled : fill incrementDigitTable input = some low := by
    apply binary_fill (apply := addingDigit) rfl
    · exact digitBlank
    · simp [incrementDigitTable, List.mapM, List.mapM.loop, inputDigit, inputCarry]
  have lowRead (u v : Int) : InkDecimal.read low u v =
      if (u,v) = (x,y-4) then some (digitGlyph (addingDigit carry digit)) else InkDecimal.read input u v := by
    simp [low, write, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg]
  have lowDigit : sample low (offset 0 2) = some (digitGlyph digit) := by
    change InkDecimal.read low _ _ = _
    rw [show low.pos = (x,y) from cursor]
    simpa [lowRead, show y+2 ≠ y-4 by omega] using stored
  have lowCarry : sample low (offset 0 1) = some (carryGlyph carry) := by
    change InkDecimal.read low _ _ = _
    rw [show low.pos = (x,y) from cursor]
    simpa [lowRead, show y+1 ≠ y-4 by omega] using incoming
  have carryBlank : sample low (offset 1 1) = none := by
    change InkDecimal.read low _ _ = _
    rw [show low.pos = (x,y) from cursor]
    simpa [lowRead, show y+1 ≠ y-4 by omega] using freshCarry
  have carryFilled : fill incrementCarryTable low = some high := by
    apply binary_fill (apply := addingCarry) rfl
    · exact carryBlank
    · simp [incrementCarryTable, List.mapM, List.mapM.loop, lowDigit, lowCarry]
  refine ⟨output, [.lookup incrementDigitTable.target incrementDigitTable.inputs
    (sample low incrementDigitTable.target), .lookup incrementCarryTable.target incrementCarryTable.inputs
    (sample high incrementCarryTable.target), .move east],
    ⟨4,[lookup incrementDigitTable, lookup incrementCarryTable, Ink.walk],?_⟩, ?_, ?_⟩
  · simp only [incrementColumn, evaluate, digitFilled, carryFilled, bind, Option.bind, pure]
    rfl
  · simp [output, high, low, moveBy, write, shift, cursor]
  · intro u v
    change (if (u,v) = shift low.pos (1,1) then some (carryGlyph (addingCarry carry digit))
      else InkDecimal.read low u v) = _
    rw [show low.pos = (x,y) from cursor, lowRead]
    rfl

/-- Each actual carry step writes the corresponding incremented digit. -/
theorem incrementSweep_runs (input : Board limits) (x y : Int) (digits : List Digit) (carry : Carry)
    (cursor : input.pos = (x,y))
    (row : ∀ i : Nat, InkDecimal.read input (x+i) (y+2) = digits[i]?.map digitGlyph)
    (incoming : InkDecimal.read input x (y+1) = some (carryGlyph carry))
    (fresh : ∀ u : Int, x ≤ u → InkDecimal.read input u (y-4) = none)
    (carryFresh : ∀ u : Int, x < u → InkDecimal.read input u (y+1) = none) :
    ∃ output actions, Runs (.sweep (.occupied (offset 0 2)) incrementColumn .stop)
      input (output,true) actions ∧ output.pos = (x+(digits.length : Int),y) ∧
      (∀ i : Nat, InkDecimal.read output (x+i) (y-4) = (incrementDigits carry digits).1[i]?.map digitGlyph) ∧
      InkDecimal.read output (x+(digits.length : Int)) (y+1) = some (carryGlyph (incrementDigits carry digits).2) ∧
      ∀ u v, u < x ∨ (v ≠ y+1 ∧ v ≠ y-4) → InkDecimal.read output u v = InkDecimal.read input u v := by
  induction digits generalizing input x carry with
  | nil =>
    have noDigit : sample input (offset 0 2) = none := by
      simpa [sample, shift, cursor, InkDecimal.read] using row 0
    obtain ⟨actions, ran⟩ := repeat_stop (.occupied (offset 0 2)) incrementColumn input (by simp [sees,noDigit])
    exact ⟨input, actions, ran, by simpa using cursor, fun i => fresh _ (by omega),
      by simpa [incrementDigits] using incoming, fun _ _ _ => rfl⟩
  | cons digit tail ih =>
    have head : InkDecimal.read input x (y+2) = some (digitGlyph digit) := by simpa using row 0
    obtain ⟨next, first, wrote, nextPos, stepEffect⟩ :=
      incrementColumn_runs input x y carry digit cursor head incoming (fresh _ (by omega)) (carryFresh _ (by omega))
    have address (i : Nat) : x+1+(i : Int) = x+((i+1 : Nat) : Int) := by omega
    have keepTail (i : Nat) :
        InkDecimal.read next (x+1+(i : Int)) (y+2) = tail[i]?.map digitGlyph := by
      rw [stepEffect, ite_eq_right (by simp), ite_eq_right (by simp; omega), address]
      exact row (i+1)
    obtain ⟨output, rest, ran, atEnd, tailDigits, terminal, frame⟩ :=
      ih next (x+1) (addingCarry carry digit) nextPos keepTail
        (by simp [stepEffect])
        (fun u atOrAfter => by
          rw [stepEffect, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
          exact fresh _ (by omega))
        (fun u after => by
          rw [stepEffect, ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
          exact carryFresh _ (by omega))
    have loaded : sample input (offset 0 2) = some (digitGlyph digit) := by
      simpa [sample, shift, cursor, InkDecimal.read] using head
    obtain ⟨actions, full⟩ := repeat_step (.occupied (offset 0 2)) incrementColumn
      (by simp [sees, loaded]) ⟨first,wrote⟩ ⟨rest,ran⟩
    have endpoint : x+1+(tail.length : Int) = x+(((digit::tail).length : Nat) : Int) := by
      simp
      omega
    refine ⟨output, actions, full, by simpa [endpoint] using atEnd, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | zero => rw [show x+(0 : Nat) = x by omega, frame _ _ (.inl (by omega)), stepEffect]
                simp [incrementDigits, show y-4 ≠ y+1 by omega]
      | succ i => rw [← address]
                  exact tailDigits i
    · simpa [endpoint, incrementDigits] using terminal
    · intro u v outside
      rw [frame _ _ (by omega), stepEffect, ite_eq_right (by
        intro hit
        have ⟨hu,hv⟩ := Prod.mk.inj hit
        omega), ite_eq_right (by
        intro hit
        have ⟨hu,hv⟩ := Prod.mk.inj hit
        omega)]


/-- The actual increment consumes no preprinted trial values. The final carry is
written at the right edge, and the cursor returns to the units column. -/
theorem incrementTrial_runs (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y))
    (row : InkGcd.DigitRow input 0 (y+2) digits)
    (fresh : ∀ u : Int, 0 ≤ u → InkDecimal.read input u (y-4) = none)
    (carryFresh : ∀ u : Int, 0 ≤ u → InkDecimal.read input u (y+1) = none) :
    ∃ output actions, Runs incrementTrial input (output,true) actions ∧ output.pos = (0,y) ∧
      (∀ i : Nat, InkDecimal.read output i (y-4) = (incrementDigits 1 digits).1[i]?.map digitGlyph) ∧
      InkDecimal.read output digits.length (y+1) = some (carryGlyph (incrementDigits 1 digits).2) ∧
      ∀ u v, u < 0 ∨ (v ≠ y+1 ∧ v ≠ y-4) → InkDecimal.read output u v = InkDecimal.read input u v := by
  let seed := write input (offset 0 1) (carryGlyph 1)
  have free : sample input (offset 0 1) = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using carryFresh 0 (by decide)
  have initialized := constant_runs (offset 0 1) (carryGlyph 1) input free
  have effect (u v : Int) : InkDecimal.read seed u v =
      if (u,v) = (0,y+1) then some (carryGlyph 1) else InkDecimal.read input u v := by
    simp [seed, write, shift, cursor, InkDecimal.read]
  obtain ⟨endBoard, added, ran, location, stored, finalCarry, addedFrame⟩ :=
    incrementSweep_runs seed 0 y digits 1 cursor
      (fun i => by rw [effect, ite_eq_right (by simp)]; exact row.cell i)
      (by simp [effect])
      (fun u low => by rw [effect, ite_eq_right (by simp; omega)]; exact fresh u low)
      (fun u low => by rw [effect, ite_eq_right (by simp; omega)]; exact carryFresh u (by omega))
  have kept : InkGcd.DigitRow endBoard 0 (y+2) digits := by
    apply row.congr
    intro u
    change InkDecimal.read endBoard _ _ = InkDecimal.read input _ _
    rw [addedFrame _ _ (.inr (by omega)), effect, ite_eq_right (by simp)]
  obtain ⟨output, back, rewound, ink, endCursor⟩ :=
    InkGcd.rewind_row_runs endBoard 0 y 2 digits (offset (-1) 2) rfl
      digits.length (by omega) location kept
  obtain ⟨actions, all⟩ := runs_then initialized (runs_then ⟨added,ran⟩ ⟨back,rewound⟩)
  refine ⟨output, actions, all, endCursor, ?_, ?_, ?_⟩
  · intro i
    simpa [InkDecimal.read, ink] using stored i
  · simpa [InkDecimal.read, ink] using finalCarry
  · intro u v outside
    change output.ink _ = _
    rw [ink]
    change InkDecimal.read endBoard _ _ = _
    rw [addedFrame _ _ outside, effect, ite_eq_right (by
      intro hit
      have ⟨hu,hv⟩ := Prod.mk.inj hit
      omega)]


private theorem copyLeft_runs (input : Board limits) (y : Int) (digits : List Digit)
    (source target rewindPort : Offset limits) (different : target ≠ source)
    (sourceX : source.val.1 = 0) (targetX : target.val.1 = 0)
    (rewindX : rewindPort.val.1 = 1) (rewindY : rewindPort.val.2 = source.val.2)
    (differentRows : source.val.2 ≠ target.val.2)
    (cursor : input.pos = (0,y))
    (row : LeftTrack input (y+source.val.2) digits)
    (edge : InkDecimal.read input (-1) (y+source.val.2) = none)
    (fresh : LeftTrack input (y+target.val.2) []) :
    ∃ output actions, Runs (copyLeft source target different rewindPort) input (output,true) actions ∧
      output.pos = (0,y) ∧ LeftTrack output (y+target.val.2) digits ∧
      ∀ u v, v ≠ y+target.val.2 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨start, front, moved, startInk, startPos⟩ := walkBy_runs west 2 input
  have first : start.pos = (-2,y) := by simp [startPos, cursor, shift]
  have sourceAddr (i : Nat) : shift (along start.pos west i) source.val =
      (-2-(i : Int),y+source.val.2) := by simp [along, shift, first, sourceX, Int.sub_eq_add_neg]
  have targetAddr (i : Nat) : shift (along start.pos west i) target.val =
      (-2-(i : Int),y+target.val.2) := by simp [along, shift, first, targetX, Int.sub_eq_add_neg]
  obtain ⟨last, copyActions, copied, lastPos, stored, copiedFrame⟩ :=
    transferRow_runs source target different west rfl differentRows id start digits
      (fun i => by rw [sourceAddr,startInk]; exact row i)
      (fun i _ => by rw [targetAddr,startInk]; exact fresh i)
  have kept (u v : Int) (off : v ≠ y+target.val.2 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int)) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    change last.ink _ = _
    apply Eq.trans (copiedFrame (u,v) _) (congrFun startInk (u,v))
    intro i inside hit
    rw [targetAddr] at hit
    have ⟨hu,hv⟩ := Prod.mk.inj hit
    omega
  have away : y+rewindPort.val.2 ≠ y+target.val.2 := by rw [rewindY]; omega
  have sourceKept : LeftTrack last (y+rewindPort.val.2) digits := by
    intro i
    rw [kept _ _ (.inl away), rewindY]
    exact row i
  have edgeKept : InkDecimal.read last (-1) (y+rewindPort.val.2) = none := by
    rw [kept _ _ (.inr (.inl (by decide))), rewindY]
    exact edge
  obtain ⟨output, back, returned, finalInk, finalPos⟩ :=
    rewindLeft_runs rewindPort rewindX last y digits
      (by simp [lastPos, along, first, shift, Int.sub_eq_add_neg]) sourceKept edgeKept
  obtain ⟨actions, ran⟩ := runs_then ⟨front,moved⟩ (runs_then ⟨copyActions,copied⟩ ⟨back,returned⟩)
  refine ⟨output, actions, ran, finalPos, ?_, ?_⟩
  · intro i
    change output.ink _ = _
    rw [finalInk]
    by_cases inside : i < digits.length
    · have written := stored i inside
      rw [targetAddr] at written
      exact written
    · change InkDecimal.read last _ _ = _
      have absent : digits[i]? = none := List.getElem?_eq_none (by omega)
      rw [kept _ _ (.inr (.inr (by omega))), fresh i, absent]
      rfl
  · intro u v off
    simpa [InkDecimal.read, finalInk] using kept u v off


/-- Carry the original dividend down a marked sequence of bands. The copy in the
left margin does not interfere with either rail or old factor marks. -/
theorem sendDividend_runs (input : Board limits) (top : Int) (steps : Nat) (digits : List Digit)
    (cursor : input.pos = (0,top-4))
    (original : LeftTrack input (top-2) digits)
    (rungs : ∀ i : Nat, 0 < i → i ≤ steps → (InkDecimal.read input 0 (top-7*(i : Int))).isSome = true)
    (haltBlank : InkDecimal.read input 0 (top-7*((steps+1 : Nat) : Int)) = none)
    (freeRows : ∀ i : Nat, 0 < i → i ≤ steps → LeftTrack input (top-7*(i : Int)-2) [])
    (freeEdge : ∀ i : Nat, i ≤ steps → InkDecimal.read input (-1) (top-7*(i : Int)-2) = none) :
    ∃ output actions, Runs sendDividend input (output,true) actions ∧
      output.pos = (0,top-7*(steps : Int)-4) ∧
      LeftTrack output (top-7*(steps : Int)-2) digits ∧
      ∀ u v, (∀ j ≤ steps, 0 < j → u ≤ -2 → v ≠ top-7*(j : Int)-2) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let level (i : Nat) := top-7*(i : Int)
  let body : Code limits := seq [
    .move south .stop,
    copyLeft (offset 0 3) (offset 0 (-4)) (by decide) (offset 1 3),
    walkBy south 6
  ]
  let sensor : Sensor limits := .occupied nextRail
  let invariant (i : Nat) (board : Board limits) :=
    board.pos = (0,level i-4) ∧ LeftTrack board (level i-2) digits ∧
    ∀ u v, (∀ j ≤ i, 0 < j → u ≤ -2 → v ≠ level j-2) →
      InkDecimal.read board u v = InkDecimal.read input u v
  have next (i : Nat) : level (i+1) = level i-7 := by dsimp [level]; omega
  have step (i : Nat) (before : i < steps) (board : Board limits) (ready : invariant i board) :
      sees board sensor = true ∧
        ∃ out actions, Runs body board (out,true) actions ∧ invariant (i+1) out := by
    have nextLevel := next i
    have active : sees board sensor = true := by
      change (InkDecimal.read board _ _).isSome = true
      rw [ready.1]
      change (InkDecimal.read board 0 (level i-4+(-3))).isSome = true
      rw [show level i-4+(-3)=level (i+1) by omega,
        ready.2.2 _ _ (fun j hj pos atLeft => by omega)]
      exact rungs (i+1) (by omega) (by omega)
    obtain ⟨atCopy, one, moved, ink, atPos⟩ := walkBy_runs south 1 board
    have copyCursor : atCopy.pos = (0,level i-5) := by simp [atPos, ready.1, shift, Int.sub_eq_add_neg, Int.add_assoc]
    have stepSource : LeftTrack atCopy (level i-5+(offset 0 3).val.2) digits := by
      intro j
      change InkDecimal.read atCopy _ (level i-5+3) = _
      simpa [InkDecimal.read, ink, show level i-5+3=level i-2 by omega] using ready.2.1 j
    have stepEdge : InkDecimal.read atCopy (-1) (level i-5+(offset 0 3).val.2) = none := by
      change atCopy.ink (-1,level i-5+3) = _
      rw [show level i-5+3=level i-2 by omega, ink]
      change InkDecimal.read board _ _ = _
      rw [ready.2.2 _ _ (fun j hj pos atLeft => by omega)]
      exact freeEdge i (by omega)
    have stepBlank : LeftTrack atCopy (level i-5+(offset 0 (-4)).val.2) [] := by
      intro j
      change atCopy.ink (-2-(j : Int),level i-5+(-4)) = _
      rw [ink, show level i-5+(-4)=level (i+1)-2 by omega]
      change InkDecimal.read board _ _ = _
      rw [ready.2.2 _ _ (by
        intro k hk _ _ hit
        dsimp [level] at hit
        simp at hit
        omega)]
      exact freeRows (i+1) (by omega) (by omega) j
    obtain ⟨afterCopy, acts, copied, afterPos, copiedRow, frame⟩ :=
      copyLeft_runs atCopy (level i-5) digits (offset 0 3) (offset 0 (-4)) (offset 1 3)
        (by decide) rfl rfl rfl rfl (by decide) copyCursor stepSource stepEdge stepBlank
    obtain ⟨out, rest, walked, finalInk, finalPos⟩ := walkBy_runs south 6 afterCopy
    obtain ⟨actions, ran⟩ := runs_then ⟨one,moved⟩ (runs_then ⟨acts,copied⟩ ⟨rest,walked⟩)
    have landing : level i-5+(-4) = level (i+1)-2 := by omega
    refine ⟨active, out, actions, ran, ?_, ?_, ?_⟩
    · simp [finalPos, afterPos, shift, show level i-5+(-6)=level (i+1)-4 by omega]
    · intro j
      simpa [InkDecimal.read, finalInk, landing] using copiedRow j
    · intro u v outside
      have displaced : v ≠ level i-5+(offset 0 (-4)).val.2 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int) := by
        change v ≠ level i-5+(-4) ∨ -2 < u ∨ u ≤ -2-(digits.length : Int)
        by_cases left : u ≤ -2
        · exact .inl (landing ▸ outside (i+1) (by omega) (by omega) left)
        · exact .inr (.inl (by omega))
      have same := frame u v displaced
      change out.ink _ = _
      rw [finalInk]
      change InkDecimal.read afterCopy _ _ = _
      rw [same]
      change atCopy.ink _ = _
      rw [ink]
      exact ready.2.2 u v (fun j old => outside j (by omega))
  have halt (board : Board limits) (ready : invariant steps board) : sees board sensor = false := by
    have nextLevel := next steps
    change (InkDecimal.read board _ _).isSome = false
    rw [ready.1]
    change (InkDecimal.read board 0 (level steps-4+(-3))).isSome = false
    rw [show level steps-4+(-3)=level (steps+1) by omega,
      ready.2.2 _ _ (fun j hj pos atLeft => by omega), haltBlank]
    rfl
  exact sweep_runs sensor body invariant steps step halt input
    ⟨by simpa [level] using cursor, by simpa [level] using original, fun _ _ _ => rfl⟩


private theorem copyRightLane_runs (input : Board limits) (y : Int) (digits : List Digit)
    (source target : Offset limits) (different : target ≠ source) (sourceX : source.val.1 = 0)
    (targetX : target.val.1 = 0) (distinctRows : source.val.2 ≠ target.val.2)
    (transform : Digit → Digit)
    (cursor : input.pos = (0,y))
    (row : ∀ i : Nat, InkDecimal.read input i (y+source.val.2) = digits[i]?.map digitGlyph)
    (westBlank : InkDecimal.read input (-1) (y+source.val.2) = none)
    (fresh : ∀ i : Nat, InkDecimal.read input i (y+target.val.2) = none) :
    ∃ output actions, Runs (copyRightRow source target different transform) input (output,true) actions ∧
      output.pos = (0,y) ∧
      (∀ i : Nat, InkDecimal.read output i (y+target.val.2) = (digits.map transform)[i]?.map digitGlyph) ∧
      ∀ u v, v ≠ y+target.val.2 ∨ u < 0 ∨ (digits.length : Int) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  have address (port : Offset limits) (aligned : port.val.1 = 0) (i : Nat) :
      shift (along input.pos east i) port.val = ((i : Int),y+port.val.2) := by
    simp [cursor, along, shift, aligned]
  obtain ⟨last, front, copied, lastPos, wrote, frame⟩ :=
    transferRow_runs source target different east rfl distinctRows transform input digits
      (fun i => by rw [address source sourceX]; exact row i)
      (fun i _ => by rw [address target targetX]; exact fresh i)
  have preserved (u v : Int) (away : v ≠ y+target.val.2 ∨ u < 0 ∨ (digits.length : Int) ≤ u) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    apply frame
    intro i hi hit
    rw [address target targetX] at hit
    have ⟨hu,hv⟩ := Prod.mk.inj hit
    omega
  let sensor : Sensor limits :=
    .occupied (offset (-1) source.val.2 (by exact ⟨by decide, source.property.2⟩))
  have scans (i : Nat) (inside : i ≤ digits.length) :
      sees { last with pos := along last.pos west i } sensor = decide (i < digits.length) := by
    have col : along last.pos west i = ((digits.length : Int)-(i : Int),y) := by
      simp [lastPos, cursor, along, shift, Int.sub_eq_add_neg]
    change (InkDecimal.read last _ _).isSome = _
    rw [col]
    change (InkDecimal.read last ((digits.length : Int)-(i : Int)+(-1)) (y+source.val.2)).isSome = _
    rw [preserved _ _ (Or.inl (by omega))]
    by_cases within : i < digits.length
    · let j := digits.length-(i+1)
      have atJ : (digits.length : Int)-(i : Int)+(-1) = j := by dsimp [j]; omega
      rw [atJ, row j]
      simp [within, List.getElem?_eq_getElem (show j < digits.length by dsimp [j]; omega)]
    · rw [show (digits.length : Int)-(i : Int)+(-1) = -1 by omega, westBlank]
      simp [within]
  obtain ⟨output, back, rewound, finalInk, atHead⟩ := scan_runs sensor west last digits.length scans
  obtain ⟨actions, ran⟩ := runs_then ⟨front,copied⟩ ⟨back,rewound⟩
  refine ⟨output, actions, ran, ?_, ?_, ?_⟩
  · simp [atHead, lastPos, cursor, along, shift]
    omega
  · intro i
    change output.ink _ = _
    rw [finalInk]
    by_cases inside : i < digits.length
    · have h := wrote i inside
      rw [address target targetX] at h
      simpa [List.getElem?_map, Option.map_map] using h
    · change InkDecimal.read last _ _ = _
      have none : (digits.map transform)[i]? = Option.none := List.getElem?_eq_none (by simp; omega)
      rw [preserved _ _ (Or.inr (Or.inr (by omega))), fresh i, none]
      rfl
  · intro u v away
    simpa [InkDecimal.read, finalInk] using preserved u v away


/-- Follow the division rungs back to its input and copy the original dividend
into the left margin ready for the southbound relay. -/
theorem restoreInput_runs (input : Board limits) (top bottom : Int) (width : Nat) (digits : List Digit)
    (positive : 0 < width) (cursor : input.pos = (0,bottom))
    (path : Rungs input width bottom top) (above : InkDecimal.read input 0 (top+7) = none)
    (original : LeftTrack input top digits) (boundary : InkDecimal.read input (-1) top = none)
    (spare : LeftTrack input (top-2) []) :
    ∃ output actions, Runs restoreInput input (output,true) actions ∧
      output.pos = (0,top-4) ∧ LeftTrack output (top-2) digits ∧
      ∀ u v, v ≠ top-2 ∨ -2 < u ∨ u ≤ -2-(digits.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨steps, relation, rungs⟩ := path
  obtain ⟨first, front, moved, firstInk, firstPos⟩ := walkBy_runs north 3 input
  let sensor : Sensor limits := .occupied (offset 0 4)
  let invariant (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = (0, bottom+3+7*(i : Int))
  have advance (i : Nat) (within : i < steps) (board : Board limits) (ready : invariant i board) :
      sees board sensor = true ∧
      ∃ out actions, Runs (walkBy north 7) board (out,true) actions ∧ invariant (i+1) out := by
    let j := steps-(i+1)
    have index : bottom+3+7*(i : Int)+4 = top-7*(j : Int) := by dsimp [j]; omega
    have visible : sees board sensor = true := by
      change (board.ink (shift board.pos (0,4))).isSome = true
      rw [ready.1, ready.2]
      change (input.ink (0,bottom+3+7*(i : Int)+4)).isSome = true
      rw [index]
      exact rungs j (by dsimp [j]; omega) 0 positive
    obtain ⟨out, acts, walked, ink, here⟩ := walkBy_runs north 7 board
    refine ⟨visible, out, acts, walked, ink.trans ready.1, ?_⟩
    simp [here, ready.2, shift]
    omega
  have halt (board : Board limits) (ready : invariant steps board) : sees board sensor = false := by
    change (board.ink (shift board.pos (0,4))).isSome = false
    rw [ready.1, ready.2]
    change (input.ink (0,bottom+3+7*(steps : Int)+4)).isSome = false
    rw [show bottom+3+7*(steps : Int)+4=top+7 by omega]
    simp [show input.ink (0,top+7) = none from above]
  obtain ⟨start, way, ascended, startInk, startPos⟩ :=
    sweep_runs sensor (walkBy north 7) invariant steps advance halt first
      ⟨firstInk, by simp [firstPos, cursor, shift]⟩
  obtain ⟨atCopy, movedDown, readyCopy, posInk, atCopyPos⟩ := walkBy_runs south 6 start
  have copyCursor : atCopy.pos = (0,top-3) := by simp [atCopyPos, startPos, shift]; omega
  have ink := posInk.trans startInk
  obtain ⟨relayed, copyActions, copied, head, track, frame⟩ :=
    copyLeft_runs atCopy (top-3) digits (offset 0 3) (offset 0 1) (offset 1 3)
      (by decide) rfl rfl rfl rfl (by decide) copyCursor
      (fun i => by simpa [InkDecimal.read, ink, show top-3+3=top by omega] using original i)
      (by simpa [InkDecimal.read, ink, show top-3+3=top by omega] using boundary)
      (fun i => by simpa [InkDecimal.read, ink, show top-3+1=top-2 by omega] using spare i)
  obtain ⟨output, back, returned, outputInk, outputPos⟩ := walkBy_runs south 1 relayed
  obtain ⟨actions, ran⟩ := runs_then ⟨front,moved⟩ (runs_then ⟨way,ascended⟩
    (runs_then ⟨movedDown,readyCopy⟩ (runs_then ⟨copyActions,copied⟩ ⟨back,returned⟩)))
  have address : top-3+(offset 0 1).val.2 = top-2 := by change top-3+1=top-2; omega
  refine ⟨output, actions, ran, ?_, ?_, ?_⟩
  · simp [outputPos, head, shift]
    omega
  · intro i
    simpa [address, InkDecimal.read, outputInk] using track i
  · intro u v away
    have copiedCell := frame u v (by rw [address]; exact away)
    simpa [InkDecimal.read, outputInk, ink] using copiedCell


/-- Carry the same trial digits through the right lane of the comparison bands.
The worksheet's recorded factor rows are preserved. -/
theorem sendTrial_runs (input : Board limits) (top : Int) (steps : Nat) (digits : List Digit)
    (cursor : input.pos = (0,top-4))
    (original : ∀ i : Nat, InkDecimal.read input i (top-2) = digits[i]?.map digitGlyph)
    (edge : InkDecimal.read input (-1) (top-2) = none)
    (rungs : ∀ i : Nat, 0 < i → i ≤ steps → (InkDecimal.read input 0 (top-7*(i : Int))).isSome = true)
    (haltBlank : InkDecimal.read input 0 (top-7*((steps+1 : Nat) : Int)) = none)
    (freeRows : ∀ i : Nat, i ≤ steps → ∀ j : Nat, InkDecimal.read input j (top-7*(i : Int)-3) = none)
    (freeEdge : ∀ i : Nat, i ≤ steps → InkDecimal.read input (-1) (top-7*(i : Int)-3) = none) :
    ∃ output actions, Runs sendTrial input (output,true) actions ∧ output.pos = (0,top-7*(steps : Int)-4) ∧
      (∀ i : Nat, InkDecimal.read output i (top-7*(steps : Int)-3) = digits[i]?.map digitGlyph) ∧
      ∀ u v, (∀ j ≤ steps, 0 ≤ u → v ≠ top-7*(j : Int)-3) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let level (i : Nat) := top-7*(i : Int)
  let body : Code limits := seq [walkBy south 2, copyRightRow (offset 0 3) (offset 0 (-4)) (by decide), walkBy south 5]
  let sensor : Sensor limits := .occupied nextRail
  let invariant (i : Nat) (board : Board limits) :=
    board.pos = (0,level i-4) ∧
    (∀ j : Nat, InkDecimal.read board j (level i-3) = digits[j]?.map digitGlyph) ∧
    ∀ u v, (∀ j ≤ i, 0 ≤ u → v ≠ level j-3) → InkDecimal.read board u v = InkDecimal.read input u v
  have next (i : Nat) : level (i+1) = level i-7 := by dsimp [level]; omega
  have firstSource : (top-4)+(offset 0 2).val.2 = top-2 := by change top-4+2=top-2; omega
  have firstTarget : (top-4)+(offset 0 1).val.2 = top-3 := by change top-4+1=top-3; omega
  obtain ⟨initial, front, copied, initialPos, initialRow, initialFrame⟩ :=
    copyRightLane_runs input (top-4) digits (offset 0 2) (offset 0 1) (by decide) rfl rfl (by decide) id cursor
      (by simpa [firstSource] using original) (by simpa [firstSource] using edge)
      (by simpa [firstTarget] using freeRows 0 (by omega))
  have initialized : invariant 0 initial := by
    refine ⟨by simpa [level] using initialPos, ?_, ?_⟩
    · simpa [level, firstTarget] using initialRow
    · intro u v away
      have off : v ≠ top-3 ∨ u < 0 ∨ (digits.length : Int) ≤ u := by
        by_cases left : 0 ≤ u
        · exact .inl (by simpa [level] using away 0 (by omega) left)
        · exact .inr (.inl (by omega))
      exact initialFrame _ _ (by rw [firstTarget]; exact off)
  have step (i : Nat) (before : i < steps) (board : Board limits) (ready : invariant i board) :
      sees board sensor = true ∧
        ∃ out actions, Runs body board (out,true) actions ∧ invariant (i+1) out := by
    have nextLevel := next i
    have seen : sees board sensor = true := by
      change (InkDecimal.read board _ _).isSome = _
      rw [ready.1]
      change (InkDecimal.read board 0 (level i-4+(-3))).isSome = _
      rw [show level i-4+(-3)=level (i+1) by omega, ready.2.2 _ _ (by
        intro j _ _ equal
        dsimp [level] at equal
        omega)]
      exact rungs (i+1) (by omega) (by omega)
    obtain ⟨atCopy, moveActions, walked, copyInk, copyPos⟩ := walkBy_runs south 2 board
    have atStart : atCopy.pos = (0,level i-6) := by simp [copyPos, ready.1, shift, Int.sub_eq_add_neg, Int.add_assoc]
    have sourceY : level i-6+(offset 0 3).val.2 = level i-3 := by change level i-6+3=level i-3; omega
    have targetY : level i-6+(offset 0 (-4)).val.2 = level (i+1)-3 := by
      change level i-6+(-4)=level (i+1)-3
      omega
    obtain ⟨written, copiedActions, copied, returned, writtenRow, frame⟩ :=
      copyRightLane_runs atCopy (level i-6) digits (offset 0 3) (offset 0 (-4))
        (by decide) rfl rfl (by decide) id atStart
        (fun j => by simpa [sourceY, InkDecimal.read, copyInk] using ready.2.1 j)
        (by
          rw [sourceY]
          change atCopy.ink (-1,level i-3) = _
          rw [copyInk]
          change InkDecimal.read board _ _ = _
          rw [ready.2.2 _ _ (fun j hj notLeft => by omega)]
          exact freeEdge i (by omega))
        (fun j => by
          rw [targetY]
          change atCopy.ink _ = _
          rw [copyInk]
          change InkDecimal.read board _ _ = _
          rw [ready.2.2 _ _ (by
            intro k hk notLeft hits
            dsimp [level] at hits
            omega)]
          exact freeRows (i+1) (by omega) j)
    obtain ⟨out, back, nextBand, outInk, outPos⟩ := walkBy_runs south 5 written
    obtain ⟨actions, all⟩ := runs_then ⟨moveActions,walked⟩ (runs_then ⟨copiedActions,copied⟩ ⟨back,nextBand⟩)
    refine ⟨seen, out, actions, all, ?_, ?_, ?_⟩
    · simp [outPos, returned, shift, show level i-6+(-5)=level (i+1)-4 by omega]
    · intro j
      simpa [InkDecimal.read, outInk, targetY] using writtenRow j
    · intro u v away
      have off : v ≠ level i-6+(offset 0 (-4)).val.2 ∨ u < 0 ∨ (digits.length : Int) ≤ u := by
        rw [targetY]
        by_cases left : 0 ≤ u
        · exact .inl (away (i+1) (by omega) left)
        · exact .inr (.inl (by omega))
      change out.ink _ = _
      rw [outInk]
      change InkDecimal.read written _ _ = _
      rw [frame _ _ off]
      change atCopy.ink _ = _
      rw [copyInk]
      exact ready.2.2 _ _ (fun j prev => away j (by omega))
  have stop (board : Board limits) (ready : invariant steps board) : sees board sensor = false := by
    change (InkDecimal.read board _ _).isSome = false
    rw [ready.1]
    change (InkDecimal.read board 0 (level steps-4+(-3))).isSome = false
    rw [show level steps-4+(-3)=level (steps+1) by rw [next]; omega,
      ready.2.2 _ _ (by intro j _ _ hit; dsimp [level] at hit; omega), haltBlank]
    rfl
  obtain ⟨output, rest, carried, finalPos, finalRow, finalFrame⟩ :=
    sweep_runs sensor body invariant steps step stop initial initialized
  obtain ⟨actions, ran⟩ := runs_then ⟨front,copied⟩ ⟨rest,carried⟩
  exact ⟨output, actions, ran, finalPos, finalRow, finalFrame⟩


/-- An increment adds one when the padded trial leaves room for it. -/
theorem incrementDigits_noOverflow (digits : List Digit)
    (fits : digitValue digits+1 < 10^digits.length) :
    (incrementDigits 1 digits).2 = 0 ∧ digitValue (incrementDigits 1 digits).1 = digitValue digits+1 := by
  have equation := incrementDigits_value 1 digits
  have one : (1 : Carry).val = 1 := rfl
  rw [one] at equation
  have limits : (incrementDigits 1 digits).2.val < 2 := (incrementDigits 1 digits).2.isLt
  have noCarry : (incrementDigits 1 digits).2.val = 0 := by
    by_cases zero : (incrementDigits 1 digits).2.val = 0
    · exact zero
    · have carried : (incrementDigits 1 digits).2.val = 1 := by omega
      rw [carried, Nat.mul_one] at equation
      omega
  exact ⟨Fin.ext noCarry, by simpa [noCarry] using equation⟩

@[simp] theorem incrementDigits_length (carry : Carry) (digits : List Digit) :
    (incrementDigits carry digits).1.length = digits.length := by
  induction digits generalizing carry with
  | nil => rfl
  | cons digit tail ih =>
    change (incrementDigits (addingCarry carry digit) tail).1.length + 1 = tail.length + 1
    rw [ih]

private theorem layoutTrial_runs (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y-4))
    (source : InkGcd.DigitRow input 0 (y-3) digits)
    (blank : ∀ u v, v < y-3 → InkDecimal.read input u v = none) :
    ∃ output actions, Runs layoutTrial input (output,true) actions ∧ output.pos = (0,y-20) ∧
      InkGcd.DigitRow output 0 (y-24) (incrementDigits 1 digits).1 ∧
      InkGcd.DigitRow output 0 (y-22) ((incrementDigits 1 digits).1.map (fun _ => 0)) ∧
      (∀ u v, v ≤ y-18 → v ≠ y-24 → v ≠ y-22 → InkDecimal.read output u v = none) ∧
      InkDecimal.read output 0 (y-15) = none ∧
      (∀ u v, u < 0 ∨ y-3 ≤ v → InkDecimal.read output u v = InkDecimal.read input u v) := by
  let incremented := (incrementDigits 1 digits).1
  obtain ⟨step, first, moved, firstInk, firstPos⟩ := walkBy_runs south 1 input
  have atIncrement : step.pos = (0,y-5) := by simp [firstPos, cursor, shift, Int.sub_eq_add_neg, Int.add_assoc]
  have stepSource : InkGcd.DigitRow step 0 (y-5+2) digits := by
    rw [show y-5+2=y-3 by omega]
    exact source.congr (fun u => congrFun firstInk (u,y-3))
  obtain ⟨inc, incActions, incRan, incPos, incRow, _, incFrame⟩ :=
    incrementTrial_runs step (y-5) digits atIncrement stepSource
      (fun u _ => by simpa [InkDecimal.read, firstInk] using blank u (y-5-4) (by omega))
      (fun u _ => by simpa [InkDecimal.read, firstInk] using blank u (y-5+1) (by omega))
  have incKept (u v : Int) (away : v ≠ y-5+1 ∧ v ≠ y-5-4) :
      InkDecimal.read inc u v = InkDecimal.read input u v := by
    rw [incFrame _ _ (.inr away)]
    simp [InkDecimal.read, firstInk]
  obtain ⟨atCarry, carryActs, lowered, carryInk, carryPos⟩ := walkBy_runs south 7 inc
  have carryHere : atCarry.pos = (0,y-12) := by simp [carryPos, incPos, shift, Int.sub_eq_add_neg, Int.add_assoc]
  have currentRow : ∀ i : Nat, InkDecimal.read atCarry i (y-12+(offset 0 3).val.2) = incremented[i]?.map digitGlyph := by
    intro i
    simpa [InkDecimal.read, carryInk, show y-12+3=y-5-4 by omega] using incRow i
  have currentEdge : InkDecimal.read atCarry (-1) (y-12+(offset 0 3).val.2) = none := by
    change atCarry.ink (-1,y-12+3) = _
    rw [carryInk]
    change InkDecimal.read inc (-1) (y-12+3) = _
    rw [incFrame _ _ (.inl (by decide))]
    simpa [InkDecimal.read, firstInk] using blank (-1) (y-12+3) (by omega)
  have carryTarget : ∀ i : Nat, InkDecimal.read atCarry i (y-12+(offset 0 (-4)).val.2) = none := by
    intro i
    change atCarry.ink _ = _
    rw [carryInk]
    change InkDecimal.read inc _ (y-12+(-4)) = _
    rw [incKept _ _ (by omega)]
    exact blank _ _ (by omega)
  obtain ⟨carried, relayActs, relayRan, relayPos, relayRow, relayFrame⟩ :=
    copyRightLane_runs atCarry (y-12) incremented (offset 0 3) (offset 0 (-4))
      (by decide) rfl rfl (by decide) id carryHere currentRow currentEdge carryTarget
  obtain ⟨atLoad, loadActs, loaded, loadInk, loadPos⟩ := walkBy_runs south 8 carried
  have loadHere : atLoad.pos = (0,y-20) := by simp [loadPos, relayPos, shift, Int.sub_eq_add_neg, Int.add_assoc]
  have relayAddr : y-12+(offset 0 (-4)).val.2 = y-16 := by change y-12+(-4)=y-16; omega
  have loadAddr : y-20+(offset 0 4).val.2 = y-16 := by change y-20+4=y-16; omega
  have loadRow : ∀ i : Nat, InkDecimal.read atLoad i (y-16) = incremented[i]?.map digitGlyph := by
    intro i
    simpa [InkDecimal.read, loadInk, relayAddr] using relayRow i
  have offRelay (u v : Int) (other : v ≠ y-16 ∨ u < 0) :
      InkDecimal.read atLoad u v = InkDecimal.read inc u v := by
    change atLoad.ink _ = _
    rw [loadInk]
    change InkDecimal.read carried _ _ = _
    rw [relayFrame _ _ (by rw [relayAddr]; omega)]
    simp [InkDecimal.read, carryInk]
  have loadEdge : InkDecimal.read atLoad (-1) (y-16) = none := by
    rw [offRelay _ _ (.inr (by decide)), incKept _ _ (by omega)]
    exact blank _ _ (by omega)
  have clearance (u v : Int) (below : v ≤ y-18) : InkDecimal.read atLoad u v = none := by
    rw [offRelay _ _ (.inl (by omega)), incKept _ _ (by omega)]
    exact blank _ _ (by omega)
  have divAddr : y-20+(offset 0 (-4)).val.2 = y-24 := by change y-20+(-4)=y-24; omega
  obtain ⟨withDiv, divActs, divRan, divPos, divRow, divFrame⟩ :=
    copyRightLane_runs atLoad (y-20) incremented (offset 0 4) (offset 0 (-4))
      (by decide) rfl rfl (by decide) id loadHere
      (by simpa [loadAddr] using loadRow) (by simpa [loadAddr] using loadEdge)
      (fun i => by rw [divAddr]; exact clearance _ _ (by omega))
  have divKeeps (u v : Int) (off : v ≠ y-24 ∨ u < 0) :
      InkDecimal.read withDiv u v = InkDecimal.read atLoad u v :=
    divFrame _ _ (by rw [divAddr]; omega)
  have remAddr : y-20+(offset 0 (-2)).val.2 = y-22 := by change y-20+(-2)=y-22; omega
  obtain ⟨output, remActs, remRan, pos, remRow, remFrame⟩ :=
    copyRightLane_runs withDiv (y-20) incremented (offset 0 4) (offset 0 (-2))
      (by decide) rfl rfl (by decide) (fun _ => 0) divPos
      (fun i => by rw [loadAddr, divKeeps _ _ (.inl (by omega))]; exact loadRow i)
      (by rw [loadAddr, divKeeps _ _ (.inl (by omega))]; exact loadEdge)
      (fun i => by rw [remAddr, divKeeps _ _ (.inl (by omega))]; exact clearance _ _ (by omega))
  obtain ⟨actions, ran⟩ := runs_then ⟨first,moved⟩
    (runs_then ⟨incActions,incRan⟩ (runs_then ⟨carryActs,lowered⟩ (runs_then ⟨relayActs,relayRan⟩
      (runs_then ⟨loadActs,loaded⟩ (runs_then ⟨divActs,divRan⟩ ⟨remActs,remRan⟩)))))
  have remKeeps (u v : Int) (off : v ≠ y-22 ∨ u < 0) :
      InkDecimal.read output u v = InkDecimal.read withDiv u v :=
    remFrame _ _ (by rw [remAddr]; omega)
  refine ⟨output, actions, ran, pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    change InkDecimal.read output u (y-24) = _
    rw [remKeeps _ _ (.inl (by omega))]
    by_cases nonnegative : 0 ≤ u
    · rw [ite_eq_left nonnegative]
      let i := u.toNat
      have atI : u = (i : Int) := by dsimp [i]; omega
      have digit := divRow i
      rw [divAddr, ← atI] at digit
      simpa [Int.sub_zero] using digit
    · rw [ite_eq_right nonnegative, divKeeps _ _ (.inr (by omega))]
      exact clearance _ _ (by omega)
  · intro u
    change InkDecimal.read output u (y-22) = _
    by_cases nonnegative : 0 ≤ u
    · rw [ite_eq_left nonnegative]
      let i := u.toNat
      have atI : u = (i : Int) := by dsimp [i]; omega
      have digit := remRow i
      rw [remAddr, ← atI] at digit
      simpa [Int.sub_zero] using digit
    · rw [ite_eq_right nonnegative, remKeeps _ _ (.inr (by omega)), divKeeps _ _ (.inl (by omega))]
      exact clearance _ _ (by omega)
  · intro u v lower offDiv offRem
    rw [remKeeps _ _ (.inl offRem), divKeeps _ _ (.inl offDiv)]
    exact clearance _ _ lower
  · rw [remKeeps _ _ (.inl (by omega)), divKeeps _ _ (.inl (by omega)),
      offRelay _ _ (.inl (by omega)), incKept _ _ (by omega)]
    exact blank _ _ (by omega)
  · intro u v away
    rw [remKeeps _ _ (by omega), divKeeps _ _ (by omega), offRelay _ _ (by omega),
      incFrame _ _ (by omega)]
    simp [InkDecimal.read, firstInk]


private theorem layoutDividend_runs (input : Board limits) (y : Int) (digits : List Digit)
    (cursor : input.pos = (0,y-20))
    (source : LeftTrack input (y-2) digits)
    (blank : ∀ u v, (v = y-8 ∨ v = y-14 ∨ v = y-22) → u ≤ -2 → InkDecimal.read input u v = none)
    (boundary : ∀ v, v = y-2 ∨ v = y-8 ∨ v = y-14 → InkDecimal.read input (-1) v = none) :
    ∃ output actions, Runs layoutDividend input (output,true) actions ∧ output.pos = (0,y-22) ∧
      LeftTrack output (y-22) digits ∧
      ∀ u v, -2 < u ∨ (v ≠ y-8 ∧ v ≠ y-14 ∧ v ≠ y-22) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨first, front, moved, firstInk, firstPos⟩ := walkBy_runs north 14 input
  have here : first.pos = (0,y-6) := by simp [firstPos, cursor, shift]; omega
  have addr₁ : y-6+(offset 0 4).val.2 = y-2 := by change y-6+4 = y-2; omega
  have addr₂ : y-6+(offset 0 (-2)).val.2 = y-8 := by change y-6+(-2) = y-8; omega
  obtain ⟨firstCopy, copy₁, ran₁, movedPos₁, firstRow, frame₁⟩ :=
    copyLeft_runs first (y-6) digits (offset 0 4) (offset 0 (-2)) (offset 1 4) (by decide)
      rfl rfl rfl rfl (by decide) here
      (fun i => by simpa [InkDecimal.read, firstInk, addr₁] using source i)
      (by simpa [InkDecimal.read, firstInk, addr₁] using boundary (y-2) (.inl rfl))
      (fun i => by simpa [InkDecimal.read, firstInk, addr₂] using blank (-2-(i : Int)) (y-8) (.inl rfl) (by omega))
  have kept₁ (u v : Int) (off : -2 < u ∨ v ≠ y-8) :
      InkDecimal.read firstCopy u v = InkDecimal.read input u v := by
    rw [frame₁ _ _ (by rw [addr₂]; omega)]
    simp [InkDecimal.read, firstInk]
  obtain ⟨second, travel₁, down₁, secondInk, secondPos⟩ := walkBy_runs south 6 firstCopy
  have secondHere : second.pos = (0,y-12) := by simp [secondPos, movedPos₁, shift]; omega
  have addr₃ : y-12+(offset 0 4).val.2 = y-8 := by change y-12+4=y-8; omega
  have addr₄ : y-12+(offset 0 (-2)).val.2 = y-14 := by change y-12+(-2)=y-14; omega
  obtain ⟨secondCopy, copy₂, ran₂, movedPos₂, secondRow, frame₂⟩ :=
    copyLeft_runs second (y-12) digits (offset 0 4) (offset 0 (-2)) (offset 1 4) (by decide)
      rfl rfl rfl rfl (by decide) secondHere
      (fun i => by simpa [InkDecimal.read, secondInk, addr₃, addr₂] using firstRow i)
      (by rw [addr₃]; change second.ink _ = _; rw [secondInk]; exact
          (kept₁ _ _ (.inl (by decide))).trans (boundary (y-8) (.inr (.inl rfl))))
      (fun i => by
        rw [addr₄]
        change second.ink _ = _
        rw [secondInk]
        exact (kept₁ _ _ (.inr (by omega))).trans (blank _ _ (.inr (.inl rfl)) (by omega)))
  have kept₂ (u v : Int) (off : -2 < u ∨ (v ≠ y-8 ∧ v ≠ y-14)) :
      InkDecimal.read secondCopy u v = InkDecimal.read input u v := by
    rw [frame₂ _ _ (by rw [addr₄]; omega)]
    change second.ink _ = _
    rw [secondInk]
    exact kept₁ _ _ (by omega)
  obtain ⟨third, travel₂, down₂, thirdInk, thirdPos⟩ := walkBy_runs south 6 secondCopy
  have thirdHere : third.pos = (0,y-18) := by simp [thirdPos, movedPos₂, shift]; omega
  have addr₅ : y-18+(offset 0 4).val.2 = y-14 := by change y-18+4=y-14; omega
  have addr₆ : y-18+(offset 0 (-4)).val.2 = y-22 := by change y-18+(-4)=y-22; omega
  obtain ⟨thirdCopy, copy₃, ran₃, movedPos₃, thirdRow, frame₃⟩ :=
    copyLeft_runs third (y-18) digits (offset 0 4) (offset 0 (-4)) (offset 1 4) (by decide)
      rfl rfl rfl rfl (by decide) thirdHere
      (fun i => by simpa [InkDecimal.read, thirdInk, addr₅, addr₄] using secondRow i)
      (by rw [addr₅]; change third.ink _ = _; rw [thirdInk]; exact
          (kept₂ _ _ (.inl (by decide))).trans (boundary (y-14) (.inr (.inr rfl))))
      (fun i => by
        rw [addr₆]
        change third.ink _ = _
        rw [thirdInk]
        exact (kept₂ _ _ (.inr (by omega))).trans (blank _ _ (.inr (.inr rfl)) (by omega)))
  obtain ⟨output, travel₃, down₃, ink, point⟩ := walkBy_runs south 4 thirdCopy
  obtain ⟨actions, ran⟩ := runs_then ⟨front,moved⟩ (runs_then ⟨copy₁,ran₁⟩ (runs_then ⟨travel₁,down₁⟩
    (runs_then ⟨copy₂,ran₂⟩ (runs_then ⟨travel₂,down₂⟩ (runs_then ⟨copy₃,ran₃⟩ ⟨travel₃,down₃⟩)))))
  refine ⟨output, actions, ran, ?_, ?_, ?_⟩
  · simp [point, movedPos₃, shift]
    omega
  · intro i
    simpa [InkDecimal.read, ink, addr₆] using thirdRow i
  · intro u v away
    change output.ink _ = _
    rw [ink]
    change InkDecimal.read thirdCopy _ _ = _
    rw [frame₃ _ _ (by rw [addr₆]; omega)]
    change third.ink _ = _
    rw [thirdInk]
    exact kept₂ _ _ (by omega)

/-- The two incoming tracks become a new padded division band. All rows of the
finished trial, which lie above the new layout, are preserved. -/
theorem layoutNext_runs (input : Board limits) (y : Int) (digits trial : List Digit)
    (cursor : input.pos = (0,y-4))
    (trialTrack : InkGcd.DigitRow input 0 (y-3) trial)
    (dividendTrack : LeftTrack input (y-2) digits)
    (dividendEdge : InkDecimal.read input (-1) (y-2) = none)
    (fresh : ∀ u v, v < y-3 → InkDecimal.read input u v = none) :
    ∃ output actions, Runs layoutNext input (output,true) actions ∧
      Band output (y-22) ((incrementDigits 1 trial).1.map (fun digit => (0,digit))) digits [] false ∧
      InkDecimal.read output 0 (y-22+7) = none ∧
      (∀ u v, y-3 ≤ v ∨ u = -1 → InkDecimal.read output u v = InkDecimal.read input u v) := by
  obtain ⟨withTrial, first, routedTrial, atCopy, div, rem, lowerClear, gap, upper⟩ :=
    layoutTrial_runs input y trial cursor trialTrack fresh
  obtain ⟨output, last, routedDividend, pos, unread, frame⟩ :=
    layoutDividend_runs withTrial y digits atCopy
      (fun i => by rw [upper _ _ (.inl (by omega))]; exact dividendTrack i)
      (by intro u v row west
          rw [upper _ _ (.inl (by omega))]
          exact fresh _ _ (by omega))
      (by intro v row
          rw [upper _ _ (.inl (by decide))]
          rcases row with rfl | rfl | rfl
          · exact dividendEdge
          · exact fresh _ _ (by omega)
          · exact fresh _ _ (by omega))
  obtain ⟨actions, ran⟩ := runs_then ⟨first,routedTrial⟩ ⟨last,routedDividend⟩
  refine ⟨output, actions, ran, ⟨pos, ?_, ?_, unread, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [frame _ _ (.inl (by omega))]
    have digit := rem.cell i
    simpa [InkDecimal.read, List.getElem?_map, Option.map_map, Function.comp_def] using digit
  · intro i
    rw [frame _ _ (.inl (by omega)), show y-22-2=y-24 by omega]
    have digit := div.cell i
    simpa [InkDecimal.read, List.getElem?_map, Option.map_map, Function.comp_def] using digit
  · intro i
    rw [frame _ _ (.inr (by omega))]
    exact lowerClear _ _ (by omega) (by omega) (by omega)
  · rw [frame _ _ (.inl (by decide))]
    exact rem.before (-1) (by decide)
  · intro u v low outside
    have unmarked : -2 < u ∨ (v ≠ y-8 ∧ v ≠ y-14 ∧ v ≠ y-22) := by
      simp only [BandSlots] at outside
      omega
    rw [frame _ _ unmarked]
    by_cases atDiv : v = y-24
    · subst v
      by_cases nonnegative : 0 ≤ u
      · have wide : ((incrementDigits 1 trial).1.length : Int) ≤ u := by
          simp only [BandSlots, List.length_map] at outside
          omega
        exact div.after u (by simpa using wide)
      · exact div.before u (by omega)
    · by_cases atRem : v = y-22
      · subst v
        by_cases nonnegative : 0 ≤ u
        · have notNarrow : ¬ u < ((incrementDigits 1 trial).1.length : Int) := by
            intro narrow
            exact outside (.inl ⟨rfl, .inr (by simpa using narrow)⟩)
          exact rem.after u (by simpa using (Int.le_of_not_gt notNarrow))
        · exact False.elim (outside (.inl ⟨rfl, .inl (by omega)⟩))
      · exact lowerClear _ _ (by omega) atDiv atRem
  · rw [frame _ _ (.inl (by decide)), show y-22+7=y-15 by omega]
    exact gap
  · intro u v away
    rw [frame _ _ (by omega), upper _ _ (by omega)]


private theorem rewindComparison_runs (input : Board limits) (top : Int) (steps : Nat)
    (cursor : input.pos = (0,top-7*(steps : Int)-4))
    (rail : ∀ i : Nat, 0 < i → i ≤ steps → InkDecimal.read input 0 (top-7*(i : Int)) = some 19)
    (endMark : InkDecimal.read input 0 top ≠ some 19) :
    ∃ output actions, Runs rewindComparison input (output,true) actions ∧
      output.pos = (0,top-4) ∧ output.ink = input.ink := by
  let sensor : Sensor limits := .isGlyph (offset 0 4) 19
  let invariant (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = (0,top-7*((steps-i : Nat) : Int)-4)
  have advance (i : Nat) (within : i < steps) (board : Board limits) (ready : invariant i board) :
      sees board sensor = true ∧
        ∃ output actions, Runs (walkBy north 7) board (output,true) actions ∧ invariant (i+1) output := by
    have visible : sample board (offset 0 4) = some 19 := by
      change board.ink (shift board.pos (0,4)) = _
      rw [ready.1, ready.2]
      change InkDecimal.read input 0 (top-7*((steps-i : Nat) : Int)-4+4) = _
      have height : top-7*((steps-i : Nat) : Int)-4+4 = top-7*((steps-i : Nat) : Int) := by omega
      rw [height]
      exact rail (steps-i) (by omega) (by omega)
    obtain ⟨output, actions, ran, ink, cursorNext⟩ := walkBy_runs north 7 board
    refine ⟨by simp [sensor,sees,visible], output, actions, ran, ink.trans ready.1, ?_⟩
    simp [cursorNext, ready.2, shift]
    omega
  have endReached (board : Board limits) (ready : invariant steps board) : sees board sensor = false := by
    have visible : sample board (offset 0 4) ≠ some 19 := by
      change board.ink (shift board.pos (0,4)) ≠ _
      rw [ready.1, ready.2]
      change InkDecimal.read input 0 (top-7*((steps-steps : Nat) : Int)-4+4) ≠ _
      simpa using endMark
    simp [sensor,sees,visible]
  obtain ⟨output, actions, ran, ink, here⟩ :=
    sweep_runs sensor (walkBy north 7) invariant steps advance endReached input
      ⟨rfl,by simpa using cursor⟩
  exact ⟨output, actions, ran, by simpa using here, ink⟩

/-- The rails and blank margins needed to transport the next Euclidean trial.
The input satisfies this condition at a factor-trial outcome, before writing the next pair. -/
structure Reloadable (board : Board limits) (top compared : Int) (depth width : Nat)
    (dividend trial : List Digit) : Prop where
  cursor : board.pos = (0,compared)
  unreadDone : InkDecimal.read board (-2) compared = none
  divisionDepth : compared = top-7*(depth : Int)
  divisionRungs : Rungs board width compared top
  widthPositive : 0 < width
  trialWidth : trial.length = width
  dividendWidth : dividend.length = width
  above : InkDecimal.read board 0 (top+7) = none
  original : LeftTrack board top dividend
  originalBoundary : InkDecimal.read board (-1) top = none
  leftSpare : ∀ i : Nat, i ≤ depth+width → LeftTrack board (top-7*(i : Int)-2) []
  leftEdges : ∀ i : Nat, i ≤ depth+width → InkDecimal.read board (-1) (top-7*(i : Int)-2) = none
  comparisonRungs : ∀ i : Nat, 0 < i → i ≤ width →
    InkDecimal.read board 0 (compared-7*(i : Int)) = some 19
  comparisonTop : InkDecimal.read board 0 compared ≠ some 19
  stop : InkDecimal.read board 0 (compared-7*((width+1 : Nat) : Int)) = none
  trialTrack : ∀ i : Nat, InkDecimal.read board i (compared-2) = trial[i]?.map digitGlyph
  trialBoundary : InkDecimal.read board (-1) (compared-2) = none
  rightSpare : ∀ i : Nat, i ≤ width → ∀ j : Nat,
    InkDecimal.read board j (compared-7*(i : Int)-3) = none
  rightEdges : ∀ i : Nat, i ≤ width → InkDecimal.read board (-1) (compared-7*(i : Int)-3) = none
  belowAll : ∀ u v, v < compared-7*(width : Int)-3 → InkDecimal.read board u v = none
  lastLeftBlank : ∀ u < 0, InkDecimal.read board u (compared-7*(width : Int)-3) = none

/-- Route and increment the computed trial to establish the next division band.
This theorem states the actual rail and clearance conditions used by the handoff. -/
theorem reloadTrial_runs (input : Board limits) (top compared : Int) (depth width : Nat)
    (dividend trial : List Digit) (ready : Reloadable input top compared depth width dividend trial) :
    ∃ output actions, Runs reloadTrial input (output,true) actions ∧
      Band output (compared-7*(width : Int)-22)
        ((incrementDigits 1 trial).1.map (fun digit => (0,digit))) dividend [] false ∧
      InkDecimal.read output 0 (compared-7*(width : Int)-22+7) = none ∧
      (∀ u v, u = -1 ∨ top+4 < v ∨ (0 ≤ u ∧ v = compared-2) ∨ (u < 0 ∧ v = compared+1) →
        InkDecimal.read output u v = InkDecimal.read input u v) := by
  let bottom := compared-7*(width : Int)
  obtain ⟨atSource, first, found, sourcePos, original, restoreFrame⟩ :=
    restoreInput_runs input top compared width dividend ready.widthPositive ready.cursor ready.divisionRungs
      ready.above ready.original ready.originalBoundary (by simpa using ready.leftSpare 0 (by omega))
  have combinedHeight : top-7*((depth+width : Nat) : Int) = bottom := by
    dsimp [bottom]
    rw [ready.divisionDepth]
    omega
  have mergedRungs (i : Nat) (pos : 0 < i) (within : i ≤ depth+width) :
      (InkDecimal.read atSource 0 (top-7*(i : Int))).isSome = true := by
    rw [restoreFrame _ _ (.inr (.inl (by decide)))]
    by_cases before : i ≤ depth
    · obtain ⟨n, reaches, rail⟩ := ready.divisionRungs
      have nDepth : n = depth := by have measured := ready.divisionDepth; omega
      subst n
      exact rail i before 0 ready.widthPositive
    · let j := i-depth
      have atJ : top-7*(i : Int) = compared-7*(j : Int) := by
        dsimp [j]
        rw [ready.divisionDepth]
        omega
      rw [atJ, ready.comparisonRungs j (by dsimp [j]; omega) (by dsimp [j]; omega)]
      rfl
  have stop : InkDecimal.read atSource 0 (top-7*((depth+width+1 : Nat) : Int)) = none := by
    have h : top-7*((depth+width+1 : Nat) : Int) = compared-7*((width+1 : Nat) : Int) := by
      rw [ready.divisionDepth]
      simp only [Int.natCast_add, Int.cast_ofNat_Int]
      omega
    rw [restoreFrame _ _ (.inr (.inl (by decide))), h]
    exact ready.stop
  have notAtOriginal (i : Nat) (pos : 0 < i) : top-7*(i : Int)-2 ≠ top-2 := by omega
  obtain ⟨atBottom, divActions, ferried, bottomPos, writtenDividend, dividendFrame⟩ :=
    sendDividend_runs atSource top (depth+width) dividend sourcePos original mergedRungs stop
      (fun i ip iw j => by rw [restoreFrame _ _ (.inl (notAtOriginal i ip))]
                           exact ready.leftSpare i iw j)
      (fun i iw => by rw [restoreFrame _ _ (.inr (.inl (by decide)))]; exact ready.leftEdges i iw)
  have preserved (u v : Int)
      (away : 0 ≤ u ∨ (v ≠ top-2 ∧ ∀ j ≤ depth+width, 0 < j → v ≠ top-7*(j : Int)-2)) :
      InkDecimal.read atBottom u v = InkDecimal.read input u v := by
    rw [dividendFrame _ _ (by
      intro j hj jp onLeft
      rcases away with right | region
      · omega
      · exact region.2 j hj jp)]
    apply restoreFrame
    rcases away with right | region
    · exact .inr (.inl (by omega))
    · exact .inl region.1
  rw [combinedHeight] at bottomPos
  obtain ⟨atCompare, rewindActs, rewound, atComparePos, compareInk⟩ :=
    rewindComparison_runs atBottom compared width bottomPos
      (fun i pos within => (preserved _ _ (.inl (by decide))).trans (ready.comparisonRungs i pos within))
      (by rw [preserved _ _ (.inl (by decide))]; exact ready.comparisonTop)
  have atCompareFrame (u v : Int)
      (away : 0 ≤ u ∨ (v ≠ top-2 ∧ ∀ j ≤ depth+width, 0 < j → v ≠ top-7*(j : Int)-2)) :
      InkDecimal.read atCompare u v = InkDecimal.read input u v := by
    simpa [InkDecimal.read, compareInk] using preserved u v away
  have vAway (i : Nat) :
      compared-7*(i : Int)-3 ≠ top-2 ∧
        ∀ j ≤ depth+width, 0 < j → compared-7*(i : Int)-3 ≠ top-7*(j : Int)-2 := by
    rw [ready.divisionDepth]
    constructor
    · omega
    · intro j _ _
      omega
  obtain ⟨atLoad, trialActs, carried, atLoadPos, trialRow, trialFrame⟩ :=
    sendTrial_runs atCompare compared width trial atComparePos
      (fun i => (atCompareFrame _ _ (.inl (by omega))).trans (ready.trialTrack i))
      (by
        change InkDecimal.read atCompare (-1) _ = _
        rw [show InkDecimal.read atCompare (-1) (compared-2) =
            InkDecimal.read atBottom (-1) (compared-2) from congrFun compareInk (-1,compared-2),
          dividendFrame _ _ (fun j hj jp onLeft => by omega), restoreFrame _ _ (.inr (.inl (by decide)))]
        exact ready.trialBoundary)
      (fun i ip iw => by rw [atCompareFrame _ _ (.inl (by decide)), ready.comparisonRungs i ip iw]; rfl)
      ((atCompareFrame _ _ (.inl (by decide))).trans ready.stop)
      (fun i iw j => (atCompareFrame _ _ (.inl (by omega))).trans (ready.rightSpare i iw j))
      (fun i iw => (atCompareFrame _ _ (.inr (vAway i))).trans (ready.rightEdges i iw))
  have loadTrial : InkGcd.DigitRow atLoad 0 (bottom-3) trial := by
    intro u
    by_cases east : 0 ≤ u
    · rw [ite_eq_left east]
      let i := u.toNat
      have atI : u = (i : Int) := by dsimp [i]; omega
      have digit := trialRow i
      rw [← atI] at digit
      simpa [InkDecimal.read, Int.sub_zero, bottom] using digit
    · rw [ite_eq_right east]
      change InkDecimal.read atLoad u _ = none
      rw [trialFrame _ _ (by intro j hj opposite; omega), atCompareFrame _ _ (.inr (vAway width))]
      exact ready.lastLeftBlank u (by omega)
  have loadDividend : LeftTrack atLoad (bottom-2) dividend := by
    intro i
    rw [trialFrame _ _ (by intro j hj opposite; omega)]
    have cell := writtenDividend i
    rw [combinedHeight] at cell
    simpa [InkDecimal.read, compareInk] using cell
  have leftEdge : InkDecimal.read atLoad (-1) (bottom-2) = none := by
    rw [trialFrame _ _ (by intro j hj opposite; omega)]
    change atCompare.ink _ = _
    rw [compareInk]
    change InkDecimal.read atBottom _ _ = none
    rw [dividendFrame _ _ (by intro j hj jp atLeft; omega), restoreFrame _ _ (.inr (.inl (by decide)))]
    have edge := ready.leftEdges (depth+width) (by omega)
    rw [combinedHeight] at edge
    exact edge
  have cleared (u v : Int) (below : v < bottom-3) : InkDecimal.read atLoad u v = none := by
    rw [trialFrame _ _ (by intro j within right; dsimp [bottom] at below; omega)]
    change atCompare.ink _ = _
    rw [compareInk]
    change InkDecimal.read atBottom _ _ = none
    rw [dividendFrame _ _ (by intro j within pos left; rw [← combinedHeight] at below; omega),
      restoreFrame _ _ (.inl (by rw [← combinedHeight] at below; omega))]
    exact ready.belowAll _ _ below
  obtain ⟨output, last, laid, completed, gap, lastFrame⟩ :=
    layoutNext_runs atLoad bottom dividend trial atLoadPos loadTrial loadDividend leftEdge cleared
  obtain ⟨actions, ran⟩ := runs_then ⟨first,found⟩ (runs_then ⟨divActions,ferried⟩
    (runs_then ⟨rewindActs,rewound⟩ (runs_then ⟨trialActs,carried⟩ ⟨last,laid⟩)))
  refine ⟨output, actions, ran, completed, gap, ?_⟩
  intro u v region
  have bd : compared ≤ top := by rw [ready.divisionDepth]; omega
  have atDivider : ∀ i ≤ width, 0 ≤ u → v ≠ compared-7*(i : Int)-3 := by
    intro i _ onRight
    rcases region with same | old | trial | quotient <;> omega
  rw [lastFrame _ _ (by rcases region with same | old | trial | quotient <;> dsimp [bottom] <;> omega),
    trialFrame _ _ atDivider]
  by_cases same : u = -1
  · rw [same]
    change atCompare.ink _ = _
    rw [compareInk]
    change InkDecimal.read atBottom _ _ = _
    rw [dividendFrame _ _ (by intro j hj pos left; omega),
      restoreFrame _ _ (.inr (.inl (by decide)))]
  · refine atCompareFrame _ _ ?_
    rcases region with impossible | old | trial | quotient
    · contradiction
    · exact .inr ⟨by omega, fun i _ _ => by omega⟩
    · exact .inl trial.1
    · right
      rw [ready.divisionDepth] at quotient
      exact ⟨by omega, fun i _ _ => by omega⟩

/-- A prime search continues only on a written nonfactor. A factor listing
continues after a nonfactor or a distinct pair. -/
def continues (prime : Bool) (mark : Fin 4) : Carry :=
  if prime then continuePrime mark else continueFactors mark

private theorem continue_lookup_runs (prime : Bool) (input : Board limits) (y : Int)
    (mark : Fin 4) (cursor : input.pos = (0,y))
    (present : InkDecimal.read input (-1) (y+3) = some (outcomeGlyph mark))
    (blank : InkDecimal.read input (-1) (y+4) = none) :
    ∃ actions, Runs (.inferAt (continuationTable prime) .stop) input
      (write input continueTag (carryGlyph (continues prime mark)),true) actions := by
  let table := continuationTable prime
  have readable : table.inputs.mapM (sample input) = some [outcomeGlyph mark] := by
    have item : sample input outputTag = some (outcomeGlyph mark) := by
      simpa [sample, shift, cursor, InkDecimal.read] using present
    cases prime <;> simp [table, continuationTable, List.mapM, List.mapM.loop, item]
  have writable : sample input table.target = none := by
    cases prime <;> simpa [table, continuationTable, sample, shift, cursor, InkDecimal.read] using blank
  have markVal : mark.val = 0 ∨ mark.val = 1 ∨ mark.val = 2 ∨ mark.val = 3 := by omega
  have alternatives : mark = 0 ∨ mark = 1 ∨ mark = 2 ∨ mark = 3 := by
    rcases markVal with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (Fin.ext h)))
  have filled : fill table input = some (write input continueTag (carryGlyph (continues prime mark))) := by
    unfold fill
    rw [writable, readable]
    rcases alternatives with rfl | rfl | rfl | rfl <;> cases prime <;> rfl
  exact ⟨[.lookup table.target table.inputs (sample (write input continueTag (carryGlyph (continues prime mark))) table.target)],
    ⟨2,[lookup table],by simp [evaluate, table, filled, bind, Option.bind, pure]⟩⟩

private theorem Reloadable.stampContinue {input : Board limits} {top compared : Int} {depth width : Nat}
    {dividend trial : List Digit} (ready : Reloadable input top compared depth width dividend trial)
    (carry : Carry) :
    Reloadable (write input continueTag (carryGlyph carry)) top compared depth width dividend trial := by
  let marked := write input continueTag (carryGlyph carry)
  have readFrame (u v : Int) (away : (u,v) ≠ (-1,compared+4)) :
      InkDecimal.read marked u v = InkDecimal.read input u v := by
    simp [marked, write, shift, ready.cursor, InkDecimal.read, away]
  refine ⟨ready.cursor, (readFrame _ _ (by simp)).trans ready.unreadDone, ready.divisionDepth, ?_, ready.widthPositive, ready.trialWidth,
    ready.dividendWidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨steps, height, rungs⟩ := ready.divisionRungs
    refine ⟨steps,height,fun i h j p => ?_⟩
    change (InkDecimal.read marked j _).isSome
    rw [readFrame _ _ (by simp)]
    exact rungs i h j p
  · rw [readFrame _ _ (by simp)]; exact ready.above
  · intro i
    rw [readFrame _ _ (by simp; omega)]
    exact ready.original i
  · rw [readFrame _ _ (by simp; have := ready.divisionDepth; omega)]
    exact ready.originalBoundary
  · intro i within j
    rw [readFrame _ _ (by simp; omega)]
    exact ready.leftSpare i within j
  · intro i within
    rw [readFrame _ _ (by simp; have := ready.divisionDepth; omega)]
    exact ready.leftEdges i within
  · intro i pos within
    rw [readFrame _ _ (by simp)]
    exact ready.comparisonRungs i pos within
  · rw [readFrame _ _ (by simp)]
    exact ready.comparisonTop
  · rw [readFrame _ _ (by simp)]
    exact ready.stop
  · intro i
    rw [readFrame _ _ (by simp)]
    exact ready.trialTrack i
  · rw [readFrame _ _ (by simp; omega)]
    exact ready.trialBoundary
  · intro i within j
    rw [readFrame _ _ (by simp)]
    exact ready.rightSpare i within j
  · intro i within
    rw [readFrame _ _ (by simp; omega)]
    exact ready.rightEdges i within
  · intro u v below
    rw [readFrame _ _ (by intro hit; have h := congrArg Prod.snd hit; simp at h; omega)]
    exact ready.belowAll u v below
  · intro u left
    rw [readFrame _ _ (by simp; omega)]
    exact ready.lastLeftBlank u left

/-- The written stopping decision either leaves the marked worksheet at its
outcome or constructs the next loaded band. -/
theorem afterTest_runs (prime : Bool) (input : Board limits) (top y : Int) (depth width : Nat)
    (dividend trial : List Digit) (mark : Fin 4)
    (ready : Reloadable input top y depth width dividend trial)
    (result : InkDecimal.read input (-1) (y+3) = some (outcomeGlyph mark))
    (blank : InkDecimal.read input (-1) (y+4) = none) :
    ∃ output actions, Runs (afterTest prime) input (output,true) actions ∧
      (if continues prime mark = 1 then
        Band output (y-7*(width : Int)-22)
          ((incrementDigits 1 trial).1.map (fun digit => (0,digit))) dividend [] false ∧
        InkDecimal.read output 0 (y-7*(width : Int)-22+7) = none
      else output.pos = (0,y) ∧ InkDecimal.read output (-2) y = none) ∧
      (∀ u v, (u,v) ≠ (-1,y+4) →
        (u = -1 ∨ top+4 < v ∨ (0 ≤ u ∧ v = y-2) ∨ (u < 0 ∧ v = y+1)) →
          InkDecimal.read output u v = InkDecimal.read input u v) ∧
      InkDecimal.read output (-1) (y+4) = some (carryGlyph (continues prime mark)) := by
  let go := continues prime mark
  let written := write input continueTag (carryGlyph go)
  let sensor : Sensor limits := .isGlyph continueTag (carryGlyph 1)
  have wrote := continue_lookup_runs prime input y mark ready.cursor result blank
  have frame (u v : Int) (outside : (u,v) ≠ (-1,y+4)) :
      InkDecimal.read written u v = InkDecimal.read input u v := by
    simp [written, write, shift, ready.cursor, InkDecimal.read, outside]
  have seen : sees written sensor = (go == 1) := by
    simp [sensor, sees, sample, written, write, glyph] <;> rfl
  by_cases enabled : go = 1
  · obtain ⟨output, acts, ran, loaded, gap, kept⟩ :=
      reloadTrial_runs written top y depth width dividend trial (ready.stampContinue go)
    have off : sees output sensor = false := by
      have blankPort : sample output continueTag = none := by
        change InkDecimal.read output _ _ = none
        rw [loaded.cursor]
        apply loaded.blank
        · change y-7*(width : Int)-22+4 ≤ y-7*(width : Int)-22+4
          omega
        · change ¬ BandSlots (y-7*(width : Int)-22)
            ((incrementDigits 1 trial).1.map (fun digit => (0,digit))).length (-1)
              (y-7*(width : Int)-22+4)
          unfold BandSlots
          omega
      simp [sees, sensor, blankPort]
    have on : sees written sensor = true := by simp [seen,enabled]
    obtain ⟨all, ran⟩ := runs_then wrote (repeat_step sensor reloadTrial on ⟨acts,ran⟩
      (repeat_stop sensor reloadTrial output off))
    refine ⟨output, all, ran, ?_, fun u v away allowed => (kept u v allowed).trans (frame _ _ away), ?_⟩
    · simp [← show go = continues prime mark from rfl, enabled, loaded, gap]
    · rw [kept _ _ (.inl rfl)]
      simp [written, write, shift, ready.cursor, InkDecimal.read, continueTag, go]
  · have off : sees written sensor = false := by simp [seen, enabled]
    obtain ⟨all, ran⟩ := runs_then wrote (repeat_stop sensor reloadTrial written off)
    refine ⟨written, all, ran, ?_, fun u v away _ => frame _ _ away, ?_⟩
    · simp only [← show go = continues prime mark from rfl, enabled, ↓reduceIte]
      refine ⟨ready.cursor, ?_⟩
      rw [frame _ _ (by simp)]
      exact ready.unreadDone
    · simp [written, write, shift, ready.cursor, InkDecimal.read, continueTag, go]

end Grade4.InkFactors
