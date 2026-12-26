import InkMultiplyBand

/-! The visible paper layout and row navigation for long multiplication. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure InkDecimal InkBand Ink.Preparation
local notation "cell" => InkDecimal.read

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

abbrev headSensor : Sensor limits := .occupied multiplierPort
abbrev previousAccumulator : Sensor limits := .occupied (offset (-2) (-3))
def march : Code limits := .move east (.move east .stop)
def retreat : Code limits := .move west (.move west .stop)
def rewindBand : Code limits := .sweep previousAccumulator retreat .stop
def scan : Code limits := .sweep hasAccumulator march .stop
def nextBand : Code limits := append rewindBand (climb 7)
def partialProduct : Code limits := append band nextBand
def accumulate : Code limits := .sweep headSensor partialProduct .stop
def program : Code limits := append accumulate scan

private theorem stride_runs (step : UnitStep) (board : Board limits) :
    ∃ out actions, Runs (.move step (.move step .stop)) board (out,true) actions ∧
      out.ink = board.ink ∧
      out.pos = (board.pos.1+2*step.val.1, board.pos.2+2*step.val.2) := by
  let moved := shift (shift board.pos step.val) step.val
  refine ⟨{board with pos := moved}, [.move step,.move step], ⟨3,[walk,walk],rfl⟩, rfl, ?_⟩
  dsimp [moved, shift]
  exact Prod.ext (by omega) (by omega)

private theorem climb_runs (steps : Nat) (input : Board limits) :
    ∃ output actions, Runs (climb steps) input (output, true) actions ∧
      output.ink = input.ink ∧ output.pos = (input.pos.1, input.pos.2 + (steps : Int)) := by
  induction steps generalizing input with
  | zero =>
    exact ⟨input, [], ⟨1, [], rfl⟩, rfl, by simp⟩
  | succ steps ih =>
    let next := moveBy north input
    obtain ⟨output, acts, ⟨fuel, trace, ran⟩, ink, position⟩ := ih next
    refine ⟨output, .move north :: acts, ⟨fuel+1, walk :: trace, ?_⟩, ink, ?_⟩
    · simp only [climb, evaluate]
      change (do let (result, actions, account) ← evaluate fuel (climb steps) next
                 some (result, Action.move north :: actions, walk :: account)) = _
      rw [ran]
      rfl
    · rw [position]
      simp [next, moveBy, shift]
      omega

/-- A readable accumulator starts next to the left margin and has a blank at each end. -/
structure Accumulator (board : Board limits) (y : Int) (w value : Nat) : Prop where
  left : cell board (-2) (y-3) = none
  row : ∀ i : Nat, cell board (columnX 0 i) (y-3) =
    if i < w then some (digitGlyph (digitAt value i)) else none

theorem nextBand_runs (input : Board limits) (y : Int) (w value : Nat)
    (cursor : input.pos = (columnX 0 w,y)) (row : Accumulator input y w value) :
    ∃ out actions, Runs nextBand input (out,true) actions ∧ out.ink = input.ink ∧
      out.pos = (0,y+7) := by
  let inv (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = (2*((w : Int)-(i : Int)),y)
  have step (i : Nat) (inside : i < w) (board : Board limits) (ready : inv i board) :
      sees board previousAccumulator = true ∧
        ∃ out actions, Runs retreat board (out,true) actions ∧ inv (i+1) out := by
    let j := w - (i+1)
    have small : j < w := by dsimp [j]; omega
    have atPrevious : 2*((w : Int)-(i : Int)) + -2 = columnX 0 j := by
      dsimp [j, columnX]; omega
    have loaded : sample board (offset (-2) (-3)) = some (digitGlyph (digitAt value j)) := by
      simp only [sample, shift, ready.1, ready.2, atPrevious]
      simpa [Int.sub_eq_add_neg, small, InkDecimal.read] using row.row j
    have seen : sees board previousAccumulator = true := by simp [sees, loaded]
    obtain ⟨out, acts, ran, ink, position⟩ := stride_runs west board
    refine ⟨seen, out, acts, ran, ink.trans ready.1, ?_⟩
    rw [position, ready.2]
    simp
    omega
  have halt (board : Board limits) (ready : inv w board) :
      sees board previousAccumulator = false := by
    have blank : sample board (offset (-2) (-3)) = none := by
      simpa [sample, shift, ready.1, ready.2, Int.sub_eq_add_neg, InkDecimal.read] using row.left
    simp [sees, blank]
  have start : inv 0 input := ⟨rfl, by simpa [columnX] using cursor⟩
  obtain ⟨left, front, rewound, ink, atLeft⟩ :=
    sweep_runs previousAccumulator retreat inv w step halt input start
  obtain ⟨out, tail, climbed, same, position⟩ := climb_runs 7 left
  obtain ⟨acts, ran⟩ := runs_then ⟨front, rewound⟩ ⟨tail, climbed⟩
  exact ⟨out, acts, ran, same.trans ink, by simpa [atLeft] using position⟩

theorem scan_runs (input : Board limits) (y : Int) (w value : Nat)
    (cursor : input.pos = (0,y)) (row : Accumulator input y w value) :
    ∃ out actions, Runs scan input (out,true) actions ∧ out.ink = input.ink ∧
      out.pos = (columnX 0 w,y) := by
  let inv (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = (columnX 0 i,y)
  have step (i : Nat) (inside : i < w) (board : Board limits) (ready : inv i board) :
      sees board hasAccumulator = true ∧
        ∃ out actions, Runs march board (out,true) actions ∧ inv (i+1) out := by
    have loaded : sample board accumulatorPort = some (digitGlyph (digitAt value i)) := by
      simpa [sample, shift, ready.1, ready.2, Int.sub_eq_add_neg, inside, InkDecimal.read] using row.row i
    have seen : sees board hasAccumulator = true := by simp [sees, loaded]
    obtain ⟨out, acts, ran, ink, position⟩ := stride_runs east board
    refine ⟨seen, out, acts, ran, ink.trans ready.1, ?_⟩
    rw [position, ready.2]
    simp [columnX]
    omega
  have halt (board : Board limits) (ready : inv w board) : sees board hasAccumulator = false := by
    have blank : sample board accumulatorPort = none := by
      simpa [sample, shift, ready.1, ready.2, Int.sub_eq_add_neg, InkDecimal.read] using row.row w
    simp [sees, blank]
  have start : inv 0 input := ⟨rfl, by simpa [columnX] using cursor⟩
  exact sweep_runs hasAccumulator march inv w step halt input start

/-- Decode all output cells at the visible stride, ending at a blank. -/
def readDigits (board : Board limits) (y : Int) : Int → Nat → Option Nat
  | x, 0 => if cell board x y = none then some 0 else none
  | x, w+1 => do
    let digit ← cell board x y
    guard (digit.val < 10)
    let tail ← readDigits board y (x+2) w
    pure (digit.val + 10*tail)

/-- The answer occupies the written accumulator row after the last multiplier header. -/
def readout (board : Board limits) : Option Nat :=
  if 0 < board.pos.1 ∧ board.pos.1 % 2 = 0 ∧
      0 < board.pos.2 ∧ board.pos.2 % 7 = 0 ∧
      cell board 0 board.pos.2 = none ∧ cell board (-2) (board.pos.2-3) = none then do
    let previous ← cell board 0 (board.pos.2-7)
    guard (previous.val < 10)
    readDigits board (board.pos.2-3) 0 (board.pos.1/2).toNat
  else none

theorem readout_rejects_display (input : Nat × Nat) : readout (display input) = none := by
  simp [readout, display, displayOperands]

theorem readout_rejects_blank (board : Board limits)
    (blank : ∀ u v, cell board u v = none) : readout board = none := by
  simp [readout, blank, bind, Option.bind]

private theorem readDigits_eq (board : Board limits) (x y : Int) (w value : Nat)
    (row : ∀ i : Nat, cell board (columnX x i) y =
      if i < w then some (digitGlyph (digitAt value i)) else none) :
    readDigits board y x w = some (value % 10^w) := by
  induction w generalizing value x with
  | zero =>
    have blank : cell board x y = none := by simpa [columnX] using row 0
    simp [readDigits, blank, Nat.mod_one]
  | succ w ih =>
    have first : cell board x y = some (digitGlyph (units value)) := by
      simpa [columnX, digitAt_zero] using row 0
    have tail : ∀ i : Nat, cell board (columnX (x+2) i) y =
        if i < w then some (digitGlyph (digitAt (value/10) i)) else none := by
      intro i
      have pos : columnX (x+2) i = columnX x (i+1) := by dsimp [columnX]; omega
      simpa [pos, digitAt_succ] using row (i+1)
    have digit : value % 10 < 10 := Nat.mod_lt _ (by decide)
    simp [readDigits, first, digitGlyph, glyph, units, digit, ih _ _ tail,
      bind, Option.bind, pure, guard]
    have modParts : value % (10^w * 10) = value % 10 + 10 * (value/10 % 10^w) := by
      rw [Nat.mul_comm, Nat.mod_mul]
    simpa [Nat.pow_succ] using modParts.symm

theorem readout_eq (board : Board limits) (y : Int) (w value : Nat)
    (cursor : board.pos = (columnX 0 w,y)) (row : Accumulator board y w value)
    (nonempty : 0 < w) (positive : 0 < y) (aligned : y % 7 = 0)
    (noHeader : cell board 0 y = none) (last : Digit)
    (previous : cell board 0 (y-7) = some (digitGlyph last)) :
    readout board = some (value % 10^w) := by
  have count : (columnX 0 w / 2).toNat = w := by dsimp [columnX]; omega
  have even : columnX 0 w % 2 = 0 := by dsimp [columnX]; omega
  have atRight : 0 < columnX 0 w := by dsimp [columnX]; omega
  simp only [readout, cursor, row.left, count, even, atRight, positive, aligned, noHeader, previous,
    and_self, ite_true, bind, Option.bind]
  have decimal : (digitGlyph last).val < 10 := last.isLt
  simp [guard, decimal, pure, readDigits_eq board 0 (y-3) w value row.row]

end Grade4.InkMultiply
