import InkBand
import InkWorkspace

/-! Decimal subtraction by adding the ten's complement, one column at a time. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkSubtract
open Ink Ink.Procedure InkDecimal
open InkBand (digitValue)
open SkillModel Ink.Preparation

private abbrev subtrahendPort := offset 0 (-2)

def complement (digit : Digit) : Digit := ⟨9 - digit.val, by omega⟩

/-- Write the nine's complement into the right-hand cue of the addition column. -/
def complementTable : Table limits :=
  ⟨rightPort, [subtrahendPort], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) complement, by decide, by decide +kernel⟩

def complementColumn : Code limits := .inferAt complementTable InkDecimal.column

def initialCarryTable : Table limits :=
  ⟨offset 0 2, [], by decide, by decide, by decide, [(carryGlyph 1, [])],
    by decide, by decide +kernel⟩

def sweep : Code limits := .sweep hasColumn complementColumn .stop

def program : Code limits := .inferAt initialCarryTable sweep

private def displayRows (cols : Columns) : Board limits :=
  let addition := InkDecimal.displayRows cols
  { addition with ink := fun (x,y) =>
      if y = -2 then InkDecimal.read addition x 1 else
      if y = 1 then none else
      if y = 2 then none else InkDecimal.read addition x y }

/-- Display the unchanged operands and their width. -/
def displayOperands (input : Nat × Nat) : Board limits :=
  displayRows (decimalColumns input.1 input.2)

def display (input : SubtractInput) : Board limits := displayOperands input.val

private def terminal (_ : Option (Glyph limits)) : Option Nat := some 0

/-- Decode the aligned decimal result digits. -/
def readout (output : Board limits) : Option Nat :=
  if output.pos.2 = 0 ∧ 0 < output.pos.1 then
    outputValueWith (-2) terminal output 0 output.pos.1.toNat
  else none

structure Ready (board : Board limits) (x : Int) (cols : Columns) (carry : Carry) : Prop where
  cursor : board.pos = (x,0)
  left : ∀ i : Nat, InkDecimal.read board (x + i) 0 = (cols[i]?).map (fun d => digitGlyph d.1)
  right : ∀ i : Nat, InkDecimal.read board (x + i) (-2) = (cols[i]?).map (fun d => digitGlyph d.2)
  incoming : InkDecimal.read board x 2 = some (carryGlyph carry)
  carryFresh : ∀ i : Nat, InkDecimal.read board (x + (i + 1 : Nat)) 2 = none
  complementFresh : ∀ i : Nat, InkDecimal.read board (x + i) 1 = none
  pairFresh : ∀ i : Nat, InkDecimal.read board (x + i) 3 = none
  totalFresh : ∀ i : Nat, InkDecimal.read board (x + i) 4 = none
  digitFresh : ∀ i : Nat, InkDecimal.read board (x + i) (-1) = none

private def complemented (board : Board limits) (b : Digit) : Board limits :=
  write board rightPort (digitGlyph (complement b))

private def updated (board : Board limits) (a b : Digit) (c : Carry) : Board limits :=
  updatedColumn (complemented board b) a (complement b) c

private theorem read_complemented (board : Board limits) (x z y : Int) (b : Digit)
    (here : board.pos = (x,0)) :
    InkDecimal.read (complemented board b) z y =
      if (z,y) = (x,1) then some (digitGlyph (complement b)) else InkDecimal.read board z y := by
  simp [InkDecimal.read, complemented, write, shift, here]

theorem read_updated_subtraction (board : Board limits) (x z y : Int) (a b : Digit)
    (c : Carry) (here : board.pos = (x,0)) :
    let p := pairSum a (complement b)
    let s := columnSum p c
    InkDecimal.read (updated board a b c) z y =
      if (z,y) = (x + 1,2) then some (carryGlyph (highCarry s))
      else if (z,y) = (x,-1) then some (digitGlyph (lowDigit s))
      else if (z,y) = (x,4) then some (glyph (by decide) s)
      else if (z,y) = (x,3) then some (glyph (by decide) p)
      else if (z,y) = (x,1) then some (digitGlyph (complement b))
      else InkDecimal.read board z y := by
  rw [updated, read_updated _ x _ _ _ _ _ (show (complemented board b).pos = (x,0) from here),
    read_complemented _ x _ _ b here]

private theorem column_runs (board : Board limits) (x : Int) (a b : Digit) (c : Carry)
    (tail : Columns) (ready : Ready board x ((a,b) :: tail) c) (fuel : Nat) :
    eval (fuel + 7) complementColumn board =
      some ((updated board a b c, true), outline complementColumn) := by
  have complementRan : fill complementTable board = some (complemented board b) := by
    apply unary_fill rfl
    · simpa [sample, shift, complementTable, ready.cursor, InkDecimal.read] using ready.complementFresh 0
    · have original : sample board subtrahendPort = some (digitGlyph b) := by
        simpa [sample, shift, ready.cursor, InkDecimal.read] using ready.right 0
      simp [complementTable, List.mapM, List.mapM.loop, original]
  have ran := InkDecimal.column_runs (complemented board b) x a (complement b) c
    ready.cursor
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.left 0)
    (by simp [read_complemented _ x _ _ b ready.cursor])
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.incoming)
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.pairFresh 0)
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.totalFresh 0)
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.digitFresh 0)
    (by simpa [read_complemented _ x _ _ b ready.cursor] using ready.carryFresh 0)
    fuel
  simp [complementColumn, eval, complementRan, ran, bind, Option.bind, pure, updated, outline]

private theorem ready_after (board : Board limits) (x : Int) (a b : Digit) (c : Carry)
    (tail : Columns) (ready : Ready board x ((a,b) :: tail) c) :
    Ready (updated board a b c) (x + 1) tail (highCarry (columnSum (pairSum a (complement b)) c)) := by
  have shiftIndex (i : Nat) : x + 1 + (i : Int) = x + (i + 1 : Nat) := by omega
  constructor
  · simp [updated, updatedColumn, complemented, write, shift, ready.cursor]
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor, shiftIndex]
    simpa using ready.left (i + 1)
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor, shiftIndex]
    simpa using ready.right (i + 1)
  · simp [read_updated_subtraction board x _ _ a b c ready.cursor]
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor]
    have ne : x + 1 + ((i : Int) + 1) ≠ x + 1 := by omega
    have atNext : x + 1 + ((i : Int) + 1) = x + ((i : Int) + 1 + 1) := by omega
    have ne' : (i : Int) + 1 + 1 ≠ 1 := by omega
    simpa [ne, ne', atNext] using ready.carryFresh (i + 1)
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.complementFresh (i + 1)
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.pairFresh (i + 1)
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.totalFresh (i + 1)
  · intro i
    rw [read_updated_subtraction board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.digitFresh (i + 1)

/-- A successful suffix can run at the terminal cursor of the complement sweep. -/
def ContinuesAt (cols : Columns) (input middle : Board limits) : Prop :=
  ∀ (suffix : Code limits) (fuel : Nat) (output : Board limits) (trace : Trace (Code limits)),
    6 ≤ fuel → eval fuel suffix middle = some ((output, true), trace) →
    ∃ combined, eval (cols.length + fuel + 1) (.sweep hasColumn complementColumn suffix) input =
      some ((output, true), combined)

/-- The writable cells of a complement sweep, excluding the initial carry. -/
def SweepWrites (x : Int) (width : Nat) (z y : Int) : Prop :=
  (x ≤ z ∧ z < x + (width : Int) ∧ (y = -1 ∨ y = 1 ∨ y = 3 ∨ y = 4)) ∨
    (x < z ∧ z ≤ x + (width : Int) ∧ y = 2)

theorem sweep_runs (cols : Columns) (board : Board limits) (x : Int) (c : Carry)
    (ready : Ready board x cols c) :
    ∃ output, ContinuesAt cols board output ∧
      ∃ (digits : List Digit) (carry : Carry), digits.length = cols.length ∧
      (∀ i : Nat, InkDecimal.read output (x + i) (-1) = (digits[i]?).map digitGlyph) ∧
      InkDecimal.read output (x + cols.length) 2 = some (carryGlyph carry) ∧
      inputValue Prod.snd cols + 1 + digitValue digits + 10 ^ cols.length * carry.val =
        inputValue Prod.fst cols + c.val + 10 ^ cols.length ∧
      output.pos = (x + (cols.length : Int), 0) ∧
      ∀ z y : Int, ¬ SweepWrites x cols.length z y →
        InkDecimal.read output z y = InkDecimal.read board z y := by
  induction cols generalizing board x c with
  | nil =>
    have unset : sample board leftPort = none := by
      simpa [sample, shift, ready.cursor, InkDecimal.read] using ready.left 0
    refine ⟨board, ?_, [], c, rfl, ?_, ?_, ?_,
      by simpa using ready.cursor, fun _ _ _ => rfl⟩
    · intro suffix fuel output trace _ ran
      refine ⟨test hasColumn complementColumn :: trace, ?_⟩
      simp [eval, sees, unset, ran, bind, Option.bind, pure]
    · simpa using ready.digitFresh
    · simpa using ready.incoming
    · simp [digitValue, inputValue, Nat.add_comm]
  | cons pair tail ih =>
    obtain ⟨a,b⟩ := pair
    let next := updated board a b c
    let s := columnSum (pairSum a (complement b)) c
    let keep := highCarry s
    have guard : sees board hasColumn = true := by
      have digit : sample board leftPort = some (digitGlyph a) := by
        simpa [sample, shift, ready.cursor, InkDecimal.read] using ready.left 0
      simp [sees, digit]
    have total : s.val = a.val + (9 - b.val) + c.val := rfl
    have carryValue : keep.val = s.val / 10 := rfl
    obtain ⟨output, rest, digits, carry, width, stored, last, equation, cursor, preserved⟩ :=
      ih next (x + 1) keep (ready_after board x a b c tail ready)
    have written : InkDecimal.read output x (-1) = some (digitGlyph (lowDigit s)) := by
      rw [preserved x (-1) (by simp [SweepWrites]; omega)]
      simp [next, read_updated_subtraction board x x (-1) a b c ready.cursor, s]
    refine ⟨output, ?_, lowDigit s :: digits, carry, by simp [width], ?_, ?_, ?_, ?_, ?_⟩
    · intro suffix fuel final ending enough finished
      have ran := column_runs board x a b c tail ready (tail.length + fuel - 6)
      have index : tail.length + fuel - 6 + 7 = tail.length + fuel + 1 := by omega
      rw [index] at ran
      obtain ⟨trace, continued⟩ := rest suffix fuel final ending enough finished
      refine ⟨test hasColumn complementColumn :: (inside hasColumn complementColumn
        (outline complementColumn) ++ resumeAt hasColumn complementColumn :: trace), ?_⟩
      have length : ((a,b) :: tail).length + fuel + 1 = (tail.length + fuel + 1) + 1 := by simp; omega
      rw [length, eval]
      simp [guard, ran, next, bind, Option.bind, continued, pure]
    · intro i
      cases i with
      | zero => simpa using written
      | succ i =>
        simpa [Int.add_left_comm, Int.add_comm, Int.add_assoc] using stored i
    · simpa [Int.add_left_comm, Int.add_comm, Int.add_assoc] using last
    · have rightBound := b.isLt
      simp only [inputValue, digitValue, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (10 ^ tail.length) 10, Nat.mul_assoc]
      change b.val + 10 * inputValue Prod.snd tail + 1 +
          (s.val % 10 + 10 * digitValue digits) + 10 * (10 ^ tail.length * carry.val) =
        a.val + 10 * inputValue Prod.fst tail + c.val + 10 * 10 ^ tail.length
      omega
    · rw [cursor]
      congr 1
      simp
      omega
    · intro z y outside
      have absent := outside
      simp only [SweepWrites, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int] at absent
      rw [preserved z y (by simp only [SweepWrites]; omega)]
      rw [show InkDecimal.read next z y = _ from
        read_updated_subtraction board x z y a b c ready.cursor]
      repeat' first | split | rfl
      all_goals rename_i hit
                have ⟨horizontal, vertical⟩ := Prod.mk.inj hit
                omega

/-- A subtraction band needs blank scratch rows and an unseeded carry place.
No sentinel or auxiliary input is required for the subtraction itself. -/
def Unseeded (board : Board limits) (x : Int) (cols : Columns) : Prop :=
  InkDecimal.read board x 2 = none ∧ Ready (write board (offset 0 2) (carryGlyph 1)) x cols 1

/-- Subtraction readiness transfers to a board with the same active columns. -/
theorem Unseeded.on_worksheet {reference ambient : Board limits} {x : Int} {cols : Columns}
    (ready : Unseeded reference x cols) (cursor : ambient.pos = reference.pos)
    (agrees : ∀ u v, x ≤ u → InkDecimal.read ambient u v = InkDecimal.read reference u v) :
    Unseeded ambient x cols := by
  have written (u v : Int) (east : x ≤ u) :
      InkDecimal.read (write ambient (offset 0 2) (carryGlyph 1)) u v =
        InkDecimal.read (write reference (offset 0 2) (carryGlyph 1)) u v := by
    have cells := agrees u v east
    simp only [InkDecimal.read] at cells
    simp [InkDecimal.read, write, cursor, cells]
  refine ⟨?_, cursor.trans ready.2.cursor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [agrees _ _ (by omega)]
    exact ready.1
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.left i
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.right i
  · rw [written _ _ (by omega)]
    exact ready.2.incoming
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.carryFresh i
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.complementFresh i
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.pairFresh i
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.totalFresh i
  · intro i
    rw [written _ _ (by omega)]
    exact ready.2.digitFresh i

/-- Execute subtraction at any horizontal position on the row. The result carries the
low digits and terminal carry, with every cell outside the working columns preserved. -/
theorem program_runs (cols : Columns) (input : Board limits) (x : Int)
    (ready : Unseeded input x cols) :
    ∃ (output : Board limits) (trace : Trace (Code limits)) (digits : List Digit) (carry : Carry),
      eval (cols.length + 8) program input = some ((output,true),trace) ∧
      output.pos = (x + (cols.length : Int), 0) ∧ digits.length = cols.length ∧
      (∀ i : Nat, InkDecimal.read output (x+i) (-1) = digits[i]?.map digitGlyph) ∧
      InkDecimal.read output (x + cols.length) 2 = some (carryGlyph carry) ∧
      inputValue Prod.snd cols + digitValue digits + 10 ^ cols.length * carry.val =
        inputValue Prod.fst cols + 10 ^ cols.length ∧
      ∀ z y, (z,y) ≠ (x,2) → ¬ SweepWrites x cols.length z y →
        InkDecimal.read output z y = InkDecimal.read input z y := by
  let seeded := write input (offset 0 2) (carryGlyph 1)
  obtain ⟨output, ran, digits, carry, width, stored, last, equation, cursor, preserved⟩ :=
    sweep_runs cols seeded x 1 ready.2
  obtain ⟨tail, ran⟩ := ran .stop 6 output [] (by decide) rfl
  have here : input.pos = (x,0) := ready.2.cursor
  have blank : sample input (offset 0 2) = none := by
    simpa [sample, shift, here, InkDecimal.read] using ready.1
  have fillSeed : fill initialCarryTable input = some seeded := by
    simp [initialCarryTable, fill, blank, unanimous, bind, Option.bind, pure, guard, write, seeded] <;> rfl
  refine ⟨output, lookup initialCarryTable :: tail, digits, carry, ?_, cursor, width,
    stored, last, ?_, ?_⟩
  · change eval ((cols.length + 6 + 1) + 1) (.inferAt initialCarryTable
      (.sweep hasColumn complementColumn .stop)) input = _
    rw [eval, fillSeed]
    simp [ran, bind, Option.bind, pure]
  · have one : (1 : Carry).val = 1 := rfl
    rw [one] at equation
    omega
  · intro z y distinct outside
    rw [preserved z y outside]
    simp [InkDecimal.read, seeded, write, here, shift, distinct]

/-- The school subtraction sweep observes only the working columns. -/
theorem sweepConfined_runs (cols : Columns) (board : Board limits) (x : Int) (c : Carry)
    (ready : Ready board x cols c) (region : Site → Prop)
    (safe : ∀ u v, x ≤ u → u ≤ x+(cols.length : Int) → -2 ≤ v → v ≤ 4 → region (u,v)) :
    ∃ out actions, Runs sweep board (out,true) actions ∧ confines region board.pos actions := by
  induction cols generalizing board x c with
  | nil =>
    have empty : sees board hasColumn = false := by
      change (sample board leftPort).isSome = false
      simpa [sample,shift,ready.cursor,InkDecimal.read] using congrArg Option.isSome (ready.left 0)
    obtain ⟨actions,ran,within⟩ := confinedStop region hasColumn complementColumn board empty
      (by simpa [ready.cursor,sensorPort,shift] using safe x 0 (by omega) (by simp) (by omega) (by omega))
    exact ⟨board,actions,ran,within⟩
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    let middle := updated board a b c
    let carry := highCarry (columnSum (pairSum a (complement b)) c)
    have execute := column_runs board x a b c rest ready 0
    obtain ⟨first, firstEval⟩ := eval_iff_exists_actions.mp execute
    have ranFirst : Runs complementColumn board (middle,true) first := ⟨7,_,firstEval⟩
    have sites : straightPorts board.pos complementColumn =
        some [(x,1),(x,-2),(x,3),(x,0),(x,1),(x,4),(x,2),(x,3),(x,-1),(x,4),(x+1,2),(x,4)] := by
      rw [ready.cursor]
      change some [(x+0,0+1),(x+0,0+(-2)),(x+0,0+3),(x+0,0+0),(x+0,0+1),(x+0,0+4),
        (x+0,0+2),(x+0,0+3),(x+0,0+(-1)),(x+0,0+4),(x+1,0+2),(x+0,0+4)] = _
      simp
    have inside : confines region board.pos first := by
      apply straightConfines sites _ ranFirst
      intro site mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> subst site <;>
        apply safe <;> (first | omega | (simp <;> omega))
    obtain ⟨out,later,ranLater,within⟩ :=
      ih middle (x+1) carry (ready_after board x a b c rest ready)
        (fun u v lo hi bottom top => safe u v (by omega) (by simp; omega) bottom top)
    have guard : sees board hasColumn = true := by
      have read := ready.left 0
      simpa [sees,sample,shift,ready.cursor,InkDecimal.read] using congrArg Option.isSome read
    obtain ⟨actions,ran,confined⟩ := confinedStep region hasColumn complementColumn guard
      (by simpa [ready.cursor,sensorPort,shift] using safe x 0 (by omega) (by simp; omega) (by omega) (by omega))
      ranFirst ranLater inside within
    exact ⟨out,actions,ran,confined⟩

/-- A complete subtraction samples and writes inside the same column range. -/
theorem programConfined_runs (cols : Columns) (input : Board limits) (x : Int)
    (ready : Unseeded input x cols) (region : Site → Prop)
    (safe : ∀ u v, x ≤ u → u ≤ x+(cols.length : Int) → -2 ≤ v → v ≤ 4 → region (u,v)) :
    ∃ out actions, Runs program input (out,true) actions ∧ confines region input.pos actions := by
  let seeded := write input (offset 0 2) (carryGlyph 1)
  have here : input.pos = (x,0) := ready.2.cursor
  have blank : sample input (offset 0 2) = none := by
    simpa [sample,shift,here,InkDecimal.read] using ready.1
  have filled : fill initialCarryTable input = some seeded := by
    simp [initialCarryTable,fill,blank,unanimous,bind,Option.bind,pure,guard,write,seeded] <;> rfl
  have head := standalone_lookup_runs filled
  have initialSafe : confines region input.pos
      [.lookup initialCarryTable.target initialCarryTable.inputs (sample seeded initialCarryTable.target)] := by
    refine ⟨?_,trivial⟩
    intro p membership
    have atCarry : p = (x,2) := by simpa [initialCarryTable,observedAt,here,shift] using membership
    rw [atCarry]
    exact safe _ _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨out,tail,ran,sweepSafe⟩ := sweepConfined_runs cols seeded x 1 ready.2 region safe
  obtain ⟨full,kept⟩ := confinedThen head ran initialSafe sweepSafe
  exact ⟨out,_,full,kept⟩

private def initialized (cols : Columns) : Board limits :=
  write (displayRows cols) (offset 0 2) (carryGlyph 1)

private theorem read_initialized (cols : Columns) (x y : Int) :
    InkDecimal.read (initialized cols) x y =
      if (x,y) = (0,2) then some (carryGlyph 1) else InkDecimal.read (displayRows cols) x y := rfl

private theorem display_ready (cols : Columns) : Ready (initialized cols) 0 cols 1 := by
  constructor
  · rfl
  · intro i
    have nonnegative : ¬ (i : Int) < 0 := by omega
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, InkDecimal.displayRows, nonnegative]
  · intro i
    have nonnegative : ¬ (i : Int) < 0 := by omega
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, InkDecimal.displayRows, nonnegative]
  · rfl
  · intro i
    have notZero : (i : Int) + 1 ≠ 0 := by omega
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, notZero]
  all_goals
    intro i
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, InkDecimal.displayRows]

/-- The operand display is ready for subtraction and leaves the comparison tracks clear. -/
theorem display_operands_ready (input : Nat × Nat) :
    Unseeded (displayOperands input) 0 (decimalColumns input.1 input.2) ∧
    (∀ z : Int, z < 0 → InkDecimal.read (displayOperands input) z (-1) = none) ∧
    (∀ z : Int, InkDecimal.read (displayOperands input) z (-3) = none) := by
  refine ⟨⟨rfl, display_ready _⟩, ?_, ?_⟩
  · intro z negative
    simp [InkDecimal.read, displayOperands, displayRows, InkDecimal.displayRows, negative]
  · intro z
    simp [InkDecimal.read, displayOperands, displayRows, InkDecimal.displayRows]

private theorem decode_columns (board : Board limits) (x : Int) (cols : Columns)
    (digits : List Digit) (carry : Carry) (width : digits.length = cols.length)
    (left : ∀ i : Nat, InkDecimal.read board (x + i) 0 =
      cols[i]?.map (digitGlyph ∘ Prod.fst))
    (right : ∀ i : Nat, InkDecimal.read board (x + i) (-2) =
      cols[i]?.map (digitGlyph ∘ Prod.snd))
    (boundary : ∀ i : Nat, InkDecimal.read board (x + i) 5 =
      if i = cols.length then some 19 else none)
    (stored : ∀ i : Nat, InkDecimal.read board (x + i) (-1) = digits[i]?.map digitGlyph)
    (last : InkDecimal.read board (x + cols.length) 2 = some (carryGlyph carry))
    (decode : Option (Glyph limits) → Option Nat) :
    outputValueWith (-2) decode board x cols.length =
      (decode (some (carryGlyph carry))).map (fun high => digitValue digits + 10 ^ cols.length * high) := by
  induction cols generalizing x digits with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero width
    subst digits
    have leftZero := left 0
    have rightZero := right 0
    have boundaryZero := boundary 0
    have storedZero := stored 0
    simp at leftZero rightZero boundaryZero storedZero last
    simp [outputValueWith, digitValue, leftZero, rightZero, boundaryZero, storedZero, last,
      guard, bind, Option.bind, pure]
  | cons pair tail ih =>
    obtain ⟨a,b⟩ := pair
    cases digits with
    | nil => simp at width
    | cons digit rest =>
      have shiftIndex (i : Nat) : x + 1 + (i : Int) = x + (i + 1 : Nat) := by omega
      have tailValue := ih (x+1) rest (by simpa using width)
        (fun i => by simpa [shiftIndex] using left (i+1))
        (fun i => by simpa [shiftIndex] using right (i+1))
        (fun i => by simpa [shiftIndex] using boundary (i+1))
        (fun i => by simpa [shiftIndex] using stored (i+1))
        (by simpa [shiftIndex, Nat.add_comm] using last)
      have headLeft : InkDecimal.read board x 0 = some (digitGlyph a) := by simpa using left 0
      have headRight : InkDecimal.read board x (-2) = some (digitGlyph b) := by simpa using right 0
      have mark : InkDecimal.read board x 5 = none := by simpa using boundary 0
      have headDigit : InkDecimal.read board x (-1) = some (digitGlyph digit) := by simpa using stored 0
      rw [List.length_cons, outputValueWith, tailValue]
      cases decode (carryGlyph carry) <;>
        simp [headLeft, headRight, mark, headDigit, _root_.guard, glyph, a.isLt, b.isLt,
          digit.isLt, bind, Option.bind, pure, digitValue, Nat.pow_succ, Nat.mul_add,
          Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

/-- The complement sweep writes the low digits and terminal carry for either operand order. -/
theorem complement_runs (input : Nat × Nat) :
    let width := (decimalColumns input.1 input.2).length
    ∃ (output : Board limits) (digits : List Digit) (carry : Carry),
      (∀ (suffix : Code limits) (fuel : Nat) (final : Board limits) (trace : Trace (Code limits)),
        6 ≤ fuel → eval fuel suffix output = some ((final,true),trace) →
        ∃ combined, eval (width + fuel + 2) (append program suffix) (displayOperands input) =
          some ((final,true),combined)) ∧
      digits.length = width ∧ output.pos = ((width : Int), 0) ∧
      (∀ z : Int, z < 0 → InkDecimal.read output z (-1) = none) ∧
      (∀ i : Nat, InkDecimal.read output i (-1) = (digits[i]?).map digitGlyph) ∧
      InkDecimal.read output width 2 = some (carryGlyph carry) ∧
      (∀ z : Int, InkDecimal.read output z (-3) = none) ∧
      (∀ decode : Option (Glyph limits) → Option Nat, outputValueWith (-2) decode output 0 width =
        (decode (some (carryGlyph carry))).map (fun high => digitValue digits + 10 ^ width * high)) ∧
      input.2 + digitValue digits + 10 ^ width * carry.val = input.1 + 10 ^ width := by
  let cols := decimalColumns input.1 input.2
  obtain ⟨output, ran, digits, carry, width, stored, last, equation, cursor, preserved⟩ :=
    sweep_runs cols _ 0 1 (display_ready cols)
  have operands := decimalColumns_values input.1 input.2
  refine ⟨output, digits, carry, ?_, width, by simpa using cursor, ?_,
    by simpa using stored, by simpa using last, ?_, ?_, ?_⟩
  · intro suffix fuel final trace enough finished
    obtain ⟨combined, continued⟩ := ran suffix fuel final trace enough finished
    have seed : fill initialCarryTable (displayOperands input) = some (initialized cols) := rfl
    refine ⟨lookup initialCarryTable :: combined, ?_⟩
    change eval ((cols.length + fuel + 1) + 1) (append program suffix) (displayOperands input) = _
    change eval ((cols.length + fuel + 1) + 1)
      (.inferAt initialCarryTable (.sweep hasColumn complementColumn suffix)) (displayOperands input) = _
    rw [eval, seed]
    simp [continued, bind, Option.bind, pure]
  · intro z negative
    rw [preserved z (-1) (by simp [SweepWrites]; omega)]
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, InkDecimal.displayRows, negative]
  · intro z
    rw [preserved z (-3) (by simp [SweepWrites])]
    rw [read_initialized]
    simp [InkDecimal.read, displayRows, InkDecimal.displayRows]
  · intro decode
    apply decode_columns output 0 cols digits carry width
    · intro i
      rw [preserved _ _ (by simp [SweepWrites])]
      exact (display_ready cols).left i
    · intro i
      rw [preserved _ _ (by simp [SweepWrites])]
      exact (display_ready cols).right i
    · intro i
      rw [preserved _ _ (by simp [SweepWrites]), read_initialized]
      have nonnegative : ¬ (i : Int) < 0 := by omega
      simp [InkDecimal.read, displayRows, InkDecimal.displayRows, nonnegative]
    · exact stored
    · exact last
  · simp only [cols, operands.1, operands.2] at equation
    change input.2 + 1 + digitValue digits + _ = input.1 + 1 + _ at equation
    omega

theorem digitValue_lt (digits : List Digit) : digitValue digits < 10 ^ digits.length := by
  induction digits with
  | nil => decide
  | cons digit rest ih =>
    have bound := digit.isLt
    simp only [digitValue, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (10 ^ rest.length) 10]
    omega

/-- Every nonnegative difference is computed with the same finite code at every width. -/
theorem solves_subtraction (input : SubtractInput) :
    ∃ output trace, eval ((decimalColumns input.val.1 input.val.2).length + 8) program
      (display input) = some ((output, true), trace) ∧
      readout output = some (input.val.1 - input.val.2) := by
  obtain ⟨output, digits, carry, ran, width, cursor, _, _, _, _, value, equation⟩ :=
    complement_runs input.val
  have positive : 0 < (decimalColumns input.val.1 input.val.2).length := by
    rw [decimalColumns]
    split <;> simp
  have bound := digitValue_lt digits
  rw [width] at bound
  have carryOne : carry.val = 1 := by
    have valid := input.property
    have carryBound := carry.isLt
    by_cases one : carry.val = 1
    · exact one
    · have zero : carry.val = 0 := by omega
      simp [zero] at equation
      omega
  have correct : digitValue digits = input.val.1 - input.val.2 := by
    simp [carryOne] at equation
    omega
  obtain ⟨trace, swept⟩ := ran .stop 6 output [] (by decide) rfl
  have unchanged : append program .stop = program := by rfl
  refine ⟨output, trace, by simpa [unchanged, Nat.add_assoc, display] using swept, ?_⟩
  simpa [readout, cursor, positive, terminal, glyph, carryOne, correct] using value terminal

/-- Cold study binds the complement lookup and all four lookups of the addition column. -/
theorem subtraction_cold {mastered : Code limits → Prop} :
    Achievable weights mastered program 213 105 :=
  ⟨program, Procedure.Equivalent.refl _,
    .lookup (.sweep (.lookup (.lookup finish_cold)) .stop)⟩

private theorem addition_suffix_invoked :
    ∃ out board, (SweepHead
      (fun seeded => ∃ input, Completed program input ∧ fill initialCarryTable input = some seeded)
      hasColumn complementColumn board ∧ sees board hasColumn = true) ∧
      fill complementTable board = some out := by
  let input : SubtractInput := ⟨(0,0), by decide⟩
  let seeded := initialized [(0,0)]
  obtain ⟨output, trace, ran, _⟩ := solves_subtraction input
  have initializedEntry : fill initialCarryTable (display input) = some seeded := by
    change fill initialCarryTable (displayRows (decimalColumns 0 0)) = some seeded
    have single : decimalColumns 0 0 = [(0,0)] := by rw [decimalColumns]; rfl
    rw [single]
    rfl
  have filled : (fill complementTable seeded).isSome = true := by decide +kernel
  obtain ⟨out, same⟩ := Option.isSome_iff_exists.mp filled
  exact ⟨out, seeded, ⟨.entry ⟨display input, completed_of_eval ran, initializedEntry⟩,
    by decide +kernel⟩, same⟩

/-- The prepared addition column removes its binding work inside the subtraction sweep. -/
theorem subtraction_after_addition_column {mastered : Code limits → Prop}
    (known : Available mastered InkDecimal.column) :
    Achievable weights mastered program 35 14 := by
  refine ⟨program, Procedure.Equivalent.refl _,
    .lookup (.sweep (.lookup
      (.reuse addition_suffix_invoked known .stop)) .stop)⟩

end Grade4.InkSubtract
