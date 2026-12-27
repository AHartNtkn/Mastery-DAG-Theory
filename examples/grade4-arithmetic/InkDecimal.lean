import InkPreparation
import Repertoire
import Suite

/-! Decimal addition on an oriented Ink board, with the least significant column at the cursor. -/

set_option autoImplicit false

namespace Grade4.InkDecimal
open Ink

abbrev Digit := Fin 10
abbrev Carry := Fin 2
abbrev limits : Limits := ⟨20, 4, 3, 100⟩

abbrev offset (x y : Int) (bound : x.natAbs ≤ 4 ∧ y.natAbs ≤ 4 := by decide) :
    Offset limits := ⟨(x,y), bound⟩

abbrev leftPort := offset 0 0
abbrev rightPort := offset 0 1
private abbrev carryPort := offset 0 2
abbrev pairPort := offset 0 3
private abbrev totalPort := offset 0 4
private abbrev digitPort := offset 0 (-1)
private abbrev nextCarryPort := offset 1 2
private abbrev forward : UnitStep := ⟨(1,0), by decide +kernel⟩

def glyph {n : Nat} (bound : n ≤ 20) (x : Fin n) : Glyph limits :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt bound⟩

def pairSum (a b : Digit) : Fin 19 := ⟨a.val + b.val, by omega⟩
def columnSum (p : Fin 19) (c : Carry) : Fin 20 := ⟨p.val + c.val, by omega⟩
def lowDigit (s : Fin 20) : Digit := ⟨s.val % 10, by omega⟩
def highCarry (s : Fin 20) : Carry := ⟨s.val / 10, by omega⟩

def unaryRows {n m : Nat} (hn : n ≤ 20) (hm : m ≤ 20)
    (apply : Fin n → Fin m) : List (Row limits) :=
  (List.finRange m).flatMap fun output => (List.finRange n).filterMap fun x =>
    if apply x = output then some (glyph hm output, [glyph hn x]) else none

def binaryRows {n m k : Nat} (hn : n ≤ 20) (hm : m ≤ 20) (hk : k ≤ 20)
    (apply : Fin n → Fin m → Fin k) : List (Row limits) :=
  (List.finRange k).flatMap fun output => (List.finRange n).flatMap fun a =>
    (List.finRange m).filterMap fun b =>
      if apply a b = output then some (glyph hk output, [glyph hn a, glyph hm b]) else none

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def pairTable : Table limits :=
  ⟨pairPort, [leftPort,rightPort], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) pairSum, by decide, by decide +kernel⟩

private def totalTable : Table limits :=
  ⟨totalPort, [carryPort,pairPort], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) (fun c p => columnSum p c),
    by decide, by decide +kernel⟩

private def digitTable : Table limits :=
  ⟨digitPort, [totalPort], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) lowDigit, by decide, by decide +kernel⟩

private def carryTable : Table limits :=
  ⟨nextCarryPort, [totalPort], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) highCarry, by decide, by decide +kernel⟩

/-- The ordinary addition facts for two input digits. -/
def digitFacts : Code limits := .inferAt pairTable .stop

def finishColumn : Code limits :=
  .inferAt totalTable (.inferAt digitTable (.inferAt carryTable (.move forward .stop)))

/-- Read the two digits and carry, write the output digit and next carry, and advance. -/
def column : Code limits := .inferAt pairTable finishColumn

abbrev hasColumn : Sensor limits := .occupied leftPort

/-- Repeat column addition until the first missing input column. -/
def program : Code limits := .sweep hasColumn column .stop

private theorem glyph_injective {n : Nat} (bound : n ≤ 20) {a b : Fin n}
    (equal : glyph bound a = glyph bound b) : a = b :=
  Fin.ext (congrArg (fun x : Glyph limits => x.val) equal)

private theorem unary_mem {n m : Nat} {hn : n ≤ 20} {hm : m ≤ 20}
    {apply : Fin n → Fin m} {row : Row limits} :
    row ∈ unaryRows hn hm apply ↔ ∃ a, (glyph hm (apply a), [glyph hn a]) = row := by
  unfold unaryRows
  constructor
  · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    rintro ⟨out, a, h⟩
    split at h
    · subst out
      exact ⟨a, Option.some.inj h⟩
    · contradiction
  · rintro ⟨a, rfl⟩
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨apply a, a, by simp⟩

theorem binary_mem {n m k : Nat} {hn : n ≤ 20} {hm : m ≤ 20} {hk : k ≤ 20}
    {apply : Fin n → Fin m → Fin k} {row : Row limits} :
    row ∈ binaryRows hn hm hk apply ↔
      ∃ a b, (glyph hk (apply a b), [glyph hn a, glyph hm b]) = row := by
  unfold binaryRows
  constructor
  · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    rintro ⟨out, a, b, h⟩
    split at h
    · subst out
      exact ⟨a, b, Option.some.inj h⟩
    · contradiction
  · rintro ⟨a, b, rfl⟩
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨apply a b, a, b, by simp⟩

def write (board : Board limits) (target : Offset limits) (value : Glyph limits) :
    Board limits :=
  { board with ink := fun site => if site = shift board.pos target.val then some value else board.ink site }


/-- Each ordered pair of decimal digits has exactly its sum row. -/
theorem pair_mem {row : Row limits} :
    row ∈ pairTable.rows ↔
      ∃ a b : Digit, (glyph (by decide) (pairSum a b),
        [glyph (by decide) a, glyph (by decide) b]) = row := binary_mem

private theorem fill_of_row {table : Table limits} {board : Board limits}
    {cue : List (Glyph limits)} {value : Glyph limits}
    (fresh : sample board table.target = none)
    (read : table.inputs.mapM (sample board) = some cue)
    (present : (value, cue) ∈ table.rows)
    (functional : ∀ other, (other, cue) ∈ table.rows → other = value) :
    fill table board = some (write board table.target value) := by
  let matching := (table.rows.filter fun row => cue == row.2).map Prod.fst
  have member : value ∈ matching := by
    apply List.mem_map.mpr
    exact ⟨(value,cue), List.mem_filter.mpr ⟨present, by simp⟩, rfl⟩
  have unique : ∀ other ∈ matching, other = value := by
    intro other found
    obtain ⟨⟨out, inputs⟩, filtered, rfl⟩ := List.mem_map.mp found
    obtain ⟨inRows, same⟩ := List.mem_filter.mp filtered
    have eq : cue = inputs := by simpa using same
    exact functional out (eq ▸ inRows)
  have agreed : unanimous matching = some value := by
    cases layout : matching with
    | nil => simp [layout] at member
    | cons head rest =>
      have same := unique head (by simp [layout])
      subst head
      simp only [unanimous, List.all_eq_true, beq_iff_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
      intro a found
      exact unique a (by simp [layout, found])
  simp [fill, fresh, read, guard, bind, pure, Option.bind, write]
  rw [show unanimous ((table.rows.filter fun row => cue == row.2).map Prod.fst) = some value from agreed]

theorem unary_fill {n m : Nat} {hn : n ≤ 20} {hm : m ≤ 20} {apply : Fin n → Fin m}
    {table : Table limits} {board : Board limits} {a : Fin n}
    (rows : table.rows = unaryRows hn hm apply)
    (fresh : sample board table.target = none)
    (read : table.inputs.mapM (sample board) = some [glyph hn a]) :
    fill table board = some (write board table.target (glyph hm (apply a))) := by
  refine fill_of_row fresh read (rows ▸ unary_mem.mpr ⟨a, rfl⟩) ?_
  intro b member
  rw [rows] at member
  obtain ⟨x, eq⟩ := unary_mem.mp member
  obtain ⟨rfl, same⟩ := Prod.mk.inj eq
  have : x = a := glyph_injective hn (List.cons.inj same).1
  subst x
  rfl

theorem binary_fill {n m k : Nat} {hn : n ≤ 20} {hm : m ≤ 20} {hk : k ≤ 20}
    {apply : Fin n → Fin m → Fin k} {table : Table limits} {board : Board limits}
    {a : Fin n} {b : Fin m}
    (rows : table.rows = binaryRows hn hm hk apply)
    (fresh : sample board table.target = none)
    (read : table.inputs.mapM (sample board) = some [glyph hn a, glyph hm b]) :
    fill table board = some (write board table.target (glyph hk (apply a b))) := by
  refine fill_of_row fresh read (rows ▸ binary_mem.mpr ⟨a, b, rfl⟩) ?_
  intro out member
  rw [rows] at member
  obtain ⟨x, y, eq⟩ := binary_mem.mp member
  obtain ⟨rfl, same⟩ := Prod.mk.inj eq
  have : x = a := glyph_injective hn (List.cons.inj same).1
  have : y = b := glyph_injective hm (List.cons.inj (List.cons.inj same).2).1
  subst x
  subst y
  rfl

def read (board : Board limits) (x y : Int) : Option (Glyph limits) :=
  board.ink (x,y)

theorem pair_fills (board : Board limits) (x : Int) (a b : Digit)
    (here : board.pos = (x,0))
    (left : read board x 0 = some (glyph (by decide) a))
    (right : read board x 1 = some (glyph (by decide) b))
    (fresh : read board x 3 = none) :
    fill pairTable board = some (write board pairPort (glyph (by decide) (pairSum a b))) := by
  apply binary_fill rfl
  · simpa [sample, shift, pairTable, here, read] using fresh
  · change (do let l ← sample board leftPort; let r ← sample board rightPort; some [l,r]) = _
    have l : sample board leftPort = some (glyph (by decide) a) := by
      simpa [sample, shift, here, read] using left
    have r : sample board rightPort = some (glyph (by decide) b) := by
      simpa [sample, shift, here, read] using right
    rw [l, r]
    rfl

def updatedColumn (board : Board limits) (a b : Digit) (c : Carry) : Board limits :=
  let pair := write board pairPort (glyph (by decide) (pairSum a b))
  let total := columnSum (pairSum a b) c
  let summed := write pair totalPort (glyph (by decide) total)
  let digit := write summed digitPort (glyph (by decide) (lowDigit total))
  let carried := write digit nextCarryPort (glyph (by decide) (highCarry total))
  { carried with pos := shift carried.pos forward.val }

theorem column_runs (board : Board limits) (x : Int) (a b : Digit) (c : Carry)
    (here : board.pos = (x,0))
    (left : read board x 0 = some (glyph (by decide) a))
    (right : read board x 1 = some (glyph (by decide) b))
    (incoming : read board x 2 = some (glyph (by decide) c))
    (pairFresh : read board x 3 = none)
    (totalFresh : read board x 4 = none)
    (digitFresh : read board x (-1) = none)
    (carryFresh : read board (x + 1) 2 = none)
    (fuel : Nat) :
    eval (fuel + 6) column board =
      some ((updatedColumn board a b c, true), outline column) := by
  let sum := columnSum (pairSum a b) c
  let pair := write board pairPort (glyph (by decide) (pairSum a b))
  let total := write pair totalPort (glyph (by decide) sum)
  let digit := write total digitPort (glyph (by decide) (lowDigit sum))
  have pairRan : fill pairTable board = some pair := pair_fills board x a b here left right pairFresh
  have totalRan : fill totalTable pair = some total := by
    apply binary_fill (apply := fun c p => columnSum p c) rfl
    · simpa [sample, shift, totalTable, here, pair, write, read] using totalFresh
    · simp [sample, shift, totalTable, here, pair, write, List.mapM, List.mapM.loop, show board.ink (x,2) = _ from incoming]
  have digitRan : fill digitTable total = some digit := by
    apply unary_fill rfl
    · simpa [sample, shift, digitTable, here, total, pair, write, read] using digitFresh
    · simp [sample, shift, digitTable, here, total, pair, write, List.mapM, List.mapM.loop]
  have carryRan : fill carryTable digit =
      some (write digit nextCarryPort (glyph (by decide) (highCarry sum))) := by
    apply unary_fill rfl
    · simpa [sample, shift, carryTable, here, digit, total, pair, write, read] using carryFresh
    · simp [sample, shift, carryTable, here, digit, total, pair, write, List.mapM, List.mapM.loop]
  simp only [column, finishColumn, eval, pairRan, bind, Option.bind, totalRan, digitRan,
    carryRan, pure]
  rfl

abbrev Columns := List (Digit × Digit)

abbrev digitGlyph (d : Digit) : Glyph limits := glyph (by decide) d
abbrev carryGlyph (c : Carry) : Glyph limits := glyph (by decide) c

/-- The positional value of one of the two digit rows. -/
def inputValue (select : Digit × Digit → Digit) : Columns → Nat
  | [] => 0
  | next :: remaining => (select next).val + 10 * inputValue select remaining

/-- Decode the output over the occupied input columns and interpret the terminal carry. -/
def outputValueWith (rightRow : Int) (terminal : Option (Glyph limits) → Option Nat)
    (board : Board limits) : Int → Nat → Option Nat
  | x, 0 => do
    guard (read board x 5 == some 19)
    guard ((read board x 0).isNone && (read board x rightRow).isNone && (read board x (-1)).isNone)
    terminal (read board x 2)
  | x, n + 1 => do
    guard ((read board x 5).isNone)
    let left ← read board x 0
    let right ← read board x rightRow
    let digit ← read board x (-1)
    guard (left.val < 10 && right.val < 10 && digit.val < 10)
    let higher ← outputValueWith rightRow terminal board (x + 1) n
    pure (digit.val + 10 * higher)

private def decodeAdditionCarry : Option (Glyph limits) → Option Nat
  | none => none
  | some carry => if carry.val < 2 then some carry.val else none

/-- Decode the written sum, including the final binary carry. -/
def outputValue := outputValueWith 1 decodeAdditionCarry

structure Ready (board : Board limits) (x : Int) (cols : Columns) (carry : Carry) : Prop where
  cursor : board.pos = (x,0)
  boundary : ∀ i : Nat, read board (x + i) 5 = if i = cols.length then some 19 else none
  left : ∀ i : Nat, read board (x + i) 0 = (cols[i]?).map (fun d => digitGlyph d.1)
  right : ∀ i : Nat, read board (x + i) 1 = (cols[i]?).map (fun d => digitGlyph d.2)
  incoming : read board x 2 = some (carryGlyph carry)
  carryFresh : ∀ i : Nat, read board (x + (i + 1 : Nat)) 2 = none
  pairFresh : ∀ i : Nat, read board (x + i) 3 = none
  totalFresh : ∀ i : Nat, read board (x + i) 4 = none
  digitFresh : ∀ i : Nat, read board (x + i) (-1) = none

theorem read_updated (board : Board limits) (x z y : Int) (a b : Digit) (c : Carry)
    (here : board.pos = (x,0)) :
    let p := pairSum a b
    let s := columnSum p c
    read (updatedColumn board a b c) z y =
      if (z,y) = (x + 1,2) then some (carryGlyph (highCarry s))
      else if (z,y) = (x,-1) then some (digitGlyph (lowDigit s))
      else if (z,y) = (x,4) then some (glyph (by decide) s)
      else if (z,y) = (x,3) then some (glyph (by decide) p)
      else read board z y := by
  simp [read, updatedColumn, write, shift, here]

private theorem ready_after (board : Board limits) (x : Int) (a b : Digit) (c : Carry)
    (tail : Columns) (ready : Ready board x ((a,b) :: tail) c) :
    Ready (updatedColumn board a b c) (x + 1) tail (highCarry (columnSum (pairSum a b) c)) := by
  have shiftIndex (i : Nat) : x + 1 + (i : Int) = x + (i + 1 : Nat) := by omega
  constructor
  · simp [updatedColumn, write, shift, ready.cursor]
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor, shiftIndex]
    simpa using ready.boundary (i + 1)
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor, shiftIndex]
    simpa using ready.left (i + 1)
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor, shiftIndex]
    simpa using ready.right (i + 1)
  · simp [read_updated board x _ _ a b c ready.cursor]
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor]
    have ne : x + 1 + ((i : Int) + 1) ≠ x + 1 := by omega
    have atNext : x + 1 + ((i : Int) + 1) = x + ((i : Int) + 1 + 1) := by omega
    have ne' : (i : Int) + 1 + 1 ≠ 1 := by omega
    simpa [ne, ne', atNext] using ready.carryFresh (i + 1)
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.pairFresh (i + 1)
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.totalFresh (i + 1)
  · intro i
    rw [read_updated board x _ _ a b c ready.cursor]
    have ne : x + ((i : Int) + 1) ≠ x := by omega
    simpa [shiftIndex, ne] using ready.digitFresh (i + 1)

private theorem sweep_runs_with_ticks (cols : Columns) (board : Board limits) (x : Int) (c : Carry)
    (ready : Ready board x cols c) :
    ∃ output trace, eval (cols.length + 6) program board = some ((output, true), trace) ∧
      outputValue output x cols.length = some (inputValue Prod.fst cols + inputValue Prod.snd cols + c.val) ∧
      output.pos = (x + (cols.length : Int), 0) ∧
      (∀ z y : Int, z < x → read output z y = read board z y) ∧
      (trace.map SkillModel.Moment.ticks).sum = 18 * cols.length + 2 := by
  induction cols generalizing board x c with
  | nil =>
    have unset : sample board leftPort = none := by
      simpa [sample, shift, ready.cursor, read] using ready.left 0
    refine ⟨board, [test hasColumn column], ?_, ?_, by simpa using ready.cursor, fun _ _ _ => rfl, rfl⟩
    · simp [program, eval, sees, unset, bind, Option.bind, pure]
    · have left : read board x 0 = none := by simpa using ready.left 0
      have right : read board x 1 = none := by simpa using ready.right 0
      have blank : read board x (-1) = none := by simpa using ready.digitFresh 0
      have marker : read board x 5 = some 19 := by simpa using ready.boundary 0
      simp [outputValue, outputValueWith, decodeAdditionCarry, inputValue, ready.incoming, left, right, blank, marker, glyph, guard, bind, Option.bind, pure, c.isLt]
  | cons pair tail ih =>
    obtain ⟨a,b⟩ := pair
    let next := updatedColumn board a b c
    let s := columnSum (pairSum a b) c
    let keep := highCarry s
    have guard : sees board hasColumn = true := by
      have digit : sample board leftPort = some (digitGlyph a) := by
        simpa [sample, shift, ready.cursor, read] using ready.left 0
      simp [sees, digit]
    have ran := column_runs board x a b c ready.cursor
      (by simpa using ready.left 0) (by simpa using ready.right 0) ready.incoming
      (by simpa using ready.pairFresh 0) (by simpa using ready.totalFresh 0)
      (by simpa using ready.digitFresh 0) (by simpa using ready.carryFresh 0) tail.length
    obtain ⟨output, trace, rest, value, cursor, preserved, ticks⟩ :=
      ih next (x + 1) keep (ready_after board x a b c tail ready)
    refine ⟨output, test hasColumn column :: (inside hasColumn column (outline column) ++
      resumeAt hasColumn column :: trace), ?_, ?_, ?_, ?_, ?_⟩
    · change eval (tail.length + 6 + 1) program board = _
      change eval (tail.length + 6) column board = some ((next, true), outline column) at ran
      unfold program at rest
      rw [program, eval]
      simp only [guard, ite_true, ran, bind, Option.bind]
      rw [rest]
      rfl
    · have written : read output x (-1) = some (digitGlyph (lowDigit s)) := by
        rw [preserved x (-1) (by omega)]
        simp [next, read_updated board x x (-1) a b c ready.cursor, s]
      have left : read output x 0 = some (digitGlyph a) := by
        rw [preserved x 0 (by omega)]
        have start : read board x 0 = some (digitGlyph a) := by simpa using ready.left 0
        simpa [next, read_updated board x x 0 a b c ready.cursor] using start
      have right : read output x 1 = some (digitGlyph b) := by
        rw [preserved x 1 (by omega)]
        have start : read board x 1 = some (digitGlyph b) := by simpa using ready.right 0
        simpa [next, read_updated board x x 1 a b c ready.cursor] using start
      have marker : read output x 5 = none := by
        rw [preserved x 5 (by omega)]
        have start : read board x 5 = none := by simpa using ready.boundary 0
        simpa [next, read_updated board x x 5 a b c ready.cursor] using start
      unfold outputValue at value
      simp [outputValue, outputValueWith, written, left, right, value, inputValue, marker, glyph, a.isLt, b.isLt,
        (lowDigit s).isLt, bind, Option.bind, pure]
      change some _ = some _
      apply congrArg some
      change s.val % 10 + 10 * (inputValue Prod.fst tail + inputValue Prod.snd tail + s.val / 10) =
        a.val + 10 * inputValue Prod.fst tail + (b.val + 10 * inputValue Prod.snd tail) + c.val
      have total : s.val = a.val + b.val + c.val := rfl
      omega
    · rw [cursor]
      congr 1
      simp
      omega
    · intro z y west
      rw [preserved z y (by omega)]
      have different : z ≠ x := by omega
      have beyond : z ≠ x + 1 := by omega
      simp [next, read_updated board x z y a b c ready.cursor, different, beyond]
    · change 2 + (4 + (4 + (3 + (3 + (1 + (1 +
          (trace.map SkillModel.Moment.ticks).sum)))))) = _
      rw [ticks]
      simp
      omega

theorem sweep_runs (cols : Columns) (board : Board limits) (x : Int) (c : Carry)
    (ready : Ready board x cols c) :
    ∃ output trace, eval (cols.length + 6) program board = some ((output, true), trace) ∧
      outputValue output x cols.length = some (inputValue Prod.fst cols + inputValue Prod.snd cols + c.val) ∧
      output.pos = (x + (cols.length : Int), 0) ∧
      ∀ z y : Int, z < x → read output z y = read board z y := by
  obtain ⟨output, trace, ran, value, cursor, preserved, _⟩ :=
    sweep_runs_with_ticks cols board x c ready
  exact ⟨output, trace, ran, value, cursor, preserved⟩

def units (n : Nat) : Digit := ⟨n % 10, by omega⟩

/-- Pair the digits of the two operands, padding the shorter row with zeros. -/
def decimalColumns (a b : Nat) : Columns :=
  if a < 10 ∧ b < 10 then [(units a, units b)]
  else (units a, units b) :: decimalColumns (a / 10) (b / 10)
termination_by a + b
decreasing_by omega

theorem decimalColumns_positive (input : Nat × Nat) :
    0 < (decimalColumns input.1 input.2).length := by
  rw [decimalColumns]
  split <;> simp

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

/-- Read the output row for the displayed width, including the carry beyond it. -/
def readout (output : Board limits) : Option Nat :=
  if output.pos.2 = 0 ∧ 0 < output.pos.1 then
    outputValue output 0 output.pos.1.toNat
  else none

private theorem display_ready (cols : Columns) : Ready (displayRows cols) 0 cols 0 := by
  constructor
  · rfl
  · intro i
    simp (disch := omega) [read, displayRows]
    omega
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega
  · rfl
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega
  · intro i
    simp (disch := omega) [read, displayRows]
    try omega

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

/-- The carrying sweep reads and solves every nonempty display of decimal columns. -/
theorem solves_rows (cols : Columns) (positive : 0 < cols.length) :
    ∃ output trace, eval (cols.length + 6) program (displayRows cols) = some ((output, true), trace) ∧
      readout output = some (inputValue Prod.fst cols + inputValue Prod.snd cols) ∧
      (trace.map SkillModel.Moment.ticks).sum = 18 * cols.length + 2 := by
  obtain ⟨output, trace, ran, value, cursor, _, ticks⟩ :=
    sweep_runs_with_ticks _ _ _ _ (display_ready cols)
  exact ⟨output, trace, ran, by simpa [readout, cursor, positive] using value, ticks⟩

/-- The canonical decimal worksheet determines both operands. -/
theorem display_injective {first second : Nat × Nat} (same : display first = display second) :
    first = second := by
  have columns := displayRows_injective same
  have firstValues := decimalColumns_values first.1 first.2
  have secondValues := decimalColumns_values second.1 second.2
  rw [columns] at firstValues
  exact Prod.ext (firstValues.1.symm.trans secondValues.1)
    (firstValues.2.symm.trans secondValues.2)

/-- The same finite Ink program solves the frozen addition task at every input width. -/
theorem solves_addition (input : Nat × Nat) :
    ∃ output trace, eval ((decimalColumns input.1 input.2).length + 6) program (display input) =
      some ((output, true), trace) ∧ readout output = some (input.1 + input.2) := by
  have operands := decimalColumns_values input.1 input.2
  obtain ⟨output, trace, ran, value, _⟩ := solves_rows _ (decimalColumns_positive input)
  exact ⟨output, trace, ran, by simpa [operands.1, operands.2] using value⟩

/-- An accepted submission decodes to a number satisfying the frozen addition predicate. -/
def task : Contracts.Task (Nat × Nat) (Option Nat) :=
  (Suite.tasks .add).decoded

/-- The task accepts exactly the present readout equal to the mathematical sum. -/
theorem acceptance_iff (input : Nat × Nat) (result : Option Nat) :
    task.accepts input result ↔ result = some (input.1 + input.2) := by
  constructor
  · rintro ⟨answer, rfl, correct⟩
    exact congrArg some correct
  · intro valid
    exact ⟨_, valid, rfl⟩

theorem rejected_readout (input : Nat × Nat) (board : Board limits)
    (invalid : readout board = none) : ¬ task.accepts input (readout board) := by
  rw [invalid]
  exact (Suite.tasks .add).decoded_rejects_none input

private def uncarriedSubmission : Board limits :=
  let start := displayRows [(9,1), (9,0)]
  ⟨fun site =>
    if site = (0,-1) then some 10 else
    if site = (1,-1) then some 9 else
    if site = (2,2) then some 0 else start.ink site, (2,0)⟩

/-- A raw column sum of ten cannot serve as a decimal output digit. -/
theorem rejects_uncarried_submission :
    ¬ task.accepts (99, 1) (readout uncarriedSubmission) :=
  rejected_readout _ _ (by decide)

/-- The fixed Ink interface used for arithmetic assessment. -/
def ports (_ : Unit) : Contracts.Port task (Board limits) (Board limits) := ⟨display, readout⟩

open SkillModel Preparation Comparison Order
/-- No Ink programs have been acquired at entry. -/
def empty : MasteryState (Code limits) := fun _ => False

/-- Unit prices for the study comparison. -/
def weights : Weights := ⟨1, 1, 1, 1, 1, by decide⟩

private theorem facts_ne_column : digitFacts ≠ column := by
  intro same
  cases (Code.inferAt.inj same).2

/-- The supplied staged repertoire includes digit facts, a carrying column, and the complete sweep. -/
def staged : Repertoire limits := ⟨[digitFacts, column, program], by
  simp [digitFacts, column, program, finishColumn]⟩

/-- Direct study offers the whole carrying sweep from the start. -/
def direct : Repertoire limits := ⟨[program], by simp⟩

abbrev afterFacts := gain empty digitFacts
abbrev afterColumn := gain afterFacts column

private theorem facts_known : Available afterFacts digitFacts :=
  ⟨digitFacts, Or.inr rfl, Procedure.Equivalent.refl _⟩

private theorem column_known : Available afterColumn column :=
  ⟨column, Or.inr rfl, Procedure.Equivalent.refl _⟩

theorem finish_cold {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope finishColumn 89 41 := by
  exact .lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.lookup (Or.inl rfl) (.move .stop)))

private theorem column_cold {mastered : Code limits → Prop} {scope : Board limits → Prop} :
    Derives weights mastered scope column 193 103 :=
  .lookup (Or.inl rfl) finish_cold

theorem facts_acquirable : Achievable weights empty digitFacts 104 103 :=
  ⟨_, Procedure.Equivalent.refl _, .lookup (Or.inl rfl) .stop⟩

theorem completed_of_eval {code : Code limits} {board out : Board limits}
    {fuel : Nat} {trace : Trace (Code limits)}
    (ran : eval fuel code board = some ((out, true), trace)) :
    Completed code board := by
  obtain ⟨actions, labelled⟩ := Procedure.eval_iff_exists_actions.mp ran
  exact ⟨(out, true), actions, fuel, trace, labelled⟩

private theorem column_started : Completed column (display (0, 0)) := by
  have ready : Ready (display (0, 0)) 0 [(0,0)] 0 := by
    simpa [display, decimalColumns, units] using display_ready [(0,0)]
  apply completed_of_eval (column_runs _ 0 0 0 0 ready.cursor
    (by simpa using ready.left 0) (by simpa using ready.right 0) ready.incoming
    (by simpa using ready.pairFresh 0) (by simpa using ready.totalFresh 0)
    (by simpa using ready.digitFresh 0) (by simpa using ready.carryFresh 0) 0)

private theorem single_column (a b : Digit) : decimalColumns a.val b.val = [(a,b)] := by
  rw [decimalColumns]
  simp only [show a.val < 10 ∧ b.val < 10 from ⟨a.isLt, b.isLt⟩]
  simp [units, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem column_starts_digit_pair (a b : Digit) :
    Completed column (display (a.val, b.val)) := by
  have ready : Ready (display (a.val, b.val)) 0 [(a,b)] 0 := by
    simpa [display, single_column] using display_ready [(a,b)]
  exact completed_of_eval (column_runs _ 0 a b 0 ready.cursor
    (by simpa using ready.left 0) (by simpa using ready.right 0) ready.incoming
    (by simpa using ready.pairFresh 0) (by simpa using ready.totalFresh 0)
    (by simpa using ready.digitFresh 0) (by simpa using ready.carryFresh 0) 0)

theorem sweep_starts_digit_pair (a b : Digit) :
    SweepHead (Completed program) hasColumn column (display (a.val, b.val)) ∧
      sees (display (a.val, b.val)) hasColumn = true := by
  obtain ⟨output, trace, ran, _⟩ := solves_addition (a.val, b.val)
  exact ⟨.entry (completed_of_eval ran),
    by simp [sees, sample, shift, display, single_column, displayRows]⟩

theorem column_acquirable : Achievable weights afterFacts column 93 41 := by
  refine ⟨column, Procedure.Equivalent.refl _, ?_⟩
  exact .reuse ⟨_, column_started⟩ facts_known finish_cold

private theorem sweep_cold : Achievable weights empty program 197 105 :=
  ⟨program, Procedure.Equivalent.refl _, .sweep column_cold .stop⟩

private theorem sweep_starts :
    ∃ board, SweepHead (Completed program) hasColumn column board ∧ sees board hasColumn = true := by
  obtain ⟨output, trace, ran, _⟩ := solves_addition (0, 0)
  exact ⟨display (0, 0), .entry (completed_of_eval ran), by simp [sees, sample, shift, display, decimalColumns, displayRows]⟩

theorem sweep_acquirable : Achievable weights afterColumn program 19 5 := by
  refine ⟨program, Procedure.Equivalent.refl _, ?_⟩
  exact .sweep (.reuse sweep_starts column_known .stop) .stop

/-- Each successive staged step is ready under the actual repertoire semantics. -/
theorem staged_study :
    Repertoire.StudyReady weights staged empty ⟨digitFacts, 104, 103⟩ ∧
    Repertoire.StudyReady weights staged afterFacts ⟨column, 93, 41⟩ ∧
    Repertoire.StudyReady weights staged afterColumn ⟨program, 19, 5⟩ := by
  refine ⟨⟨fun _ h => h.elim, by simp [staged], id, facts_acquirable⟩,
    ⟨?_, by simp [staged], ?_, column_acquirable⟩,
    ⟨?_, by simp [staged], ?_, sweep_acquirable⟩⟩
  · rintro _ (false | rfl)
    · exact false.elim
    · simp [staged]
  · rintro (false | same)
    · exact false.elim
    · exact facts_ne_column same.symm
  · rintro _ ((false | rfl) | rfl)
    · exact false.elim
    · simp [staged]
    · simp [staged]
  · rintro ((false | same) | same)
    · exact false.elim
    · cases same
    · cases same

/-- Direct study is also ready, with its own certified charge. -/
theorem direct_study : Repertoire.StudyReady weights direct empty ⟨program, 197, 105⟩ :=
  ⟨fun _ h => h.elim, by simp [direct], id, sweep_cold⟩


abbrev directMastery := gain empty program
abbrev stagedMastery := gain afterColumn program

theorem direct_license :
    Licensed direct.curriculum () directMastery [[program]] := by
  have ideal : Ideal direct.toMasteryDAG directMastery := by
    simp [Ideal, direct, Repertoire.toMasteryDAG, directMastery, gain, empty]
  exact ⟨ideal, by simp [SkillModel.Available, direct, Repertoire.toMasteryDAG, Repertoire.curriculum,
    openCurriculum, directMastery, gain]⟩

private theorem staged_license :
    Licensed staged.curriculum () stagedMastery [[program]] := by
  have ideal : Ideal staged.toMasteryDAG stagedMastery := by
    simp [Ideal, staged, Repertoire.toMasteryDAG, stagedMastery, afterColumn, afterFacts, gain, empty, or_assoc]
  exact ⟨ideal, by simp [SkillModel.Available, staged, Repertoire.toMasteryDAG, Repertoire.curriculum,
    openCurriculum, stagedMastery, gain]⟩

/-- The same successful Ink execution is assessed in both repertoires. The two added
programs add two units of assessment time at the one open-cue retrieval. -/
theorem checked_calls (input : Nat × Nat) :
    ∃ directCharge stagedCharge,
      (direct.ops weights ports).call directMastery () [[program]] input = some directCharge ∧
      (staged.ops weights ports).call stagedMastery () [[program]] input = some stagedCharge ∧
      stagedCharge.time = directCharge.time + 2 := by
  obtain ⟨output, trace, ran, correct⟩ := solves_addition input
  have fired := (fire_iff (machine limits) (lawful limits) _ _ _ _).mpr ⟨_, ran⟩
  have played : play (machine limits) [[program]] (display input) =
      some (output, trace, [program]) := by simp [play, attempt, fired]
  have result (repertoire : Repertoire limits) (mastered : MasteryState (Code limits))
      (license : Licensed repertoire.curriculum () mastered [[program]]) :
      (repertoire.ops weights ports).call mastered () [[program]] input =
        some (assessCost (machine limits) weights repertoire.curriculum () mastered trace [program]) := by
    exact (exact_toPortCandidate_call (machine limits) weights repertoire.curriculum
      (fun _ : Unit => ()) ports (fun _ : Unit => empty)).mpr
        ⟨license, output, trace, [program], played, ⟨_, correct, rfl⟩, rfl⟩
  refine ⟨_, _, result direct directMastery direct_license, result staged stagedMastery staged_license, ?_⟩
  have one : rivalCount direct.curriculum () directMastery = 1 := by
    simp [rivalCount, rivals, direct, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG,
      directMastery, gain]
  have three : rivalCount staged.curriculum () stagedMastery = 3 := by
    simp [rivalCount, rivals, staged, Repertoire.curriculum, openCurriculum, Repertoire.toMasteryDAG,
      stagedMastery, afterColumn, afterFacts, gain]
  simp [assessCost, one, three, weights]


/-- Checked whole-path study charges under unit prices. The staged path trades
nineteen more units of investment for a peak two units lower than this direct path. -/
theorem checked_study_charges :
    Study SkillCost.orderedCost (direct.ops weights ports) [⟨program, 197, 105⟩]
      empty SkillCost.zero = some (directMastery, ⟨197, 105, 0, 0, 0⟩) ∧
    Study SkillCost.orderedCost (staged.ops weights ports)
      [⟨digitFacts, 104, 103⟩, ⟨column, 93, 41⟩, ⟨program, 19, 5⟩]
      empty SkillCost.zero = some (stagedMastery, ⟨216, 103, 0, 0, 0⟩) := by
  have first := (Repertoire.learn_eq_some_iff weights ports).mpr
    ⟨staged_study.1, rfl, rfl⟩
  have second := (Repertoire.learn_eq_some_iff weights ports).mpr
    ⟨staged_study.2.1, rfl, rfl⟩
  have third := (Repertoire.learn_eq_some_iff weights ports).mpr
    ⟨staged_study.2.2, rfl, rfl⟩
  have whole := (Repertoire.learn_eq_some_iff weights ports).mpr
    ⟨direct_study, rfl, rfl⟩
  constructor
  · simp only [study_cons, whole, Option.bind_some, study_nil]
    rfl
  · simp only [study_cons, first, second, third, Option.bind_some, study_nil]
    rfl

end Grade4.InkDecimal
