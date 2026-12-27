import InkBand

/-! The local facts and visible workspace of a long-multiplication column. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkMultiply
open Ink Ink.Procedure InkDecimal InkBand

abbrev multiplicandPort := offset 0 (-4)
abbrev accumulatorPort := offset 0 (-3)
abbrev carryPort := offset 0 (-2)
abbrev multiplierPort := offset 0 0
abbrev shiftedPort := offset 2 3
abbrev resultPort := offset 0 4
abbrev nextCarryPort := offset 2 (-2)
abbrev nextMultiplierPort := offset 2 0

private abbrev productLowPort := offset 1 (-4)
private abbrev productHighPort := offset 1 (-3)
abbrev partialSumPort := offset 0 (-1)
abbrev finalSumPort := offset 0 1
private abbrev partialLowPort := offset 1 (-2)
private abbrev partialCarryPort := offset 1 (-1)
private abbrev finalCarryPort := offset 1 0
private abbrev highPort := offset 1 1

def productLow (a b : Digit) : Digit := units (a.val * b.val)
def productHigh (a b : Digit) : Digit :=
  ⟨a.val * b.val / 10, by
    have := Nat.mul_le_mul (show a.val ≤ 9 by omega) (show b.val ≤ 9 by omega)
    omega⟩
def sumLow (a b : Digit) : Digit := units (a.val + b.val)
def sumHigh (a b : Digit) : Carry := highCarry ⟨a.val + b.val, by omega⟩
def bump (a : Carry) (b : Digit) : Digit := units (a.val + b.val)

private def unaryTable {n m : Nat} (hn : n ≤ 20) (hm : m ≤ 20)
    (target source : Offset limits) (distinct : target ≠ source)
    (fact : Fin n → Fin m) (bound : (unaryRows hn hm fact).length ≤ 100)
    (proper : (unaryRows hn hm fact).Pairwise (fun a b => (a.1 :: a.2) < (b.1 :: b.2)) ∧
      ∀ row ∈ unaryRows hn hm fact, row.2.length = 1) : Table limits :=
  ⟨target, [source], by simp, by simpa using distinct, by change 2 ≤ 3; decide, unaryRows hn hm fact,
    bound, proper⟩

private def binaryTable {n m k : Nat} (hn : n ≤ 20) (hm : m ≤ 20) (hk : k ≤ 20)
    (target first second : Offset limits)
    (ordered : first.val.1 < second.val.1 ∨
      (first.val.1 = second.val.1 ∧ first.val.2 < second.val.2))
    (distinct : ([target, first, second]).Nodup)
    (fact : Fin n → Fin m → Fin k) (bound : (binaryRows hn hm hk fact).length ≤ 100)
    (proper : (binaryRows hn hm hk fact).Pairwise (fun a b => (a.1 :: a.2) < (b.1 :: b.2)) ∧
      ∀ row ∈ binaryRows hn hm hk fact, row.2.length = 2) : Table limits :=
  ⟨target, [first, second], by simpa using ordered, distinct, by change 3 ≤ 3; decide,
    binaryRows hn hm hk fact, bound, proper⟩

def productLowFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) productLowPort multiplicandPort multiplierPort
    (by decide) (by decide) productLow (by decide) (by decide +kernel)

def productHighFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) productHighPort multiplicandPort multiplierPort
    (by decide) (by decide) productHigh (by decide) (by decide +kernel)

def partialSumFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) partialSumPort accumulatorPort productLowPort
    (by decide) (by decide) pairSum (by decide) (by decide +kernel)

def finalSumFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) finalSumPort carryPort partialLowPort
    (by decide) (by decide) pairSum (by decide) (by decide +kernel)

private def sumUnits (sum : Fin 19) : Digit := units sum.val
private def sumTens (sum : Fin 19) : Carry := ⟨sum.val/10, by omega⟩

def partialLowFacts : Table limits :=
  unaryTable (by decide) (by decide) partialLowPort partialSumPort
    (by decide) sumUnits (by decide) (by decide +kernel)

def partialCarryFacts : Table limits :=
  unaryTable (by decide) (by decide) partialCarryPort partialSumPort
    (by decide) sumTens (by decide) (by decide +kernel)

def resultFacts : Table limits :=
  unaryTable (by decide) (by decide) resultPort finalSumPort
    (by decide) sumUnits (by decide) (by decide +kernel)

def finalCarryFacts : Table limits :=
  unaryTable (by decide) (by decide) finalCarryPort finalSumPort
    (by decide) sumTens (by decide) (by decide +kernel)

def highFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) highPort productHighPort partialCarryPort
    (by decide) (by decide) (fun a b => bump b a) (by decide) (by decide +kernel)

def carryFacts : Table limits :=
  binaryTable (by decide) (by decide) (by decide) nextCarryPort finalCarryPort highPort
    (by decide) (by decide) bump (by decide) (by decide +kernel)

def shiftedCopy : Table limits :=
  unaryTable (by decide) (by decide) shiftedPort multiplicandPort (by decide) (id : Digit → Digit)
    (by decide) (by decide +kernel)

def multiplierCopy : Table limits :=
  unaryTable (by decide) (by decide) nextMultiplierPort multiplierPort (by decide) (id : Digit → Digit)
    (by decide) (by decide +kernel)

def placeTable (table : Table limits) (target : Offset limits) (inputs : List (Offset limits))
    (order : inputs.Pairwise (fun a b => a.val.1 < b.val.1 ∨ (a.val.1 = b.val.1 ∧ a.val.2 < b.val.2)))
    (distinct : (target :: inputs).Nodup) (widthEq : inputs.length = table.inputs.length) :
    Table limits :=
  ⟨target, inputs, order, distinct, widthEq ▸ table.small, table.rows, table.bounded,
    ⟨table.proper.1, fun row member => (table.proper.2 row member).trans widthEq.symm⟩⟩

inductive ColumnSpacing where
  | adjacent
  | interleaved

def ColumnSpacing.stride : ColumnSpacing → Int
  | .adjacent => 2
  | .interleaved => 4

def ColumnSpacing.relayY : ColumnSpacing → Int
  | .adjacent => 0
  | .interleaved => 2

def ColumnSpacing.bPort : ColumnSpacing → Offset limits
  | .adjacent => multiplierPort
  | .interleaved => offset 0 2

def ColumnSpacing.carryPort : ColumnSpacing → Offset limits
  | .adjacent => nextCarryPort
  | .interleaved => offset 4 (-2)

def ColumnSpacing.shiftPort : ColumnSpacing → Offset limits
  | .adjacent => shiftedPort
  | .interleaved => offset 4 3

def ColumnSpacing.echoPort : ColumnSpacing → Offset limits
  | .adjacent => nextMultiplierPort
  | .interleaved => offset 4 2

def ColumnSpacing.lowTable : ColumnSpacing → Table limits
  | .adjacent => productLowFacts
  | .interleaved => placeTable productLowFacts productLowPort [multiplicandPort,offset 0 2]
      (by decide) (by decide) rfl

def ColumnSpacing.highTable : ColumnSpacing → Table limits
  | .adjacent => productHighFacts
  | .interleaved => placeTable productHighFacts productHighPort [multiplicandPort,offset 0 2]
      (by decide) (by decide) rfl

def ColumnSpacing.carryTable : ColumnSpacing → Table limits
  | .adjacent => carryFacts
  | .interleaved => placeTable carryFacts (offset 4 (-2)) [finalCarryPort,highPort]
      (by decide) (by decide) rfl

def ColumnSpacing.shiftTable : ColumnSpacing → Table limits
  | .adjacent => shiftedCopy
  | .interleaved => placeTable shiftedCopy (offset 4 3) [multiplicandPort]
      (by decide) (by decide) rfl

def ColumnSpacing.echoTable : ColumnSpacing → Table limits
  | .adjacent => multiplierCopy
  | .interleaved => placeTable multiplierCopy (offset 4 2) [offset 0 2]
      (by decide) (by decide) rfl

def ColumnSpacing.advance : ColumnSpacing → Code limits
  | .adjacent => .move east (.move east .stop)
  | .interleaved => .move east (.move east (.move east (.move east .stop)))

private def ColumnSpacing.fuel : ColumnSpacing → Nat
  | .adjacent => 15
  | .interleaved => 17

/-- Write both digits of the elementary product in the column's working area. -/
def writeProduct (spacing : ColumnSpacing) : Code limits :=
  .inferAt spacing.lowTable (.inferAt spacing.highTable .stop)

/-- Add the accumulator and carry, then advance to the next column. -/
def finishColumn (spacing : ColumnSpacing) : Code limits :=
  .inferAt partialSumFacts (.inferAt partialLowFacts (.inferAt partialCarryFacts
    (.inferAt finalSumFacts (.inferAt resultFacts (.inferAt finalCarryFacts
    (.inferAt highFacts (.inferAt spacing.carryTable
    (.inferAt spacing.shiftTable (.inferAt spacing.echoTable spacing.advance)))))))))

/-- The same arithmetic writes at the ports fixed by the column spacing. -/
def columnFor (spacing : ColumnSpacing) : Code limits :=
  Preparation.append (writeProduct spacing) (finishColumn spacing)

def column : Code limits := columnFor .adjacent

def resultDigit (a b acc carry : Digit) : Digit := sumLow carry (sumLow acc (productLow a b))

def nextCarry (a b acc carry : Digit) : Digit :=
  bump (sumHigh carry (sumLow acc (productLow a b))) (bump (sumHigh acc (productLow a b)) (productHigh a b))

theorem column_value (a b acc carry : Digit) :
    (resultDigit a b acc carry).val + 10 * (nextCarry a b acc carry).val =
      a.val * b.val + acc.val + carry.val := by
  have productBound := Nat.mul_le_mul (show a.val ≤ 9 by omega) (show b.val ≤ 9 by omega)
  simp only [resultDigit, nextCarry, productHigh, productLow, sumLow, sumHigh, bump,
    units, highCarry]
  omega

/-- Fresh local writing sites, in the order the arithmetic uses them. -/
def targetsFor (spacing : ColumnSpacing) : List (Offset limits) :=
  [productLowPort, productHighPort, partialSumPort, partialLowPort, partialCarryPort,
    finalSumPort, resultPort, finalCarryPort, highPort, spacing.carryPort, spacing.shiftPort, spacing.echoPort]

def targets := targetsFor .adjacent

theorem target_shape_for (spacing : ColumnSpacing) (target : Offset limits) (member : target ∈ targetsFor spacing) :
    (target.val.1 = 0 ∧ (target.val.2 = 4 ∨ target.val.2 = -1 ∨ target.val.2 = 1)) ∨
    (target.val.1 = 1 ∧ -4 ≤ target.val.2 ∧ target.val.2 ≤ 1) ∨
    (target.val.1 = spacing.stride ∧ (target.val.2 = spacing.relayY ∨ target.val.2 = -2 ∨ target.val.2 = 3)) := by
  simp only [targetsFor, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst target <;> cases spacing <;> decide

theorem target_shape (target : Offset limits) (member : target ∈ targets) :
    (target.val.1 = 0 ∧ (target.val.2 = 4 ∨ target.val.2 = -1 ∨ target.val.2 = 1)) ∨
    (target.val.1 = 1 ∧ -4 ≤ target.val.2 ∧ target.val.2 ≤ 1) ∨
    (target.val.1 = 2 ∧ (target.val.2 = 0 ∨ target.val.2 = -2 ∨ target.val.2 = 3)) := by
  simp only [targets, targetsFor, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h <;> subst target <;> decide

private def marks (spacing : ColumnSpacing) (a b acc carry : Digit) : List (Offset limits × Glyph limits) :=
  [(productLowPort, digitGlyph (productLow a b)),
   (productHighPort, digitGlyph (productHigh a b)),
   (partialSumPort, glyph (by decide) (pairSum acc (productLow a b))),
   (partialLowPort, digitGlyph (sumLow acc (productLow a b))),
   (partialCarryPort, carryGlyph (sumHigh acc (productLow a b))),
   (finalSumPort, glyph (by decide) (pairSum carry (sumLow acc (productLow a b)))),
   (resultPort, digitGlyph (resultDigit a b acc carry)),
   (finalCarryPort, carryGlyph (sumHigh carry (sumLow acc (productLow a b)))),
   (highPort, digitGlyph (bump (sumHigh acc (productLow a b)) (productHigh a b))),
   (spacing.carryPort, digitGlyph (nextCarry a b acc carry)),
   (spacing.shiftPort, digitGlyph a),
   (spacing.echoPort, digitGlyph b)]

private def applyMarks (input : Board limits) (marks : List (Offset limits × Glyph limits)) :
    Board limits :=
  marks.foldl (fun board mark => write board mark.1 mark.2) input

private theorem pos_applyMarks (board : Board limits) (marks : List (Offset limits × Glyph limits)) :
    (applyMarks board marks).pos = board.pos := by
  induction marks generalizing board with
  | nil => rfl
  | cons mark rest ih =>
    exact ih (write board mark.1 mark.2)

private theorem sample_write (board : Board limits) (target source : Offset limits) (value : Glyph limits) :
    sample (write board target value) source = if source = target then some value else sample board source := by
  have distinct : shift board.pos source.val = shift board.pos target.val ↔ source = target := by
    constructor
    · intro same
      apply Subtype.ext
      obtain ⟨hx, hy⟩ := Prod.mk.inj same
      exact Prod.ext (by omega) (by omega)
    · rintro rfl
      rfl
  simp [sample, write, distinct]

private theorem sample_cols (spacing : ColumnSpacing) (board : Board limits) (a b acc carry : Digit)
    (source : sample board multiplicandPort = some (digitGlyph a))
    (multiplier : sample board spacing.bPort = some (digitGlyph b))
    (accumulator : sample board accumulatorPort = some (digitGlyph acc))
    (incoming : sample board carryPort = some (digitGlyph carry))
    (fresh : ∀ target ∈ targetsFor spacing, sample board target = none) :
    ∃ out acts, Runs (columnFor spacing) board (out, true) acts ∧
      out.ink = (applyMarks board (marks spacing a b acc carry)).ink ∧
      out.pos = shift board.pos (spacing.stride,0) := by
  let update := applyMarks board (marks spacing a b acc carry)
  let out : Board limits := {update with pos := shift board.pos (spacing.stride,0)}
  suffices ∃ trace, eval spacing.fuel (columnFor spacing) board = some ((out, true), trace) by
    obtain ⟨trace, ran⟩ := this
    obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
    exact ⟨out, actions, ⟨spacing.fuel, trace, labelled⟩, rfl, rfl⟩
  have blank1 := fresh productLowPort (by simp [targetsFor])
  have blank2 := fresh productHighPort (by simp [targetsFor])
  have blank3 := fresh partialSumPort (by simp [targetsFor])
  have blank4 := fresh partialLowPort (by simp [targetsFor])
  have blank5 := fresh partialCarryPort (by simp [targetsFor])
  have blank6 := fresh finalSumPort (by simp [targetsFor])
  have blank7 := fresh resultPort (by simp [targetsFor])
  have blank8 := fresh finalCarryPort (by simp [targetsFor])
  have blank9 := fresh highPort (by simp [targetsFor])
  have blank10 := fresh spacing.carryPort (by simp [targetsFor])
  have blank11 := fresh spacing.shiftPort (by simp [targetsFor])
  have blank12 := fresh spacing.echoPort (by simp [targetsFor])
  let w1 := write board productLowPort (digitGlyph (productLow a b))
  let w2 := write w1 productHighPort (digitGlyph (productHigh a b))
  let w3 := write w2 partialSumPort (glyph (by decide) (pairSum acc (productLow a b)))
  let w4 := write w3 partialLowPort (digitGlyph (sumLow acc (productLow a b)))
  let w5 := write w4 partialCarryPort (carryGlyph (sumHigh acc (productLow a b)))
  let w6 := write w5 finalSumPort (glyph (by decide) (pairSum carry (sumLow acc (productLow a b))))
  let w7 := write w6 resultPort (digitGlyph (resultDigit a b acc carry))
  let w8 := write w7 finalCarryPort (carryGlyph (sumHigh carry (sumLow acc (productLow a b))))
  let w9 := write w8 highPort (digitGlyph (bump (sumHigh acc (productLow a b)) (productHigh a b)))
  let w10 := write w9 spacing.carryPort (digitGlyph (nextCarry a b acc carry))
  let w11 := write w10 spacing.shiftPort (digitGlyph a)
  let w12 := write w11 spacing.echoPort (digitGlyph b)
  have fill1 : fill spacing.lowTable board = some w1 := by
    cases spacing <;>
      apply binary_fill (apply := productLow) rfl
    all_goals dsimp only [ColumnSpacing.bPort, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort] at multiplier
    all_goals simp [ColumnSpacing.lowTable, placeTable, productLowFacts, binaryTable, blank1, source, multiplier, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill2 : fill spacing.highTable w1 = some w2 := by
    cases spacing <;>
      apply binary_fill (apply := productHigh) rfl
    all_goals dsimp only [ColumnSpacing.bPort, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort] at multiplier
    all_goals simp [ColumnSpacing.highTable, placeTable, productHighFacts, binaryTable, w1, sample_write, blank2, source, multiplier, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill3 : fill partialSumFacts w2 = some w3 := by
    apply binary_fill (apply := pairSum) rfl
    all_goals simp [partialSumFacts, binaryTable, w2, w1, sample_write, blank3, accumulator, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill4 : fill partialLowFacts w3 = some w4 := by
    apply unary_fill (apply := sumUnits) (a := pairSum acc (productLow a b)) rfl
    all_goals simp [partialLowFacts, unaryTable, w3, w2, w1, sample_write, blank4, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill5 : fill partialCarryFacts w4 = some w5 := by
    apply unary_fill (apply := sumTens) (a := pairSum acc (productLow a b)) rfl
    all_goals simp [partialCarryFacts, unaryTable, w4, w3, w2, w1, sample_write, blank5, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill6 : fill finalSumFacts w5 = some w6 := by
    apply binary_fill (apply := pairSum) rfl
    all_goals simp [finalSumFacts, binaryTable, w5, w4, w3, w2, w1, sample_write, blank6, incoming, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill7 : fill resultFacts w6 = some w7 := by
    apply unary_fill (apply := sumUnits) (a := pairSum carry (sumLow acc (productLow a b))) rfl
    all_goals simp [resultFacts, unaryTable, w6, w5, w4, w3, w2, w1, sample_write, blank7, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill8 : fill finalCarryFacts w7 = some w8 := by
    apply unary_fill (apply := sumTens) (a := pairSum carry (sumLow acc (productLow a b))) rfl
    all_goals simp [finalCarryFacts, unaryTable, w7, w6, w5, w4, w3, w2, w1, sample_write, blank8, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill9 : fill highFacts w8 = some w9 := by
    apply binary_fill (apply := fun a b => bump b a) rfl
    all_goals simp [highFacts, binaryTable, w8, w7, w6, w5, w4, w3, w2, w1, sample_write, blank9, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill10 : fill spacing.carryTable w9 = some w10 := by
    cases spacing <;>
      apply binary_fill (apply := bump) rfl
    all_goals dsimp only [ColumnSpacing.bPort, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort] at blank10
    all_goals simp [ColumnSpacing.carryTable, placeTable, carryFacts, binaryTable, w9, w8, w7, w6, w5, w4, w3, w2, w1, sample_write, blank10, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill11 : fill spacing.shiftTable w10 = some w11 := by
    cases spacing <;>
      apply unary_fill (apply := id) rfl
    all_goals dsimp only [ColumnSpacing.bPort, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort] at blank11
    all_goals simp [ColumnSpacing.shiftTable, ColumnSpacing.carryPort, placeTable, shiftedCopy, unaryTable, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, sample_write, blank11, source, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  have fill12 : fill spacing.echoTable w11 = some w12 := by
    cases spacing <;>
      apply unary_fill (apply := id) rfl
    all_goals dsimp only [ColumnSpacing.bPort, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, ColumnSpacing.echoPort] at blank12 multiplier
    all_goals simp [ColumnSpacing.echoTable, ColumnSpacing.carryPort, ColumnSpacing.shiftPort, placeTable, multiplierCopy, unaryTable, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, sample_write, blank12, multiplier, List.mapM, List.mapM.loop, bind, Option.bind, pure] <;> rfl
  dsimp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
    at fill1 fill2 fill3 fill4 fill5 fill6 fill7 fill8 fill9 fill10 fill11 fill12
  refine ⟨outline (columnFor spacing), ?_⟩
  cases spacing <;>
    dsimp only [ColumnSpacing.lowTable, ColumnSpacing.highTable, ColumnSpacing.carryTable,
      ColumnSpacing.shiftTable, ColumnSpacing.echoTable] at fill1 fill2 fill10 fill11 fill12
  all_goals simp only [columnFor, Preparation.append, writeProduct, finishColumn, ColumnSpacing.lowTable, ColumnSpacing.highTable,
      ColumnSpacing.carryTable, ColumnSpacing.shiftTable, ColumnSpacing.echoTable, ColumnSpacing.advance, ColumnSpacing.fuel, eval, fill1, fill2, fill3,
      fill4, fill5, fill6, fill7, fill8, fill9, fill10, fill11, fill12, bind, Option.bind, pure, outline]
  all_goals simp [out, update, applyMarks, marks, write, shift, ColumnSpacing.stride, Int.add_assoc] <;> rfl

/-- A completed column updates only its twelve fresh local writing sites. -/
theorem columnFor_runs (spacing : ColumnSpacing) (board : Board limits) (x y : Int) (a b acc carry : Digit)
    (here : board.pos = (x,y))
    (source : read board x (y-4) = some (digitGlyph a))
    (multiplier : read board x (y+spacing.relayY) = some (digitGlyph b))
    (accumulator : read board x (y-3) = some (digitGlyph acc))
    (incoming : read board x (y-2) = some (digitGlyph carry))
    (fresh : ∀ target ∈ targetsFor spacing, sample board target = none) :
    ∃ out acts, Runs (columnFor spacing) board (out, true) acts ∧ out.pos = (x+spacing.stride,y) ∧
      ∀ u v : Int, read out u v =
        if (u,v) = (x+spacing.stride,y+spacing.relayY) then some (digitGlyph b)
        else if (u,v) = (x+spacing.stride,y+3) then some (digitGlyph a)
        else if (u,v) = (x+spacing.stride,y-2) then some (digitGlyph (nextCarry a b acc carry))
        else if (u,v) = (x+1,y+1) then some (digitGlyph (bump (sumHigh acc (productLow a b)) (productHigh a b)))
        else if (u,v) = (x+1,y) then some (carryGlyph (sumHigh carry (sumLow acc (productLow a b))))
        else if (u,v) = (x,y+4) then some (digitGlyph (resultDigit a b acc carry))
        else if (u,v) = (x,y+1) then some (glyph (by decide) (pairSum carry (sumLow acc (productLow a b))))
        else if (u,v) = (x+1,y-1) then some (carryGlyph (sumHigh acc (productLow a b)))
        else if (u,v) = (x+1,y-2) then some (digitGlyph (sumLow acc (productLow a b)))
        else if (u,v) = (x,y-1) then some (glyph (by decide) (pairSum acc (productLow a b)))
        else if (u,v) = (x+1,y-3) then some (digitGlyph (productHigh a b))
        else if (u,v) = (x+1,y-4) then some (digitGlyph (productLow a b))
        else read board u v := by
  obtain ⟨out, acts, ran, ink, pos⟩ := sample_cols spacing board a b acc carry
    (by simpa [sample, shift, here, InkDecimal.read, Int.sub_eq_add_neg] using source)
    (by cases spacing <;> simpa [ColumnSpacing.relayY, ColumnSpacing.bPort, sample, shift, here, InkDecimal.read] using multiplier)
    (by simpa [sample, shift, here, InkDecimal.read, Int.sub_eq_add_neg] using accumulator)
    (by simpa [sample, shift, here, InkDecimal.read, Int.sub_eq_add_neg] using incoming) fresh
  refine ⟨out, acts, ran, by simp [pos, shift, here], ?_⟩
  intro u v
  cases spacing <;> simp [ColumnSpacing.stride, ColumnSpacing.relayY, ColumnSpacing.carryPort,
    ColumnSpacing.shiftPort, ColumnSpacing.echoPort, InkDecimal.read, ink, applyMarks, marks, write, shift, here, Int.sub_eq_add_neg]

/-- A completed adjacent column writes the ordinary multiplication worksheet. -/
theorem column_runs (board : Board limits) (x y : Int) (a b acc carry : Digit)
    (here : board.pos = (x,y))
    (source : read board x (y-4) = some (digitGlyph a))
    (multiplier : read board x y = some (digitGlyph b))
    (accumulator : read board x (y-3) = some (digitGlyph acc))
    (incoming : read board x (y-2) = some (digitGlyph carry))
    (fresh : ∀ target ∈ targets, sample board target = none) :
    ∃ out acts, Runs column board (out, true) acts ∧ out.pos = (x+2,y) ∧
      ∀ u v : Int, read out u v =
        if (u,v) = (x+2,y) then some (digitGlyph b)
        else if (u,v) = (x+2,y+3) then some (digitGlyph a)
        else if (u,v) = (x+2,y-2) then some (digitGlyph (nextCarry a b acc carry))
        else if (u,v) = (x+1,y+1) then some (digitGlyph (bump (sumHigh acc (productLow a b)) (productHigh a b)))
        else if (u,v) = (x+1,y) then some (carryGlyph (sumHigh carry (sumLow acc (productLow a b))))
        else if (u,v) = (x,y+4) then some (digitGlyph (resultDigit a b acc carry))
        else if (u,v) = (x,y+1) then some (glyph (by decide) (pairSum carry (sumLow acc (productLow a b))))
        else if (u,v) = (x+1,y-1) then some (carryGlyph (sumHigh acc (productLow a b)))
        else if (u,v) = (x+1,y-2) then some (digitGlyph (sumLow acc (productLow a b)))
        else if (u,v) = (x,y-1) then some (glyph (by decide) (pairSum acc (productLow a b)))
        else if (u,v) = (x+1,y-3) then some (digitGlyph (productHigh a b))
        else if (u,v) = (x+1,y-4) then some (digitGlyph (productLow a b))
        else read board u v := by
  obtain ⟨out, actions, ran, atEnd, written⟩ :=
    columnFor_runs .adjacent board x y a b acc carry here source
      (by simpa [ColumnSpacing.relayY] using multiplier) accumulator incoming fresh
  exact ⟨out, actions, ran, atEnd, by simpa [ColumnSpacing.stride, ColumnSpacing.relayY] using written⟩

end Grade4.InkMultiply
