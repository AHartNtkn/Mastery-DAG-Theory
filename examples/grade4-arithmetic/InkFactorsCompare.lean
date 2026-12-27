import InkGcdTracks
import InkGcdRows
import InkDivideFrame
import InkFractionOrder

/-! Align opposing quotient and divisor tracks by moving one place toward the
center at a time. The latest unequal pair is the most significant one seen. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Grade4.InkFactors
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkDivide
open InkGcd (seq scan copyRightRow)

abbrev Sign := Fin 3
abbrev less : Sign := 0
abbrev same : Sign := 1
abbrev greater : Sign := 2

abbrev digitOrder := InkFractionOrder.compareDigit
abbrev moreSignificant := InkFractionOrder.significant

private abbrev mask := offset (-1) 0
private abbrev pairMark := offset (-1) (-1)
private abbrev returnMark := offset (-1) 2
private abbrev quotientUnits := offset (-2) 1
private abbrev divisorUnits := offset 0 (-2)

def stampSign (target : Offset limits) (value : Sign) : Code limits :=
  .inferAt ⟨target, [], by simp, by simp, by decide, [(glyph (by decide) value, [])],
    by decide +revert, by simp⟩ .stop

private abbrev complementPort := offset 1 (-4)
private abbrev sumPort := offset 0 (-4)

def quotientComplementTable : Table limits :=
  InkMultiply.placeTable InkFractionOrder.complementFacts complementPort [divisorUnits]
    (by decide) (by decide) rfl

def quotientSumTable : Table limits :=
  InkMultiply.placeTable InkFractionOrder.sumFacts sumPort [quotientUnits,complementPort]
    (by decide) (by decide) rfl

def quotientCompareTable : Table limits :=
  InkMultiply.placeTable InkFractionOrder.classifyFacts pairMark [sumPort]
    (by decide) (by decide) rfl

private def retainOrderTable : Table limits :=
  ⟨offset (-1) (-4), [offset (-1) 2, offset (-1) 3], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) (fun latest earlier => moreSignificant earlier latest),
    by decide, by decide +kernel⟩

private def shiftQuotient : Code limits :=
  seq [
    walkBy west 2,
    transferRow (offset (-1) 4) (offset 0 (-3)) (by decide) west,
    rewindLeft (offset 1 (-3))
  ]

private def shiftTrial : Code limits :=
  copyRightRow (offset 1 3) (offset 0 (-4)) (by decide)

private def markBand : Code limits :=
  .inferAt ⟨offset 0 0, [], by simp, by simp, by decide,
    [(19, [])], by decide, by simp⟩
    (.inferAt ⟨offset (-1) 1, [], by simp, by simp, by decide,
      [(19, [])], by decide, by simp⟩ .stop)

/-- Compare the visible pair using the same complement, sum, and classification facts
as fraction comparison. -/
def compareDigitAtHead : Code limits :=
  .inferAt quotientComplementTable (.inferAt quotientSumTable (.inferAt quotientCompareTable .stop))

/-- Compare the current units, then shift to expose the next digit pair. -/
def comparePlace : Code limits :=
  seq [
    compareDigitAtHead,
    walkBy south 3,
    .inferAt retainOrderTable .stop,
    shiftQuotient,
    walkBy south 2,
    shiftTrial,
    walkBy south 2,
    markBand
  ]

private def copySignTable (source target : Offset limits) (different : target ≠ source) :
    Table limits :=
  ⟨target, [source], by simp, by simpa using different, by simp [limits],
    unaryRows (by decide) (by decide) (id : Sign → Sign), by decide, by
      change List.Pairwise (fun (first second : Row limits) => first.1 :: first.2 < second.1 :: second.2)
        (unaryRows (by decide) (by decide) (id : Sign → Sign)) ∧
        ∀ row ∈ unaryRows (by decide) (by decide) (id : Sign → Sign), row.2.length = 1
      decide +kernel⟩

private def returnSign : Code limits :=
  seq [
    .inferAt (copySignTable mask returnMark (by decide)) .stop,
    walkBy north 5,
    .sweep (.isGlyph (offset (-1) (-4)) 19)
      (.inferAt (copySignTable (offset (-1) (-3)) (offset (-1) 4) (by decide)) (walkBy north 7)) .stop,
    walkBy south 5
  ]

/-- At the right edge of a completed division, compare its written quotient and divisor.
Return to the division band head with an order mark at column -1, two rows above it. -/
def compareQuotient : Code limits :=
  seq [
    scan (offset (-1) 0) west,
    stampSign mask same,
    .sweep (.occupied divisorUnits) comparePlace .stop,
    returnSign
  ]


private theorem shiftQuotient_runs (input : Board limits) (y : Int) (head : Digit)
    (tail : List Digit)
    (cursor : input.pos = (0,y))
    (source : LeftTrack input (y+4) (head :: tail))
    (target : LeftTrack input (y-3) [])
    (blank : InkDecimal.read input (-1) (y-3) = none) :
    ∃ output actions, Runs shiftQuotient input (output,true) actions ∧
      output.pos = (0,y) ∧ LeftTrack output (y-3) tail ∧
      ∀ u v, v ≠ y-3 ∨ -2 < u ∨ u ≤ -2-(tail.length : Int) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  obtain ⟨first, front, westward, ink, atFirst⟩ := walkBy_runs west 2 input
  have start : first.pos = (-2,y) := by simp [atFirst, cursor, shift]
  have sourceDigits (i : Nat) :
      first.ink (shift (along first.pos west i) (offset (-1) 4).val) = tail[i]?.map digitGlyph := by
    rw [ink, start]
    have address : shift (along (-2,y) west i) (offset (-1) 4).val =
        (-2-((i+1 : Nat) : Int),y+4) := by
      simp [along, shift]
      omega
    rw [address]
    exact source (i+1)
  have targetAddress (i : Nat) : shift (along first.pos west i) (offset 0 (-3)).val =
      (-2-(i : Int),y-3) := by
    simp [start, along, shift, Int.sub_eq_add_neg]
  obtain ⟨last, middle, copied, atLast, written, frame⟩ :=
    transferRow_runs (offset (-1) 4) (offset 0 (-3)) (by decide) west rfl (by decide) id first tail
      sourceDigits (fun i _ => by rw [targetAddress, ink]; exact target i)
  have unchanged (u v : Int) (outside : v ≠ y-3 ∨ -2 < u ∨ u ≤ -2-(tail.length : Int)) :
      InkDecimal.read last u v = InkDecimal.read input u v := by
    change last.ink (u,v) = input.ink (u,v)
    rw [frame, ink]
    intro i inside hit
    rw [targetAddress] at hit
    have ⟨ux,vx⟩ := Prod.mk.inj hit
    omega
  have copiedTrack : LeftTrack last (y-3) tail := by
    intro i
    by_cases inside : i < tail.length
    · have h := written i inside
      rw [targetAddress] at h
      simpa [InkDecimal.read] using h
    · have absent : tail[i]? = none := List.getElem?_eq_none (by omega)
      rw [unchanged _ _ (Or.inr (Or.inr (by omega))), target i, absent]
      rfl
  obtain ⟨output, back, rewound, finalInk, here⟩ :=
    rewindLeft_runs (offset 1 (-3)) rfl last y tail
      (by simp [atLast, along, start, shift, Int.sub_eq_add_neg])
      (by simpa [Int.sub_eq_add_neg] using copiedTrack)
      (by simpa [Int.sub_eq_add_neg] using (unchanged (-1) (y-3) (.inr (.inl (by decide)))).trans blank)
  obtain ⟨actions, ran⟩ := runs_then ⟨front,westward⟩ (runs_then ⟨middle,copied⟩ ⟨back,rewound⟩)
  exact ⟨output, actions, ran, here,
    fun i => by simpa [InkDecimal.read, finalInk] using copiedTrack i,
    fun u v outside => by simpa [InkDecimal.read, finalInk] using unchanged u v outside⟩

private theorem shiftTrial_runs (input : Board limits) (y : Int) (head : Digit) (tail : List Digit)
    (cursor : input.pos = (0,y))
    (source : InkGcd.DigitRow input 0 (y+3) (head :: tail))
    (target : ∀ u, input.ink (u,y-4) = none) :
    ∃ output actions, Runs shiftTrial input (output,true) actions ∧
      output.pos = (0,y) ∧ InkGcd.DigitRow output 0 (y-4) tail ∧
      ∀ u v, v ≠ y-4 ∨ u < 0 ∨ (tail.length : Int) ≤ u →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  have inputAddress (i : Nat) : shift (along input.pos east i) (offset 1 3).val =
      (((i+1 : Nat) : Int),y+3) := by simp [cursor, along, shift]
  have outAddress (i : Nat) : shift (along input.pos east i) (offset 0 (-4)).val =
      ((i : Int),y-4) := by simp [cursor, along, shift, Int.sub_eq_add_neg]
  obtain ⟨last, front, copied, atLast, written, frame⟩ :=
    transferRow_runs (offset 1 3) (offset 0 (-4)) (by decide) east rfl (by decide) id input tail
      (fun i => by rw [inputAddress]; simpa using source.cell (i+1))
      (fun i _ => by rw [outAddress]; exact target _)
  have unchanged (u v : Int) (away : v ≠ y-4 ∨ u < 0 ∨ (tail.length : Int) ≤ u) :
      last.ink (u,v) = input.ink (u,v) := by
    apply frame
    intro i inside hit
    rw [outAddress] at hit
    have ⟨ux,vx⟩ := Prod.mk.inj hit
    omega
  have kept : InkGcd.DigitRow last 0 (y+3) (head :: tail) :=
    source.congr (fun u => unchanged u _ (Or.inl (by omega)))
  obtain ⟨output, back, rewound, ink, here⟩ :=
    InkGcd.rewind_row_runs last 0 y 3 (head :: tail) (offset (-1) 3) rfl tail.length
      (by simp) (by simp [atLast, cursor, along, shift]) kept
  obtain ⟨actions, ran⟩ := runs_then ⟨front,copied⟩ ⟨back,rewound⟩
  refine ⟨output, actions, ran, here, ?_, ?_⟩
  · intro u
    rw [ink]
    by_cases nonnegative : 0 ≤ u
    · rw [ite_eq_left nonnegative]
      let i := u.toNat
      have location : u = (i : Int) := by dsimp [i]; omega
      simp only [Int.sub_zero]
      change last.ink (u,y-4) = tail[i]?.map digitGlyph
      by_cases within : i < tail.length
      · have h := written i within
        rw [outAddress, ← location] at h
        exact h
      · rw [unchanged _ _ (Or.inr (Or.inr (by omega))), target, List.getElem?_eq_none (by omega)]
        rfl
    · rw [ite_eq_right nonnegative, unchanged _ _ (Or.inr (Or.inl (by omega))), target]
  · intro u v outside
    simpa [InkDecimal.read, ink] using unchanged u v outside


private theorem infer_runs (table : Table limits) (input written : Board limits)
    (filled : fill table input = some written) :
    ∃ actions, Runs (.inferAt table .stop) input (written,true) actions :=
  ⟨[.lookup table.target table.inputs (sample written table.target)],
    ⟨2, [lookup table], by simp [evaluate, filled, bind, Option.bind, pure]⟩⟩

/-- The relocated three-lookup segment compares the actual quotient and divisor
digits. Its frame includes both source rows and all previous order marks. -/
theorem compareDigitAtHead_runs (input : Board limits) (y : Int) (a b : Digit)
    (cursor : input.pos = (0,y))
    (quoSeen : sample input quotientUnits = some (digitGlyph a))
    (divSeen : sample input divisorUnits = some (digitGlyph b))
    (compBlank : sample input complementPort = none)
    (sumBlank : sample input sumPort = none)
    (pairBlank : sample input pairMark = none) :
    ∃ output actions, Runs compareDigitAtHead input (output,true) actions ∧ output.pos = (0,y) ∧
      InkDecimal.read output (-1) (y-1) = some (glyph (by decide) (digitOrder a b)) ∧
      ∀ u v, (u,v) ≠ (-1,y-1) → (u,v) ≠ (0,y-4) → (u,v) ≠ (1,y-4) →
        InkDecimal.read output u v = InkDecimal.read input u v := by
  let compDigit := InkFractionOrder.complementDigit b
  let total := pairSum a compDigit
  let comp := write input complementPort (digitGlyph compDigit)
  let summed := write comp sumPort (glyph (by decide) total)
  let output := write summed pairMark (glyph (by decide) (digitOrder a b))
  have complemented : fill quotientComplementTable input = some comp := by
    apply unary_fill (apply := InkFractionOrder.complementDigit) rfl
    · exact compBlank
    · simp [quotientComplementTable, InkMultiply.placeTable, List.mapM, List.mapM.loop, divSeen]
  have afterComp (port : Offset limits) (outside : port.val ≠ complementPort.val) :
      sample comp port = sample input port := by
    have distinct : shift input.pos port.val ≠ shift input.pos complementPort.val := by
      intro hit
      have hx := congrArg Prod.fst hit
      have hy := congrArg Prod.snd hit
      apply outside
      exact Prod.ext (Int.add_left_cancel hx) (Int.add_left_cancel hy)
    simp [comp, sample, write, distinct]
  have summedFill : fill quotientSumTable comp = some summed := by
    apply binary_fill (apply := pairSum) (a := a) (b := compDigit) rfl
    · exact (afterComp _ (by decide)).trans sumBlank
    · have left := (afterComp quotientUnits (by decide)).trans quoSeen
      have right : sample comp complementPort = some (digitGlyph compDigit) := by
        simp [comp, sample, write]
      simp [quotientSumTable, InkFractionOrder.sumFacts, InkMultiply.placeTable,
        List.mapM, List.mapM.loop, left, right]
  have summedSeen : sample summed sumPort = some (glyph (by decide) total) := by
    simp [summed, sample, write]
  have stillBlank : sample summed pairMark = none := by
    have apart : shift comp.pos pairMark.val ≠ shift comp.pos sumPort.val := by
      simp [shift]
    simpa [summed, write, sample, apart] using (afterComp pairMark (by decide)).trans pairBlank
  have classified : fill quotientCompareTable summed = some output := by
    have ran := unary_fill (table := quotientCompareTable) (apply := InkFractionOrder.classify)
      (a := total) rfl stillBlank
      (by simp [quotientCompareTable, InkMultiply.placeTable, List.mapM, List.mapM.loop, summedSeen])
    simpa [output, total, compDigit, quotientCompareTable, InkMultiply.placeTable, InkFractionOrder.classify_pair] using ran
  obtain ⟨actions, ran⟩ := runs_then (infer_runs quotientComplementTable input comp complemented)
    (runs_then (infer_runs quotientSumTable comp summed summedFill)
      (infer_runs quotientCompareTable summed output classified))
  refine ⟨output, actions, ran, cursor, ?_, ?_⟩
  · simp [output, summed, comp, write, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg]
  · intro u v offPair offSum offComp
    have first : (u,v) ≠ (-1,y+(-1)) := by simpa [Int.sub_eq_add_neg] using offPair
    have second : (u,v) ≠ (0,y+(-4)) := by simpa [Int.sub_eq_add_neg] using offSum
    have third : (u,v) ≠ (1,y+(-4)) := by simpa [Int.sub_eq_add_neg] using offComp
    simp [output, summed, comp, write, shift, cursor, InkDecimal.read, first, second, third]


/-- This segment does not create or change a trial-outcome symbol in the separator. -/
def TrialMarksOld (input output : Board limits) : Prop :=
  ∀ v mark, 14 ≤ mark.val → mark.val < 18 →
    InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark

theorem TrialMarksOld.trans {input middle output : Board limits}
    (first : TrialMarksOld input middle) (second : TrialMarksOld middle output) :
    TrialMarksOld input output :=
  fun v mark small large written => first v mark small large (second v mark small large written)

/-- The competing digit tails and the order accumulated at the lower positions. -/
structure CompareBand (board : Board limits) (y : Int) (quotient divisor : List Digit) (order : Sign) : Prop where
  cursor : board.pos = (0,y)
  quotientTrack : LeftTrack board (y+1) quotient
  divisorTrack : InkGcd.DigitRow board 0 (y-2) divisor
  orderMark : InkDecimal.read board (-1) y = some (glyph (by decide) order)
  pairBlank : InkDecimal.read board (-1) (y-1) = none
  clear : ∀ u v, v < y-2 → InkDecimal.read board u v = none

private theorem markBand_runs (input : Board limits) (y : Int) (cursor : input.pos = (0,y))
    (rightBlank : InkDecimal.read input 0 y = none)
    (leftBlank : InkDecimal.read input (-1) (y+1) = none) :
    ∃ output actions, Runs markBand input (output,true) actions ∧ output.pos = (0,y) ∧
      ∀ u v, InkDecimal.read output u v =
        if (u,v) = (0,y) ∨ (u,v) = (-1,y+1) then some 19 else InkDecimal.read input u v := by
  let right : Table limits :=
    ⟨offset 0 0, [], by simp, by simp, by decide, [(19, [])], by decide, by simp⟩
  let left : Table limits :=
    ⟨offset (-1) 1, [], by simp, by simp, by decide, [(19, [])], by decide, by simp⟩
  let markedRight := write input right.target 19
  let marked := write markedRight left.target 19
  have openRight : sample input right.target = none := by simpa [right, sample, shift, cursor, InkDecimal.read] using rightBlank
  have openLeft : sample markedRight left.target = none := by
    simpa [left, right, markedRight, write, sample, shift, cursor, InkDecimal.read] using leftBlank
  have filledRight : fill right input = some markedRight := by
    simp [markedRight, fill, openRight, unanimous, guard, bind, Option.bind, pure, right, write] <;> rfl
  have filledLeft : fill left markedRight = some marked := by
    simp [marked, fill, openLeft, unanimous, guard, bind, Option.bind, pure, left, write] <;> rfl
  obtain ⟨actions, ran⟩ := runs_then (infer_runs right input markedRight filledRight)
    (infer_runs left markedRight marked filledLeft)
  refine ⟨marked, actions, ran, cursor, ?_⟩
  intro u v
  simp only [marked, markedRight, write, InkDecimal.read, right, left, cursor, shift]
  by_cases atRight : (u,v) = (0,y) <;> by_cases atLeft : (u,v) = (-1,y+1) <;>
    simp [atRight, atLeft]

/-- Consume one digit pair and produce the next comparison band seven rows below. -/
theorem comparePlace_runs (input : Board limits) (y : Int) (a b : Digit)
    (quotient divisor : List Digit) (order : Sign)
    (ready : CompareBand input y (a::quotient) (b::divisor) order) :
    ∃ output actions, Runs comparePlace input (output,true) actions ∧
      CompareBand output (y-7) quotient divisor (moreSignificant order (digitOrder a b)) ∧
      InkDecimal.read output (-1) (y-7+1) = some 19 ∧
      InkDecimal.read output 0 (y-7) = some 19 ∧
      InkDecimal.read output (-1) (y-7+2) = none ∧
      (∀ u v, y-3 ≤ v → (u,v) ≠ (-1,y-1) → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      TrialMarksOld input output := by
  let pair := digitOrder a b
  let result := moreSignificant order pair
  have sourceQuo : sample input quotientUnits = some (digitGlyph a) := by
    simpa [sample, shift, ready.cursor, InkDecimal.read] using ready.quotientTrack 0
  have sourceDiv : sample input divisorUnits = some (digitGlyph b) := by
    simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg] using ready.divisorTrack.cell 0
  have freePair : sample input pairMark = none := by
    simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg] using ready.pairBlank
  obtain ⟨paired, pairActions, pairRan, pairedPos, pairRead, pairFrame⟩ :=
    compareDigitAtHead_runs input y a b ready.cursor sourceQuo sourceDiv
      (by change InkDecimal.read input _ _ = _; rw [ready.cursor]; exact ready.clear _ _ (by change y+(-4)<y-2; omega))
      (by change InkDecimal.read input _ _ = _; rw [ready.cursor]; exact ready.clear _ _ (by change y+(-4)<y-2; omega))
      freePair
  obtain ⟨below, down, walked, downInk, downPos⟩ := walkBy_runs south 3 paired
  have downHere : below.pos = (0,y-3) := by simp [downPos, pairedPos, shift, Int.sub_eq_add_neg]
  have pairSeen : sample below (offset (-1) 2) = some (glyph (by decide) pair) := by
    change below.ink (shift below.pos (-1,2)) = _
    rw [downHere, downInk]
    change InkDecimal.read paired (-1) (y-3+2) = _
    simpa [show y-3+2=y-1 by omega, pair] using pairRead
  have orderSeen : sample below (offset (-1) 3) = some (glyph (by decide) order) := by
    change below.ink (shift below.pos (-1,3)) = _
    rw [downHere, downInk]
    change InkDecimal.read paired (-1) (y-3+3) = _
    rw [show y-3+3=y by omega, pairFrame _ _ (by simp; omega) (by simp) (by simp)]
    exact ready.orderMark
  have nextFresh : sample below (offset (-1) (-4)) = none := by
    change below.ink (shift below.pos (-1,-4)) = _
    rw [downHere, downInk]
    change InkDecimal.read paired (-1) (y-3+(-4)) = none
    rw [pairFrame _ _ (by simp; omega) (by simp) (by simp)]
    exact ready.clear _ _ (by omega)
  let written := write below (offset (-1) (-4)) (glyph (by decide) result)
  have retain : fill retainOrderTable below = some written := by
    apply binary_fill (apply := fun latest earlier => moreSignificant earlier latest) rfl
    · exact nextFresh
    · simp [retainOrderTable, List.mapM, List.mapM.loop, pairSeen, orderSeen]
  have retained := infer_runs retainOrderTable below written retain
  have signEffect (u v : Int) : InkDecimal.read written u v =
      if (u,v) = (-1,y-7) then some (glyph (by decide) result) else InkDecimal.read paired u v := by
    simp [written, write, shift, downHere, downInk, InkDecimal.read, show y-3+(-4)=y-7 by omega]
  have clearLower (u v : Int) (low : v < y-4) (offSign : (u,v) ≠ (-1,y-7)) :
      InkDecimal.read written u v = none := by
    rw [signEffect, ite_eq_right offSign, pairFrame _ _ (by simp; omega) (by simp; omega) (by simp; omega)]
    exact ready.clear _ _ (by omega)
  have keptUpper (u v : Int) (upper : y-3 ≤ v) (offPair : (u,v) ≠ (-1,y-1)) :
      InkDecimal.read written u v = InkDecimal.read input u v := by
    rw [signEffect, ite_eq_right (by simp; omega), pairFrame _ _ offPair (by simp; omega) (by simp; omega)]
  obtain ⟨withQuo, quoActions, shiftedQuo, quoPos, quoRow, quoFrame⟩ :=
    shiftQuotient_runs written (y-3) a quotient downHere
      (fun i => by rw [show y-3+4=y+1 by omega, keptUpper _ _ (by omega) (by simp; omega)]
                   exact ready.quotientTrack i)
      (fun i => clearLower _ _ (by omega) (by simp; omega))
      (clearLower _ _ (by omega) (by simp; omega))
  obtain ⟨atDiv, walkedActions, walkedDiv, divInk, divPos⟩ := walkBy_runs south 2 withQuo
  have divHere : atDiv.pos = (0,y-5) := by simp [divPos, quoPos, shift, Int.sub_eq_add_neg, Int.add_assoc]
  have quotUntouched (u v : Int) (away : v ≠ y-3-3 ∨ -2 < u ∨ u ≤ -2-(quotient.length : Int)) :
      InkDecimal.read atDiv u v = InkDecimal.read written u v := by
    simpa [InkDecimal.read, divInk] using quoFrame u v away
  have divisorInput : InkGcd.DigitRow atDiv 0 (y-5+3) (b::divisor) := by
    have old : InkGcd.DigitRow input 0 (y-5+3) (b::divisor) := by simpa [show y-5+3=y-2 by omega] using ready.divisorTrack
    apply old.congr
    intro u
    change InkDecimal.read atDiv _ _ = InkDecimal.read input _ _
    rw [quotUntouched _ _ (.inl (by omega)), keptUpper _ _ (by omega) (by simp; omega)]
  obtain ⟨withDiv, divActions, shiftedDiv, divEnd, divRow, divFrame⟩ :=
    shiftTrial_runs atDiv (y-5) b divisor divHere divisorInput
      (fun u => by
        change InkDecimal.read atDiv _ _ = _
        rw [quotUntouched _ _ (.inl (by omega))]
        exact clearLower _ _ (by omega) (by simp; omega))
  obtain ⟨beforeMarks, bandActs, walkedBand, bandInk, bandPos⟩ := walkBy_runs south 2 withDiv
  have bandHead : beforeMarks.pos = (0,y-7) := by
    simp [bandPos, divEnd, shift, Int.sub_eq_add_neg, Int.add_assoc]
  have beforeMarkFrame (u v : Int)
      (offDiv : v ≠ y-5-4 ∨ u < 0 ∨ (divisor.length : Int) ≤ u) :
      InkDecimal.read beforeMarks u v = InkDecimal.read atDiv u v := by
    simpa [InkDecimal.read, bandInk] using divFrame u v offDiv
  have railBlank : InkDecimal.read beforeMarks 0 (y-7) = none := by
    rw [beforeMarkFrame _ _ (.inl (by omega)), quotUntouched _ _ (.inl (by omega))]
    exact clearLower _ _ (by omega) (by simp)
  have leftRailBlank : InkDecimal.read beforeMarks (-1) (y-7+1) = none := by
    rw [beforeMarkFrame _ _ (.inl (by omega)), quotUntouched _ _ (.inr (.inl (by decide)))]
    exact clearLower _ _ (by omega) (by simp; omega)
  obtain ⟨output, marks, marked, finalPos, marksEffect⟩ :=
    markBand_runs beforeMarks (y-7) bandHead railBlank leftRailBlank
  have awayMarks (u v : Int) (away : ¬ ((u,v) = (0,y-7) ∨ (u,v) = (-1,y-7+1))) :
      InkDecimal.read output u v = InkDecimal.read beforeMarks u v := by
    rw [marksEffect, ite_eq_right away]
  obtain ⟨actions, ran⟩ := runs_then ⟨pairActions,pairRan⟩ (runs_then ⟨down,walked⟩ (runs_then retained
    (runs_then ⟨quoActions,shiftedQuo⟩ (runs_then ⟨walkedActions,walkedDiv⟩
      (runs_then ⟨divActions,shiftedDiv⟩ (runs_then ⟨bandActs,walkedBand⟩ ⟨marks,marked⟩))))))
  refine ⟨output, actions, ran, ⟨finalPos, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y-7+1=y-3-3 by omega]
    intro i
    rw [awayMarks _ _ (by simp; omega), beforeMarkFrame _ _ (.inl (by omega))]
    simpa [InkDecimal.read, divInk] using quoRow i
  · have shifted : InkGcd.DigitRow withDiv 0 (y-7-2) divisor := by simpa [show y-5-4=y-7-2 by omega] using divRow
    apply shifted.congr
    intro u
    change InkDecimal.read output _ _ = InkDecimal.read withDiv _ _
    rw [awayMarks _ _ (by simp; omega)]
    simp [InkDecimal.read, bandInk]
  · rw [awayMarks _ _ (by simp; omega), beforeMarkFrame _ _ (.inl (by omega)), quotUntouched _ _ (.inl (by omega)), signEffect]
    simp [result, pair]
  · rw [awayMarks _ _ (by simp; omega), beforeMarkFrame _ _ (.inl (by omega)), quotUntouched _ _ (.inl (by omega))]
    exact clearLower _ _ (by omega) (by simp; omega)
  · intro u v low
    rw [awayMarks _ _ (by simp; omega), beforeMarkFrame _ _ (.inl (by omega)), quotUntouched _ _ (.inl (by omega))]
    exact clearLower _ _ (by omega) (by simp; omega)
  · simp [marksEffect]
  · simp [marksEffect]
  · rw [awayMarks _ _ (by simp), beforeMarkFrame _ _ (.inl (by omega)),
      quotUntouched _ _ (.inl (by omega))]
    exact clearLower _ _ (by omega) (by simp; omega)
  · intro u v upper away
    rw [awayMarks _ _ (by simp; omega), beforeMarkFrame _ _ (.inl (by omega)),
      quotUntouched _ _ (.inl (by omega)), keptUpper _ _ upper away]



  · intro v mark small large writtenMark
    rw [marksEffect] at writtenMark
    split at writtenMark
    · have height := congrArg Fin.val (Option.some.inj writtenMark)
      change 19 = mark.val at height
      omega
    · rw [beforeMarkFrame _ _ (.inr (.inl (by decide))), quotUntouched _ _ (.inr (.inl (by decide))),
        signEffect] at writtenMark
      split at writtenMark
      · have height := congrArg Fin.val (Option.some.inj writtenMark)
        have range := result.isLt
        change result.val = mark.val at height
        omega
      · by_cases pairAt : v = y-1
        · rw [pairAt, pairRead] at writtenMark
          have height := congrArg Fin.val (Option.some.inj writtenMark)
          have range := (digitOrder a b).isLt
          change (digitOrder a b).val = mark.val at height
          omega
        · rwa [pairFrame _ _ (by simp [pairAt]) (by simp) (by simp)] at writtenMark

private abbrev comparisonSweep : Code limits := .sweep (.occupied divisorUnits) comparePlace .stop

/-- Compare two equal-length tracks. The next-band marks form the return route.
Only the first band can have no mark on that route. -/
theorem compareSweep_runs (input : Board limits) (y : Int) (quotient divisor : List Digit)
    (order : Sign) (equalWidth : quotient.length = divisor.length)
    (ready : CompareBand input y quotient divisor order)
    (returnBlank : InkDecimal.read input (-1) (y+2) = none) :
    ∃ output actions,
      Runs comparisonSweep input (output,true) actions ∧
      CompareBand output (y-7*(quotient.length : Int)) [] []
        ((quotient.zip divisor).foldl (fun old (a,b) => moreSignificant old (digitOrder a b)) order) ∧
      (∀ i : Nat, i ≤ quotient.length →
        InkDecimal.read output (-1) (y-7*(i : Int)+1) =
          if i = 0 then InkDecimal.read input (-1) (y+1) else some 19) ∧
      (∀ i : Nat, 0 < i → i ≤ quotient.length →
        InkDecimal.read output 0 (y-7*(i : Int)) = some 19) ∧
      (∀ i : Nat, i ≤ quotient.length → InkDecimal.read output (-1) (y-7*(i : Int)+2) = none) ∧
      (∀ i : Nat, i ≤ quotient.length → ∀ u < 0, InkDecimal.read output u (y-7*(i : Int)-2) = none) ∧
      (∀ i : Nat, i ≤ quotient.length → ∀ u, InkDecimal.read output u (y-7*(i : Int)-3) = none) ∧
      (∀ u v, y-3 ≤ v → (u,v) ≠ (-1,y-1) → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      TrialMarksOld input output := by
  induction quotient generalizing input y divisor order with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero equalWidth.symm
    subst divisor
    have seen : sees input (.occupied divisorUnits) = false := by
      have cell := ready.divisorTrack.cell 0
      have blank : sample input divisorUnits = none := by
        simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg] using cell
      simp [sees, blank]
    obtain ⟨actions, ran⟩ := repeat_stop (.occupied divisorUnits) comparePlace input seen
    refine ⟨input, actions, ran, by simpa using ready, ?_, (by intro i hi hj; simp at hj; omega), ?_, ?_, ?_, (fun _ _ _ _ => rfl), (fun _ _ _ _ written => written)⟩
    · intro i h
      have index : i = 0 := by simp at h; omega
      simp [index]
    · intro i h
      have index : i = 0 := by simp at h; omega
      simpa [index] using returnBlank
    · intro i h u west
      have index : i = 0 := by simp at h; omega
      simpa [index, InkDecimal.read] using ready.divisorTrack.before u west
    · intro i h u
      have index : i = 0 := by simp at h; omega
      simpa [index] using ready.clear u (y-3) (by omega)

  | cons a quotient ih =>
    cases divisor with
    | nil => simp at equalWidth
    | cons b divisor =>
      obtain ⟨middle, first, stepped, next, nextRail, nextRight, clearReturn, frame, firstMarks⟩ :=
        comparePlace_runs input y a b quotient divisor order ready
      obtain ⟨output, rest, finished, last, rungs, rightRungs, slots, leftClear, trialClear, kept, laterMarks⟩ :=
        ih middle (y-7) divisor (moreSignificant order (digitOrder a b))
          (by simpa using equalWidth) next clearReturn
      have seen : sees input (.occupied divisorUnits) = true := by
        have cell := ready.divisorTrack.cell 0
        have present : sample input divisorUnits = some (digitGlyph b) := by
          simpa [sample, shift, ready.cursor, InkDecimal.read, Int.sub_eq_add_neg] using cell
        simp [sees, present]
      obtain ⟨actions, ran⟩ := repeat_step (.occupied divisorUnits) comparePlace seen ⟨first,stepped⟩ ⟨rest,finished⟩
      have coord (i : Nat) : y-7-(7*(i : Int)) = y-7*((i+1 : Nat) : Int) := by omega
      refine ⟨output, actions, ran, ?_, ?_, ?_, ?_, ?_, ?_, ?_, firstMarks.trans laterMarks⟩
      · rw [coord] at last
        exact last
      · intro i fits
        cases i with
        | zero => simp; rw [kept _ _ (by omega) (by simp; omega), frame _ _ (by omega) (by simp; omega)]
        | succ i =>
          rw [← coord]
          have lower := rungs i (by simpa using fits)
          cases i with
          | zero => simpa [nextRail] using lower
          | succ i => simpa using lower
      · intro i positive fits
        cases i with
        | zero => omega
        | succ i =>
          rw [← coord]
          cases i with
          | zero => simpa using (kept 0 (y-7) (by omega) (by simp)).trans nextRight
          | succ i => exact rightRungs (i+1) (by omega) (by simpa using fits)
      · intro i fits
        cases i with
        | zero =>
          simp
          rw [kept _ _ (by omega) (by simp; omega), frame _ _ (by omega) (by simp; omega)]
          exact returnBlank
        | succ i =>
          rw [← coord]
          exact slots i (by simpa using fits)
      · intro i fits u west
        cases i with
        | zero =>
          simp
          rw [kept _ _ (by omega) (by simp <;> omega), frame _ _ (by omega) (by simp <;> omega)]
          exact ready.divisorTrack.before u west
        | succ i =>
          rw [← coord]
          exact leftClear i (by simpa using fits) u west
      · intro i fits u
        cases i with
        | zero =>
          simp
          rw [kept _ _ (by omega) (by simp <;> omega), frame _ _ (by omega) (by simp <;> omega)]
          exact ready.clear u (y-3) (by omega)
        | succ i =>
          rw [← coord]
          exact trialClear i (by simpa using fits) u
      · intro u v above away
        rw [kept _ _ (by omega) (by intro hit; have ⟨hx,hy⟩ := Prod.mk.inj hit; omega),
          frame _ _ above away]


private theorem signCopy_runs (input : Board limits) (source target : Offset limits)
    (different : target ≠ source) (value : Sign)
    (loaded : sample input source = some (glyph (by decide) value))
    (openPort : sample input target = none) :
    ∃ actions, Runs (.inferAt (copySignTable source target different) .stop)
      input (write input target (glyph (by decide) value),true) actions := by
  apply infer_runs
  apply unary_fill (apply := (id : Sign → Sign)) rfl
  · exact openPort
  · simp [copySignTable, List.mapM, List.mapM.loop, loaded]

/-- Carry the final comparison back along the marked bands to the division output. -/
theorem returnSign_runs (input : Board limits) (top : Int) (steps : Nat) (value : Sign)
    (cursor : input.pos = (0,top-7*(steps : Int)))
    (sign : InkDecimal.read input (-1) (top-7*(steps : Int)) = some (glyph (by decide) value))
    (rail : ∀ i : Nat, i ≤ steps → InkDecimal.read input (-1) (top-7*(i : Int)+1) =
      if i = 0 then none else some 19)
    (clear : ∀ i : Nat, i ≤ steps → InkDecimal.read input (-1) (top-7*(i : Int)+2) = none) :
    ∃ output actions, Runs returnSign input (output,true) actions ∧ output.pos = (0,top) ∧
      InkDecimal.read output (-1) (top+2) = some (glyph (by decide) value) ∧
      (∀ u v, (∀ i ≤ steps, (u,v) ≠ (-1,top-7*(i : Int)+2)) →
        InkDecimal.read output u v = InkDecimal.read input u v) ∧ TrialMarksOld input output := by
  let level (i : Nat) := top-7*((steps-i : Nat) : Int)
  let seed := write input returnMark (glyph (by decide) value)
  have seedBlank : sample input returnMark = none := by
    simpa [sample, shift, cursor, InkDecimal.read] using clear steps (by omega)
  have old : sample input mask = some (glyph (by decide) value) := by
    simpa [sample, shift, cursor, InkDecimal.read] using sign
  have seeded := signCopy_runs input mask returnMark (by decide) value old seedBlank
  have initial (u v : Int) : InkDecimal.read seed u v =
      if (u,v) = (-1,level 0+2) then some (glyph (by decide) value) else InkDecimal.read input u v := by
    simp [seed, write, shift, cursor, InkDecimal.read, level]
  obtain ⟨first, front, moved, firstInk, firstPos⟩ := walkBy_runs north 5 seed
  have firstHere : first.pos = (0,level 0+5) := by simp [firstPos, seed, write, cursor, shift, level]
  let guardMark : Sensor limits := .isGlyph (offset (-1) (-4)) 19
  let body : Code limits :=
    .inferAt (copySignTable (offset (-1) (-3)) (offset (-1) 4) (by decide)) (walkBy north 7)
  let invariant (n : Nat) (board : Board limits) :=
    board.pos = (0,level n+5) ∧
    InkDecimal.read board (-1) (level n+2) = some (glyph (by decide) value) ∧
    (∀ u v, (∀ j ≤ n, (u,v) ≠ (-1,level j+2)) →
      InkDecimal.read board u v = InkDecimal.read input u v) ∧ TrialMarksOld input board
  have railApart (i j : Nat) : (-1,level i+1) ≠ (-1,level j+2) := by
    intro equal
    have rows := congrArg Prod.snd equal
    dsimp [level] at rows
    omega
  have step (i : Nat) (before : i < steps) (board : Board limits) (valid : invariant i board) :
      sees board guardMark = true ∧
        ∃ out actions, Runs body board (out,true) actions ∧ invariant (i+1) out := by
    have nextLevel : level (i+1) = level i+7 := by dsimp [level]; omega
    have stepRail : sample board (offset (-1) (-4)) = some 19 := by
      change InkDecimal.read board _ _ = _
      rw [valid.1]
      change InkDecimal.read board (-1) (level i+5+(-4)) = _
      rw [show level i+5+(-4)=level i+1 by omega, valid.2.2.1 _ _ (fun j _ => railApart i j)]
      have here := rail (steps-i) (by omega)
      dsimp [level]
      simpa [show steps-i ≠ 0 by omega] using here
    have oldSign : sample board (offset (-1) (-3)) = some (glyph (by decide) value) := by
      change InkDecimal.read board _ _ = _
      rw [valid.1]
      change InkDecimal.read board (-1) (level i+5+(-3)) = _
      simpa [show level i+5+(-3)=level i+2 by omega] using valid.2.1
    have newBlank : sample board (offset (-1) 4) = none := by
      change InkDecimal.read board _ _ = _
      rw [valid.1]
      change InkDecimal.read board (-1) (level i+5+4) = none
      rw [show level i+5+4 = level (i+1)+2 by omega, valid.2.2.1 _ _]
      · exact clear (steps-(i+1)) (by omega)
      · intro j hj hit
        have rows := congrArg Prod.snd hit
        dsimp [level] at rows
        omega
    let recent := write board (offset (-1) 4) (glyph (by decide) value)
    have wrote := signCopy_runs board (offset (-1) (-3)) (offset (-1) 4) (by decide) value oldSign newBlank
    obtain ⟨out, moveActions, moved, outInk, outPos⟩ := walkBy_runs north 7 recent
    obtain ⟨actions, ran⟩ := runs_then wrote ⟨moveActions,moved⟩
    have effect (u v : Int) : InkDecimal.read out u v =
        if (u,v) = (-1,level (i+1)+2) then some (glyph (by decide) value) else InkDecimal.read board u v := by
      simp [outInk, recent, write, InkDecimal.read, shift, valid.1, nextLevel, Int.add_assoc]
    refine ⟨by simp [guardMark, sees, stepRail], out, actions, ran, ?_, ?_, ?_, ?_⟩
    · simp [outPos, recent, write, shift, valid.1, nextLevel, Int.add_assoc]
    · simp [effect]
    · intro u v outside
      rw [effect, ite_eq_right (outside (i+1) (by omega))]
      exact valid.2.2.1 _ _ (fun j earlier => outside j (by omega))
    · intro v mark small large written
      rw [effect] at written
      split at written
      · have height := congrArg Fin.val (Option.some.inj written)
        have range := value.isLt
        change value.val = mark.val at height
        omega
      · exact valid.2.2.2 v mark small large written
  have halt (board : Board limits) (valid : invariant steps board) :
      sees board guardMark = false := by
    have empty : sample board (offset (-1) (-4)) = none := by
      change InkDecimal.read board _ _ = _
      rw [valid.1]
      change InkDecimal.read board (-1) (level steps+5+(-4)) = _
      rw [show level steps+5+(-4)=level steps+1 by omega,
        valid.2.2.1 _ _ (fun j _ => railApart steps j)]
      simpa [level] using rail 0 (by omega)
    simp [guardMark, sees, empty]
  have firstReady : invariant 0 first := by
    refine ⟨firstHere, ?_, ?_, ?_⟩
    · simp [InkDecimal.read, firstInk, show seed.ink (-1, level 0+2) = some (glyph (by decide) value) from by
        change InkDecimal.read seed (-1) (level 0+2) = _
        rw [initial, ite_eq_left rfl]]
    · intro u v outside
      change first.ink (u,v) = _
      rw [firstInk]
      exact (initial u v).trans (ite_eq_right (outside 0 (by omega)))
    · intro v mark small large written
      change first.ink _ = _ at written
      rw [firstInk] at written
      change InkDecimal.read seed (-1) v = _ at written
      rw [initial] at written
      split at written
      · have height := congrArg Fin.val (Option.some.inj written)
        have range := value.isLt
        change value.val = mark.val at height
        omega
      · exact written
  obtain ⟨atHead, actions, climbed, here, written, frame, markFrame⟩ :=
    sweep_runs guardMark body invariant steps step halt first firstReady
  obtain ⟨output, back, ended, ink, endpoint⟩ := walkBy_runs south 5 atHead
  obtain ⟨allActions, ran⟩ := runs_then seeded
    (runs_then ⟨front,moved⟩ (runs_then ⟨actions,climbed⟩ ⟨back,ended⟩))
  refine ⟨output, allActions, ran, ?_, ?_, ?_, ?_⟩
  · simp [endpoint, here, level, shift]
    omega
  · simpa [InkDecimal.read, ink, level] using written
  · intro u v outside
    have outsideRoute : ∀ j ≤ steps, (u,v) ≠ (-1,level j+2) := by
      intro j _
      exact outside (steps-j) (by omega)
    simpa [InkDecimal.read, ink] using frame u v outsideRoute
  · intro v mark small large written
    exact markFrame v mark small large (by simpa [InkDecimal.read, ink] using written)


theorem startSign_runs (input : Board limits) (fresh : sample input mask = none) :
    ∃ actions, Runs (stampSign mask same) input (write input mask (glyph (by decide) same), true) actions := by
  let table : Table limits :=
    ⟨mask, [], by simp, by simp, by decide, [(glyph (by decide) same, [])],
      by decide +revert, by simp⟩
  apply infer_runs table
  simp [fill, table, fresh, unanimous, guard, bind, Option.bind, pure, write] <;> rfl


/-- Rails and spare cells left by an exact comparison of opposing tracks. -/
structure ComparisonLanes (board : Board limits) (y : Int) (width : Nat) : Prop where
  rails : ∀ i : Nat, 0 < i → i ≤ width → InkDecimal.read board 0 (y-7*(i : Int)) = some 19
  leftSpare : ∀ i : Nat, i ≤ width → ∀ u < 0, InkDecimal.read board u (y-7*(i : Int)-2) = none
  trialSpare : ∀ i : Nat, i ≤ width → ∀ u, InkDecimal.read board u (y-7*(i : Int)-3) = none
  below : ∀ u v, v < y-7*(width : Int)-2 → InkDecimal.read board u v = none

/-- A completed division with padded operands has equally long quotient and divisor
tracks. Compare them and return the order to the original band. -/
theorem compareQuotient_runs (band input : Board limits) (y : Int) (columns : Columns)
    (quotient : List Digit) (ready : Band band y columns [] quotient false)
    (cursor : input.pos = ((columns.length : Int), y)) (ink : input.ink = band.ink)
    (width : quotient.length = columns.length) :
    ∃ output actions, Runs compareQuotient input (output,true) actions ∧ output.pos = (0,y) ∧
      InkDecimal.read output (-1) (y+2) =
        some (glyph (by decide)
          ((quotient.zip (columns.map Prod.snd)).foldl (fun old (a,b) => moreSignificant old (digitOrder a b)) same)) ∧
      ComparisonLanes output y quotient.length ∧
      (∀ u v, y-2 ≤ v → (u ≠ -1 ∨ (v ≠ y-1 ∧ v ≠ y ∧ v ≠ y+2)) →
        InkDecimal.read output u v = InkDecimal.read input u v) ∧ TrialMarksOld input output := by
  have scanned (i : Nat) (within : i ≤ columns.length) :
      sees { input with pos := along input.pos west i } (.occupied (offset (-1) 0)) =
        decide (i < columns.length) := by
    change (input.ink _).isSome = _
    have address : shift (along input.pos west i) (offset (-1) 0).val =
        ((columns.length : Int)-(i : Int)-1,y) := by
      simp [along, shift, cursor, Int.sub_eq_add_neg, Int.add_assoc]
    rw [address, ink]
    by_cases inside : i < columns.length
    · let j := columns.length-(i+1)
      have location : (columns.length : Int)-(i : Int)-1 = j := by dsimp [j]; omega
      have present : j < columns.length := by dsimp [j]; omega
      rw [location]
      simp [show band.ink ((j : Int),y) = _ from ready.remainder j,
        List.getElem?_eq_getElem present, inside]
    · have atEdge : (columns.length : Int)-(i : Int)-1 = -1 := by omega
      rw [atEdge]
      have blank : band.ink (-1,y) = none := ready.flagMark
      simp [blank, inside]
  obtain ⟨head, front, rewound, headInk, headPos⟩ :=
    scan_runs (.occupied (offset (-1) 0)) west input columns.length scanned
  have headHere : head.pos = (0,y) := by simp [headPos, along, cursor, shift]; omega
  have oldInk := headInk.trans ink
  have flagBlank : sample head mask = none := by
    simpa [sample, shift, headHere, oldInk, InkDecimal.read] using ready.flagMark
  let seeded := write head mask (glyph (by decide) same)
  have seedRan := startSign_runs head flagBlank
  have seedEffect (u v : Int) : InkDecimal.read seeded u v =
      if (u,v) = (-1,y) then some (glyph (by decide) same) else InkDecimal.read band u v := by
    simp [seeded, write, shift, headHere, oldInk, InkDecimal.read]
  have seededBand : CompareBand seeded y quotient (columns.map Prod.snd) same := by
    refine ⟨headHere, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [seedEffect, ite_eq_right (by simp; omega)]
      exact ready.quotientTrack i
    · intro u
      change InkDecimal.read seeded u _ = _
      rw [seedEffect, ite_eq_right (by simp; omega)]
      by_cases right : 0 ≤ u
      · rw [ite_eq_left right]
        let i := u.toNat
        have atI : u = (i : Int) := by dsimp [i]; omega
        simp only [Int.sub_zero]
        change InkDecimal.read band u (y-2) = (columns.map Prod.snd)[i]?.map digitGlyph
        have h := ready.divisor i
        rw [← atI] at h
        simpa [List.getElem?_map, Option.map_map] using h
      · rw [ite_eq_right right]
        exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
    · simp [seedEffect]
    · rw [seedEffect, ite_eq_right (by simp; omega)]
      exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
    · intro u v lo
      rw [seedEffect, ite_eq_right (by simp; omega)]
      exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  have returnStart : InkDecimal.read seeded (-1) (y+2) = none := by
    rw [seedEffect, ite_eq_right (by simp; omega)]
    exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  obtain ⟨bottom, middle, compared, last, rails, rightRungs, clearReturns, leftClear, trialClear, comparedFrame, compareMarks⟩ :=
    compareSweep_runs seeded y quotient (columns.map Prod.snd) same (by simpa using width) seededBand returnStart
  have railStarts : InkDecimal.read seeded (-1) (y+1) = none := by
    rw [seedEffect, ite_eq_right (by simp; omega)]
    exact ready.blank _ _ (by omega) (by unfold BandSlots; omega)
  obtain ⟨output, returnedActions, returned, atEnd, sign, returnFrame, returnMarks⟩ :=
    returnSign_runs bottom y quotient.length _ last.cursor last.orderMark
      (fun i h => by simpa [railStarts] using rails i h) clearReturns
  obtain ⟨actions, ran⟩ := runs_then ⟨front,rewound⟩ (runs_then seedRan (runs_then ⟨middle,compared⟩ ⟨returnedActions,returned⟩))
  refine ⟨output, actions, ran, atEnd, sign, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i pos within
    rw [returnFrame _ _ (by intro j hj; simp)]
    exact rightRungs i pos within
  · intro i within u left
    rw [returnFrame _ _ (by
      intro j hj eq
      have height := congrArg Prod.snd eq
      simp at height
      omega)]
    exact leftClear i within u left
  · intro i within u
    rw [returnFrame _ _ (by
      intro j hj eq
      have height := congrArg Prod.snd eq
      simp at height
      omega)]
    exact trialClear i within u
  · intro u v below
    rw [returnFrame _ _ (by
      intro j hj eq
      have height := congrArg Prod.snd eq
      simp at height
      omega)]
    exact last.clear _ _ below
  · intro u v upper away
    have offRoute (i : Nat) (_ : i ≤ quotient.length) : (u,v) ≠ (-1,y-7*(i : Int)+2) := by
      intro hit
      have ⟨hu,hv⟩ := Prod.mk.inj hit
      have iZero : i = 0 := by omega
      simp [iZero] at hv
      omega
    rw [returnFrame _ _ offRoute, comparedFrame _ _ (by omega) (by
      intro hit
      have ⟨hu,hv⟩ := Prod.mk.inj hit
      omega), seedEffect, ite_eq_right (by intro hit; have ⟨hu,hv⟩ := Prod.mk.inj hit; omega)]
    simp [InkDecimal.read, ink]
  · intro v mark small large shown
    have old := compareMarks v mark small large (returnMarks v mark small large shown)
    rw [seedEffect] at old
    split at old
    · have height := congrArg Fin.val (Option.some.inj old)
      change 1 = mark.val at height
      omega
    · simpa [InkDecimal.read, ink] using old

end Grade4.InkFactors
