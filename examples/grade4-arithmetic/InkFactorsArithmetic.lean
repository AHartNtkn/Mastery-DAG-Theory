import InkFactors
import Methods

/-! Arithmetic of the quotient comparison and the factor-pair outcomes. -/

set_option autoImplicit false

namespace Grade4.InkFactors
open InkDecimal InkBand

/-- Encode the comparison of two natural numbers using the three order glyphs. -/
def naturalOrder (a b : Nat) : Sign :=
  if a < b then less else if a = b then same else greater

/-- The comparison begins at the units. A more significant difference overrides it. -/
def comparePairs (pairs : Columns) (initial : Sign) : Sign :=
  pairs.foldl (fun earlier (a,b) => moreSignificant earlier (digitOrder a b)) initial

private theorem digitOrder_naturalOrder (a b : Digit) :
    digitOrder a b = naturalOrder a.val b.val := rfl

/-- At equal values, comparison retains its incoming sign. Otherwise the sign of
the most significant unequal digit determines the order of the numbers. -/
theorem comparePairs_correct (pairs : Columns) (initial : Sign) :
    comparePairs pairs initial =
      moreSignificant initial (naturalOrder (inputValue Prod.fst pairs) (inputValue Prod.snd pairs)) := by
  induction pairs generalizing initial with
  | nil => simp [comparePairs, inputValue, naturalOrder, InkFractionOrder.significant, same]
  | cons pair pairs ih =>
    obtain ⟨a,b⟩ := pair
    have leftDigit := a.isLt
    have rightDigit := b.isLt
    rw [show comparePairs ((a,b)::pairs) initial =
      comparePairs pairs (moreSignificant initial (digitOrder a b)) from rfl, ih, digitOrder_naturalOrder]
    simp only [inputValue]
    generalize inputValue Prod.fst pairs = left
    generalize inputValue Prod.snd pairs = right
    change moreSignificant (moreSignificant initial (naturalOrder a.val b.val))
      (naturalOrder left right) =
        moreSignificant initial (naturalOrder (a.val+10*left) (b.val+10*right))
    by_cases hl : left < right
    · have smaller : a.val + 10*left < b.val + 10*right := by omega
      simp [naturalOrder, InkFractionOrder.significant, same, less, greater, hl, smaller]
    · by_cases equal : left = right
      · subst right
        have lt : a.val + 10*left < b.val + 10*left ↔ a.val < b.val := by omega
        by_cases lowLt : a.val < b.val <;> by_cases lowEq : a.val = b.val <;>
          simp [naturalOrder, InkFractionOrder.significant, same, less, greater, lt, hl, lowLt, lowEq]
      · have larger : b.val+10*right < a.val+10*left := by omega
        simp [naturalOrder, InkFractionOrder.significant, same, less, greater, hl, equal, show ¬ a.val+10*left < b.val+10*right by omega,
          show a.val+10*left ≠ b.val+10*right by omega]

/-- Once the divisor exceeds its quotient, no unexamined factor pair can remain. -/
theorem no_later_pair (n trial quotient remainder : Nat)
    (_positive : 0 < trial) (division : n = quotient * trial + remainder)
    (remainderBound : remainder < trial) (below : quotient < trial) :
    ¬ ∃ d e, trial ≤ d ∧ trial ≤ e ∧ n = d * e := by
  rintro ⟨d,e,small,large,product⟩
  have square := Nat.mul_le_mul small large
  have bound : (quotient+1) * trial ≤ trial * trial :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

/-- Exact division at an equal quotient gives one square root, not two factors. -/
theorem square_only_pair (n trial : Nat) (positive : 0 < trial) (square : n = trial * trial) :
    ∀ d e, trial ≤ d → trial ≤ e → n = d * e → d = trial ∧ e = trial := by
  intro d e small large product
  constructor
  · by_cases sameFactor : d = trial
    · exact sameFactor
    · have strict := Nat.mul_lt_mul_of_pos_right (show trial < d by omega) positive
      have bound := Nat.mul_le_mul_left d large
      omega
  · by_cases sameFactor : e = trial
    · exact sameFactor
    · have strict := Nat.mul_lt_mul_of_pos_left (show trial < e by omega) positive
      have bound := Nat.mul_le_mul_right e small
      omega


private theorem zipDigits_project (a b : List Digit) (width : a.length = b.length) :
    ((a.zip b).map Prod.fst = a) ∧ ((a.zip b).map Prod.snd = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons digit tail ih =>
    cases b with
    | nil => simp at width
    | cons other rest =>
      obtain ⟨first, second⟩ := ih rest (by simpa using width)
      simp [first, second]

private theorem compareTracks (a b : List Digit) (width : a.length = b.length) :
    (a.zip b).foldl (fun old (x,y) => moreSignificant old (digitOrder x y)) same =
      naturalOrder (digitValue a) (digitValue b) := by
  obtain ⟨left, right⟩ := zipDigits_project a b width
  have comparison := comparePairs_correct (a.zip b) same
  rw [InkDivide.inputValue_map, InkDivide.inputValue_map, left, right] at comparison
  change comparePairs (a.zip b) same = _
  rw [comparison]
  by_cases equal : naturalOrder (digitValue a) (digitValue b) = same <;> simp [InkFractionOrder.significant, same] at equal ⊢ <;> simp [equal]

open Ink Ink.Procedure Ink.Preparation InkDivide

/-- The loaded division interface used by factor search. The written answer
includes the active columns and the return route to the original worksheet. -/
def LoadedDivision (division : Code limits) : Prop :=
  ∀ (input : Board limits) (y : Int) (columns : Columns) (digits : List Digit),
    Band input y columns digits [] false →
    digits.length = columns.length →
    0 < inputValue Prod.snd columns →
    10 * inputValue Prod.snd columns ≤ 10 ^ columns.length →
    inputValue Prod.fst columns = 0 →
    ∃ (band output : Board limits) (actions : List (Action limits)) (level : Int)
      (result : Columns) (quotient : List Digit),
      Runs division input (output,true) actions ∧
      Band band level result [] quotient false ∧
      output.pos = ((result.length : Int),level) ∧ output.ink = band.ink ∧
      level + columns.length ≤ y ∧ level < y ∧ result.length = columns.length ∧ quotient.length = columns.length ∧
      inputValue Prod.snd result = inputValue Prod.snd columns ∧
      digitValue digits.reverse = digitValue quotient * inputValue Prod.snd result + inputValue Prod.fst result ∧
      inputValue Prod.fst result < inputValue Prod.snd result ∧ Rungs output columns.length level y ∧
      UpperFrame input output y ∧ RelayClear output level y

/-- The current fixed long-division program realizes the factor-search interface. -/
theorem longDivision_loaded : LoadedDivision InkDivide.program := by
  intro input y columns digits ready fullWidth positive fits zero
  obtain ⟨band, first, level, result, quotient, divided, final, _, strictlyBelow, length, quotientWidth,
    divisor, equation, remainder, rungs, upper, relay, travels⟩ :=
    accumulate_workspace_runs input y columns digits [] 0 ready positive fits (by simpa [zero] using positive)
      (by simp [zero,digitValue])
  have nonempty : digits ≠ [] := by
    intro empty
    subst digits
    have noColumns := List.eq_nil_of_length_eq_zero fullWidth.symm
    subst columns
    simp [inputValue] at positive
  have sameWidth : quotient.length = result.length := by simpa [quotientWidth, length] using fullWidth
  obtain ⟨edge, last, scanned, atEdge, unchanged⟩ := final.scanRight_runs
  obtain ⟨actions, ran⟩ := runs_then ⟨first,divided⟩ ⟨last,scanned⟩
  refine ⟨band, edge, actions, level, result, quotient, ran, final, atEdge, unchanged,
    by simpa [← fullWidth] using travels, strictlyBelow nonempty, length, sameWidth.trans length, divisor, ?_, remainder, ?_, ?_, ?_⟩
  · simpa [fold_big_endian] using equation
  · obtain ⟨steps, bottom, occupied⟩ := rungs
    exact ⟨steps, bottom, fun i hi j hj => runs_keeps scanned _ (occupied i hi j hj)⟩
  · exact ⟨fun u v allowed => by simpa [InkDecimal.read, unchanged] using upper.above u v allowed,
      fun v g high written => upper.margin v g high (by simpa [InkDecimal.read, unchanged] using written)⟩
  · intro i hi u left
    simpa [InkDecimal.read, unchanged] using relay i hi u left

/-- The shared trial procedure writes the correct outcome for the loaded divisor.
The quotient and remainder are the exact Euclidean answer, and the worksheet still
contains the factor pair if the remainder is zero. -/
theorem trial_using_division_runs (division : Code limits) (loaded : LoadedDivision division) (input : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (ready : Band input y columns digits [] false)
    (fullWidth : digits.length = columns.length)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (zero : inputValue Prod.fst columns = 0) :
    ∃ (output : Board limits) (actions : List (Action limits)) (level : Int) (result : Columns)
      (quotient : List Digit) (bit : Carry),
      Runs (append division inspectTrial) input (output,true) actions ∧ output.pos = (0,level) ∧
      level + columns.length ≤ y ∧ level < y ∧ result.length = columns.length ∧ quotient.length = columns.length ∧
      inputValue Prod.snd result = inputValue Prod.snd columns ∧
      digitValue digits.reverse = digitValue quotient * inputValue Prod.snd result + inputValue Prod.fst result ∧
      inputValue Prod.fst result < inputValue Prod.snd result ∧
      (bit = 0 ↔ inputValue Prod.fst result = 0) ∧
      InkDecimal.read output (-1) (level+3) =
        some (outcomeGlyph (outcome (naturalOrder (digitValue quotient) (inputValue Prod.snd result)) bit)) ∧
      (∀ i : Nat, InkDecimal.read output i level = result[i]?.map (digitGlyph ∘ Prod.fst)) ∧
      (∀ i : Nat, InkDecimal.read output i (level-2) = result[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      LeftTrack output (level+1) quotient ∧ Rungs output columns.length level y ∧
      (∀ u v, y+4 < v ∨ (u < 0 ∧ y-2 ≤ v) → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, v ≠ level+3 → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) ∧
      RelayClear output level y ∧
      ComparisonLanes output level quotient.length ∧ InkDecimal.read output (-1) (level+4) = none ∧
      InkDecimal.read output (-2) level = none := by
  obtain ⟨band, edge, first, level, result, quotient, divided, final, atEdge, unchanged,
    travels, lower, length, quotientWidth, divisor, equation, remainder, rungs, upper, relay⟩ :=
    loaded input y columns digits ready fullWidth positive fits zero
  have sameWidth : quotient.length = result.length := quotientWidth.trans length.symm
  obtain ⟨output, tail, bit, inspected, terminal, zeroTest, mark, remTrack, divTrack, quoTrack, lanes, clear, unreadDone, inspectFrame, inspectMarks⟩ :=
    inspectTrial_runs band edge level result quotient final atEdge unchanged sameWidth
  obtain ⟨actions, ran⟩ := runs_then ⟨first,divided⟩ ⟨tail,inspected⟩
  refine ⟨output, actions, level, result, quotient, bit, ran, terminal, travels, lower,
    length, quotientWidth, divisor, equation, remainder, ?_, ?_, remTrack, divTrack, quoTrack, ?_, ?_, ?_, ?_, lanes, clear, unreadDone⟩
  · simpa [← inputValue_map] using zeroTest
  · simpa [compareTracks quotient (result.map Prod.snd) (by simpa using sameWidth), ← inputValue_map] using mark
  · obtain ⟨steps, bottom, occupied⟩ := rungs
    exact ⟨steps, bottom, fun i hi j hj => runs_keeps inspected _ (occupied i hi j hj)⟩
  · obtain ⟨steps, atBottom, _⟩ := rungs
    intro u v region
    have positiveSteps : 0 < steps := by omega
    rw [inspectFrame _ _ (.inr (by omega)), upper.above _ _ region]
  · intro v mark away low high written
    exact upper.margin v mark (by omega) (by
      simpa [InkDecimal.read, unchanged] using inspectMarks v mark away low high written)
  · obtain ⟨steps, atBottom, _⟩ := rungs
    intro i within u left
    have relation : i ≤ steps := by omega
    have away : y-7*(i : Int)-2 = level-2 ∨ level+4 < y-7*(i : Int)-2 := by omega
    rw [inspectFrame _ _ away]
    exact relay i within u left

/-- The concrete shared trial is an instance of the loaded-division interface. -/
theorem testTrial_runs (input : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (ready : Band input y columns digits [] false)
    (fullWidth : digits.length = columns.length)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (zero : inputValue Prod.fst columns = 0) :
    ∃ (output : Board limits) (actions : List (Action limits)) (level : Int) (result : Columns)
      (quotient : List Digit) (bit : Carry),
      Runs testTrial input (output,true) actions ∧ output.pos = (0,level) ∧
      level + columns.length ≤ y ∧ level < y ∧ result.length = columns.length ∧ quotient.length = columns.length ∧
      inputValue Prod.snd result = inputValue Prod.snd columns ∧
      digitValue digits.reverse = digitValue quotient * inputValue Prod.snd result + inputValue Prod.fst result ∧
      inputValue Prod.fst result < inputValue Prod.snd result ∧
      (bit = 0 ↔ inputValue Prod.fst result = 0) ∧
      InkDecimal.read output (-1) (level+3) =
        some (outcomeGlyph (outcome (naturalOrder (digitValue quotient) (inputValue Prod.snd result)) bit)) ∧
      (∀ i : Nat, InkDecimal.read output i level = result[i]?.map (digitGlyph ∘ Prod.fst)) ∧
      (∀ i : Nat, InkDecimal.read output i (level-2) = result[i]?.map (digitGlyph ∘ Prod.snd)) ∧
      LeftTrack output (level+1) quotient ∧ Rungs output columns.length level y ∧
      (∀ u v, y+4 < v ∨ (u < 0 ∧ y-2 ≤ v) → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, v ≠ level+3 → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) ∧
      RelayClear output level y ∧
      ComparisonLanes output level quotient.length ∧ InkDecimal.read output (-1) (level+4) = none ∧
      InkDecimal.read output (-2) level = none := by
  exact trial_using_division_runs InkDivide.program longDivision_loaded input y columns digits
    ready fullWidth positive fits zero


/-- The completed physical trial establishes the exact workspace consumed by
the rematerialization of the next trial. -/
theorem testTrial_workspace_runs (input : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (ready : Band input y columns digits [] false)
    (above : InkDecimal.read input 0 (y+7) = none)
    (fullWidth : digits.length = columns.length)
    (positive : 0 < inputValue Prod.snd columns)
    (fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length)
    (zero : inputValue Prod.fst columns = 0) :
    ∃ (output : Board limits) (actions : List (Action limits)) (level : Int) (depth : Nat)
      (result : Columns) (quotient : List Digit) (bit : Carry),
      Runs testTrial input (output,true) actions ∧
      Reloadable output y level depth columns.length digits (result.map Prod.snd) ∧ level + columns.length ≤ y ∧ level < y ∧
      result.length = columns.length ∧ quotient.length = columns.length ∧
      inputValue Prod.snd result = inputValue Prod.snd columns ∧
      digitValue digits.reverse = digitValue quotient * inputValue Prod.snd result + inputValue Prod.fst result ∧
      inputValue Prod.fst result < inputValue Prod.snd result ∧
      (bit = 0 ↔ inputValue Prod.fst result = 0) ∧
      InkDecimal.read output (-1) (level+3) =
        some (outcomeGlyph (outcome (naturalOrder (digitValue quotient) (inputValue Prod.snd result)) bit)) ∧
      LeftTrack output (level+1) quotient ∧ InkDecimal.read output (-1) (level+4) = none ∧
      (∀ i : Nat, InkDecimal.read output i (level-2) = (result.map Prod.snd)[i]?.map digitGlyph) ∧
      (∀ u v, y+4 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, v ≠ level+3 → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) := by
  obtain ⟨output, actions, level, result, quotient, bit, ran, atEnd, travels, below, width, qWidth, divEq, valEq,
    remSmall, zeroBit, mark, remTrack, divTrack, quoTrack, rails, upper, oldMarks, relay, lanes, clear, unreadDone⟩ :=
    testTrial_runs input y columns digits ready fullWidth positive fits zero
  obtain ⟨depth, bottom, remainders⟩ := rails
  have onePlace : 0 < columns.length := by cases columns <;> simp_all [inputValue]
  have leftRows (i : Nat) (within : i ≤ depth+columns.length) (u : Int) (west : u < 0) :
      InkDecimal.read output u (y-7*(i : Int)-2) = none := by
    by_cases early : i ≤ depth
    · exact relay i (by omega) u west
    · let j := i-depth
      have atJ : y-7*(i : Int)-2 = level-7*(j : Int)-2 := by dsimp [j]; omega
      rw [atJ]
      exact lanes.leftSpare j (by rw [qWidth]; dsimp [j]; omega) u west
  have firstDigit : InkDecimal.read output 0 level ≠ some 19 := by
    have atUnits := remTrack 0
    simp only [Int.cast_ofNat_Int] at atUnits
    rw [atUnits]
    have inside : 0 < result.length := by omega
    rw [List.getElem?_eq_getElem inside]
    intro equal
    have glyphEq := Option.some.inj equal
    have valueEq := congrArg Fin.val glyphEq
    have bound := (result[0].1).isLt
    change result[0].1.val = 19 at valueEq
    omega
  have reload : Reloadable output y level depth columns.length digits (result.map Prod.snd) := by
    refine ⟨atEnd, unreadDone, bottom, ⟨depth, bottom, remainders⟩, onePlace, by simpa using width, fullWidth,
      (upper _ _ (.inl (by omega))).trans above, ?_, ?_, ?_, ?_, ?_, firstDigit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [upper _ _ (.inr ⟨by omega,by omega⟩)]
      exact ready.unreadTrack i
    · rw [upper _ _ (.inr ⟨by decide,by omega⟩)]
      exact ready.flagMark
    · intro i within j
      exact leftRows i within _ (by omega)
    · intro i within
      exact leftRows i within _ (by decide)
    · intro i pos within
      exact lanes.rails i pos (by omega)
    · apply lanes.below
      omega
    · intro i
      simpa [List.getElem?_map, Option.map_map] using divTrack i
    · simpa [bottom] using relay depth (by omega) (-1) (by decide)
    · intro i within j
      exact lanes.trialSpare i (by omega) j
    · intro i within
      exact lanes.trialSpare i (by omega) (-1)
    · intro u v deeper
      exact lanes.below u v (by omega)
    · intro u west
      exact lanes.trialSpare quotient.length (by omega) u |> fun h => by simpa [qWidth] using h
  refine ⟨output, actions, level, depth, result, quotient, bit, ran, reload, travels, below,
    width, qWidth, divEq, valEq, remSmall, zeroBit, mark, quoTrack, clear, ?_, fun u v h => upper u v (.inl h), oldMarks⟩
  intro i
  simpa [List.getElem?_map, Option.map_map] using divTrack i


/-- Classify a Euclidean trial by its quotient and remainder. -/
def arithmeticOutcome (quotient trial remainder : Nat) : Fin 4 :=
  if quotient < trial then 0
  else if remainder = 0 then if quotient = trial then 2 else 3
  else 1

theorem outcome_arithmetic (quotient trial remainder : Nat) (bit : Carry)
    (zeroBit : bit = 0 ↔ remainder = 0) :
    outcome (naturalOrder quotient trial) bit = arithmeticOutcome quotient trial remainder := by
  by_cases smaller : quotient < trial
  · simp [outcome, arithmeticOutcome, naturalOrder, smaller]
  · by_cases equal : quotient = trial <;> by_cases zero : remainder = 0 <;>
      simp [outcome, arithmeticOutcome, naturalOrder, smaller, equal, zero, zeroBit, same, less, greater] <;> decide

theorem arithmeticOutcome_continues (prime : Bool) (quotient trial remainder : Nat)
    (live : continues prime (arithmeticOutcome quotient trial remainder) = 1) : trial ≤ quotient := by
  by_cases smaller : quotient < trial
  · have bad : continues prime 0 = 1 := by simpa [arithmeticOutcome, smaller] using live
    cases prime <;> contradiction
  · omega

private theorem incrementedColumns_values (trial : List Digit)
    (fits : digitValue trial + 1 < 10^trial.length) :
    inputValue Prod.fst ((incrementDigits 1 trial).1.map (fun d => (0,d))) = 0 ∧
    inputValue Prod.snd ((incrementDigits 1 trial).1.map (fun d => (0,d))) = digitValue trial + 1 := by
  have remZero (digits : List Digit) : inputValue Prod.fst (digits.map (fun d => (0,d))) = 0 := by
    induction digits <;> simp_all [inputValue]
  refine ⟨remZero _, ?_⟩
  rw [inputValue_map]
  simpa [List.map_map, Function.comp_def] using (incrementDigits_noOverflow trial fits).2

/-- Execute a complete search step, including the charged reload if its written
outcome calls for a further trial. -/
theorem searchStep_runs (prime : Bool) (input : Board limits) (y : Int) (columns : Columns)
    (digits : List Digit)
    (ready : Band input y columns digits [] false)
    (above : InkDecimal.read input 0 (y+7) = none)
    (fullWidth : digits.length = columns.length)
    (positive : 0 < inputValue Prod.snd columns)
    (padded : 10 * (digitValue digits.reverse + 1) ≤ 10 ^ columns.length)
    (trialFits : inputValue Prod.snd columns ≤ digitValue digits.reverse + 1)
    (emptyRem : inputValue Prod.fst columns = 0) :
    ∃ (output : Board limits) (actions : List (Action limits)) (level : Int) (quotient remainder : Nat),
      Runs (searchStep prime) input (output,true) actions ∧ level + columns.length ≤ y ∧ level < y ∧
      digitValue digits.reverse = quotient * inputValue Prod.snd columns + remainder ∧
      remainder < inputValue Prod.snd columns ∧
      InkDecimal.read output (-1) (level+3) =
        some (outcomeGlyph (arithmeticOutcome quotient (inputValue Prod.snd columns) remainder)) ∧
      (if continues prime (arithmeticOutcome quotient (inputValue Prod.snd columns) remainder) = 1 then
        ∃ (fresh : Columns) (nextLevel : Int), nextLevel+7 < level ∧ nextLevel < y ∧
          Band output nextLevel fresh digits [] false ∧ InkDecimal.read output 0 (nextLevel+7) = none ∧
          fresh.length = columns.length ∧ inputValue Prod.fst fresh = 0 ∧
          inputValue Prod.snd fresh = inputValue Prod.snd columns+1
      else output.pos = (0,level) ∧ InkDecimal.read output (-2) level = none) ∧
      (∃ trialDigits quotientDigits : List Digit,
        trialDigits.length = columns.length ∧ quotientDigits.length = columns.length ∧
        digitValue trialDigits = inputValue Prod.snd columns ∧ digitValue quotientDigits = quotient ∧
        (∀ i : Nat, InkDecimal.read output i (level-2) = trialDigits[i]?.map digitGlyph) ∧
        LeftTrack output (level+1) quotientDigits) ∧
      (∀ u v, y+4 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, v ≠ level+3 → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) := by
  have fits := Nat.le_trans (Nat.mul_le_mul_left 10 trialFits) padded
  obtain ⟨tested, first, level, depth, result, quotient, bit, ran, reload, travels, testBelow, resultWidth, qWidth, divisor,
    equation, remSmall, bitZero, writtenMark, factorTrack, vacant, trialTrack, prior, oldMarks⟩ :=
    testTrial_workspace_runs input y columns digits ready above fullWidth positive fits emptyRem
  let mark := arithmeticOutcome (digitValue quotient) (inputValue Prod.snd columns) (inputValue Prod.fst result)
  have markPhysically : InkDecimal.read tested (-1) (level+3) = some (outcomeGlyph mark) := by
    simpa [mark, outcome_arithmetic _ _ _ _ bitZero, divisor] using writtenMark
  obtain ⟨output, last, completed, branch, preserved, carry⟩ :=
    afterTest_runs prime tested y level depth columns.length digits (result.map Prod.snd)
      mark reload markPhysically vacant
  obtain ⟨actions, all⟩ := runs_then ⟨first, ran⟩ ⟨last, completed⟩
  refine ⟨output, actions, level, digitValue quotient, inputValue Prod.fst result, all, travels, testBelow,
    by simpa [divisor] using equation, by simpa [divisor] using remSmall,
    (preserved (-1) (level+3) (by simp) (.inl rfl)).trans markPhysically, ?_, ?_, ?_, ?_⟩
  rotate_left
  · refine ⟨result.map Prod.snd, quotient, by simpa using resultWidth, qWidth,
      by simpa [← inputValue_map] using divisor, rfl, ?_, ?_⟩
    · intro i
      rw [preserved _ _ (by simp) (.inr (.inr (.inl ⟨by omega,rfl⟩)))]
      exact trialTrack i
    · intro i
      rw [preserved _ _ (by simp) (.inr (.inr (.inr ⟨by omega,rfl⟩)))]
      exact factorTrack i
  · intro u v safe
    rw [preserved _ _ (by simp; omega) (.inr (.inl safe)), prior _ _ safe]
  · intro v mark away low high written
    by_cases atCarry : v = level+4
    · rw [atCarry,carry] at written
      have value := congrArg Fin.val (Option.some.inj written)
      have bit := (continues prime (arithmeticOutcome (digitValue quotient)
        (inputValue Prod.snd columns) (inputValue Prod.fst result))).isLt
      change (continues prime _).val = mark.val at value
      omega
    · rw [preserved _ _ (by simp [atCarry]) (.inl rfl)] at written
      exact oldMarks v mark away low high written
  change (if continues prime mark = 1 then _ else _)
  by_cases go : continues prime mark = 1
  · simp only [go, ↓reduceIte] at branch ⊢
    obtain ⟨loaded, gap⟩ := branch
    let fresh : Columns := ((incrementDigits 1 (result.map Prod.snd)).1.map (fun d => (0,d)))
    have bound : digitValue (result.map Prod.snd) + 1 < 10 ^ (result.map Prod.snd).length := by
      have qLarge := arithmeticOutcome_continues _ _ _ _ go
      have qPositive : 0 < digitValue quotient := by omega
      have enough := Nat.mul_le_mul_right (inputValue Prod.snd result) (show 1 ≤ digitValue quotient by omega)
      simp only [Nat.one_mul] at enough
      have full : 0 < 10 ^ columns.length := Nat.pow_pos (by decide)
      simp only [← inputValue_map, List.length_map, resultWidth]
      omega
    obtain ⟨initialRem, nextDiv⟩ := incrementedColumns_values (result.map Prod.snd) bound
    refine ⟨fresh, level-7*(columns.length : Int)-22, by omega, by omega, loaded, gap, ?_, initialRem, ?_⟩
    · simp [fresh, resultWidth]
    · simpa [fresh, ← inputValue_map, divisor] using nextDiv
  · simpa [go] using branch

end Grade4.InkFactors
