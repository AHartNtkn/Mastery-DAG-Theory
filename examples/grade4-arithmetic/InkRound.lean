import InkPlaces

/-! Rounding by clearing discarded digits and using the ordinary addition carry. -/

set_option autoImplicit false

namespace Grade4.InkRound
open Ink Ink.Procedure Ink.Preparation Grade4.InkDecimal Grade4.InkBand Grade4.InkPlaces

private abbrev place := offset 0 (-2)
private abbrev below : Sensor limits := .isGlyph place (digitGlyph 0)
private abbrev prior := offset (-1) 0
private abbrev digitPort := offset 0 (-1)
private abbrev carryPort := offset 0 2

private def zeroTable : Recollection limits :=
  ⟨digitPort, [], by decide, by decide, by decide, [(digitGlyph 0, [])], by decide⟩

private def threshold (digit : Digit) : Carry := if 5 ≤ digit.val then 1 else 0

private def thresholdTable : Recollection limits :=
  ⟨carryPort, [prior], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) threshold, by decide⟩

private def clear : Code limits := .inferAt zeroTable (.move east .stop)
private def discard : Code limits := .sweep below clear .stop

/-- Write zeros for discarded places, then round the retained columns by addition. -/
def roundProgram : Code limits := append discard (.inferAt thresholdTable program)

def roundColumns (cols : Columns) : Board limits :=
  ⟨fun (x,y) => if x < 0 then none else
    if y = 0 then cols[x.toNat]?.map (digitGlyph ∘ Prod.fst) else
    if y = 1 then cols[x.toNat]?.map (fun _ => digitGlyph 0) else
    if y = -2 then cols[x.toNat]?.map (digitGlyph ∘ Prod.snd) else
    if y = 5 ∧ x.toNat = cols.length then some 19 else none, (0,0)⟩

def displayRound (input : RoundToPlaceInput) : Board limits :=
  roundColumns (decimalColumns input.1 input.2.value)

def readRound := InkDecimal.readout

private theorem clear_runs (board : Board limits) (x : Int)
    (cursor : board.pos = (x,0)) (fresh : read board x (-1) = none) :
    let written := write board digitPort (digitGlyph 0)
    ∃ actions, Runs clear board (moveBy east written,true) actions := by
  let written := write board digitPort (digitGlyph 0)
  have filled : fill zeroTable board = some written := by
    have blank : sample board digitPort = none := by
      simpa [sample, shift, cursor, InkDecimal.read] using fresh
    simp [fill, zeroTable, blank, unanimous, written, write, guard, bind, Option.bind, pure]
    rfl
  refine ⟨[.lookup digitPort [] (sample written digitPort), .move east],
    ⟨3, [lookup zeroTable, walk], ?_⟩⟩
  simp only [clear, evaluate, filled, bind, Option.bind, pure]
  rfl

private theorem discard_runs (cols : Columns) (e : Nat)
    (mark : cols[e]?.map Prod.snd = some 1)
    (zeros : ∀ i : Nat, i < e → cols[i]?.map Prod.snd = some 0) :
    let input := roundColumns cols
    ∃ output actions, Runs discard input (output,true) actions ∧
      output.pos = ((e : Int),0) ∧
      ∀ u v, read output u v =
        if v = -1 ∧ 0 ≤ u ∧ u < (e : Int) then some (digitGlyph 0) else read input u v := by
  let input := roundColumns cols
  let invariant (i : Nat) (current : Board limits) :=
    current.pos = ((i : Int),0) ∧ ∀ u v, read current u v =
      if v = -1 ∧ 0 ≤ u ∧ u < (i : Int) then some (digitGlyph 0) else read input u v
  have marker (i : Nat) (current : Board limits) (valid : invariant i current) :
      sample current place = (cols[i]?.map Prod.snd).map digitGlyph := by
    change read current (shift current.pos place.val).1 (shift current.pos place.val).2 = _
    rw [valid.1]
    change read current i (-2) = _
    rw [valid.2]
    simp [input, roundColumns, InkDecimal.read, Option.map_map, Function.comp_def, show ¬(i : Int) < 0 by omega]
  have advance (i : Nat) (within : i < e) (current : Board limits) (valid : invariant i current) :
      sees current below = true ∧ ∃ next actions,
        Runs clear current (next,true) actions ∧ invariant (i+1) next := by
    have fresh : read current i (-1) = none := by
      rw [valid.2]
      simp [input, roundColumns, InkDecimal.read]
    obtain ⟨actions, ran⟩ := clear_runs current i valid.1 fresh
    let next := moveBy east (write current digitPort (digitGlyph 0))
    refine ⟨by simp [sees, marker i current valid, zeros i within], next, actions, ran, ?_, ?_⟩
    · simp [next, moveBy, write, shift, valid.1]
    · intro u v
      have written : read next u v =
          if (u,v) = ((i : Int),-1) then some (digitGlyph 0) else read current u v := by
        simp [next, moveBy, write, shift, valid.1, InkDecimal.read]
      rw [written, valid.2]
      simp only [Prod.mk.injEq]
      split <;> split <;> (try split) <;> simp_all <;> omega
  have halt (current : Board limits) (valid : invariant e current) :
      sees current below = false := by
    change (sample current place == some (digitGlyph 0)) = false
    rw [marker e current valid, mark]
    decide
  exact InkBand.sweep_runs below clear invariant e advance halt input ⟨rfl, fun u v => by
    rw [ite_eq_right (by omega)]⟩

private theorem seed_runs (board : Board limits) (x : Int) (digit : Digit)
    (cursor : board.pos = (x,0))
    (source : read board (x-1) 0 = some (digitGlyph digit)) (fresh : read board x 2 = none) :
    ∃ actions, Runs (.inferAt thresholdTable .stop) board
      (write board carryPort (carryGlyph (threshold digit)),true) actions := by
  have filled : fill thresholdTable board = some (write board carryPort (carryGlyph (threshold digit))) := by
    apply unary_fill (apply := threshold) rfl
    · simpa [thresholdTable, sample, shift, cursor, InkDecimal.read] using fresh
    · have seen : sample board prior = some (digitGlyph digit) := by
        simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using source
      change (do let d ← sample board prior; some [d]) = _
      rw [seen]
      rfl
  exact ⟨_, standalone_lookup_runs filled⟩


private theorem clear_prefix (board : Board limits) (x : Int) (count width value : Nat)
    (suffix : outputValue board (x+count) width = some value)
    (clearedCells : ∀ i : Nat, i < count → ∃ digit : Digit,
      read board (x+i) 0 = some (digitGlyph digit) ∧
      read board (x+i) 1 = some (digitGlyph 0) ∧
      read board (x+i) (-1) = some (digitGlyph 0) ∧ read board (x+i) 5 = none) :
    outputValue board x (count+width) = some (10^count*value) := by
  induction count generalizing x with
  | zero => simpa using suffix
  | succ count ih =>
    obtain ⟨d, left, right, cleared, boundary⟩ := clearedCells 0 (by omega)
    simp only [Int.natCast_zero, Int.add_zero] at left right cleared boundary
    have shiftIndex (i : Nat) : x + 1 + (i : Int) = x + ((i+1 : Nat) : Int) := by omega
    have rest := ih (x+1) (by simpa [shiftIndex] using suffix)
      (fun i hi => by simpa [shiftIndex] using clearedCells (i+1) (by omega))
    unfold outputValue at rest
    rw [show count + 1 + width = count + width + 1 by omega]
    simp [outputValue, outputValueWith, left, right, cleared, boundary, glyph, d.isLt,
      guard, bind, pure, Option.bind, rest, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

private theorem round_runs (cols : Columns) (e : Nat) (positive : 0 < e) (fits : e < cols.length)
    (mark : cols[e]?.map Prod.snd = some 1)
    (zeros : ∀ i : Nat, i < e → cols[i]?.map Prod.snd = some 0) :
    ∃ output actions, Runs roundProgram (roundColumns cols) (output,true) actions ∧
      readRound output = some (10^e *
        (inputValue Prod.fst (cols.drop e) + (threshold cols[e-1].1).val)) ∧
      read output (-1) (-1) = none := by
  let input := roundColumns cols
  obtain ⟨lower, lowerActions, lowRun, cursor, cells⟩ := discard_runs cols e mark zeros
  have lastFits : e-1 < cols.length := by omega
  let last := cols[e-1].1
  have predecessor : read lower ((e : Int)-1) 0 = some (digitGlyph last) := by
    rw [cells]
    have index : (e : Int)-1 = ((e-1 : Nat) : Int) := by omega
    simp [index, roundColumns, last, InkDecimal.read, List.getElem?_eq_getElem lastFits,
      Function.comp_def, show ¬((e-1 : Nat) : Int) < 0 by omega]
  have fresh : read lower e 2 = none := by
    rw [cells]
    simp [roundColumns, InkDecimal.read]
  obtain ⟨seedActions, seeded⟩ := seed_runs lower e last cursor predecessor fresh
  let start := write lower carryPort (carryGlyph (threshold last))
  let upper := (cols.drop e).map fun p => (p.1, (0 : Digit))
  have readStart (u v : Int) : read start u v =
      if (u,v) = ((e : Int),2) then some (carryGlyph (threshold last)) else read lower u v := by
    simp [start, write, InkDecimal.read, shift, cursor]
  have bound (i : Nat) : e+i = cols.length ↔ i = cols.length-e := by omega
  have ready : Ready start e upper (threshold last) := by
    refine ⟨cursor, ?_, ?_, ?_, by simp [readStart], ?_, ?_, ?_, ?_⟩
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [roundColumns, InkDecimal.read, upper, bound, show ¬(e : Int) + (i : Int) < 0 by omega,
        show ((e : Int)+(i : Int)).toNat = e+i by omega]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [roundColumns, InkDecimal.read, upper, show ¬(e : Int)+(i : Int) < 0 by omega,
        show ((e : Int)+(i : Int)).toNat = e+i by omega,
        List.getElem?_map, List.getElem?_drop, Option.map_map, Function.comp_def]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [roundColumns, InkDecimal.read, upper, show ¬(e : Int)+(i : Int) < 0 by omega,
        show ((e : Int)+(i : Int)).toNat = e+i by omega,
        List.getElem?_map, List.getElem?_drop, Option.map_map, Function.comp_def]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [ roundColumns, InkDecimal.read]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [ roundColumns, InkDecimal.read]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [ roundColumns, InkDecimal.read]
    · intro i
      rw [readStart]
      simp only [Prod.mk.injEq]
      rw [ite_eq_right (by omega), cells]
      simp [ roundColumns, InkDecimal.read, show ¬(e : Int)+(i : Int) < e by omega]
  obtain ⟨output, trace, ran, decoded, endCursor, untouched⟩ :=
    InkDecimal.sweep_runs upper start e (threshold last) ready
  obtain ⟨upperActions, labelled⟩ := eval_iff_exists_actions.mp ran
  obtain ⟨restActions, restRun⟩ := runs_then ⟨seedActions, seeded⟩ ⟨upperActions, _, trace, labelled⟩
  obtain ⟨actions, allRun⟩ := runs_then ⟨lowerActions, lowRun⟩ ⟨restActions, restRun⟩
  have passive (i : Nat) (hi : i < e) (y : Int) : read output i y = read lower i y := by
    rw [untouched _ _ (by omega), readStart]
    simp [show (i : Int) ≠ (e : Int) by omega]
  have kept (cs : Columns) : inputValue Prod.fst (cs.map fun p => (p.1, (0 : Digit))) =
      inputValue Prod.fst cs := by
    induction cs with
    | nil => rfl
    | cons h t ih => simp [inputValue, ih]
  have neutral (cs : Columns) : inputValue Prod.snd (cs.map fun p => (p.1, (0 : Digit))) = 0 := by
    induction cs with
    | nil => rfl
    | cons h t ih => simp [inputValue, ih]
  have whole := clear_prefix output 0 e upper.length _ (by simpa using decoded)
    (fun i hi => by
      have inside : i < cols.length := by omega
      refine ⟨cols[i].1, ?_, ?_, ?_, ?_⟩
      all_goals rw [Int.zero_add, passive i hi, cells]
      all_goals simp [ roundColumns, InkDecimal.read, List.getElem?_eq_getElem inside,
        show (i : Int) < e by omega, show i ≠ cols.length by omega, Function.comp_def])
  have width : e+upper.length = cols.length := by
    simp [upper]
    omega
  have endpoint : output.pos = ((cols.length : Int),0) := by
    rw [endCursor]
    congr 1
    omega
  have margin : read output (-1) (-1) = none := by
    rw [untouched _ _ (by omega), readStart, ite_eq_right (by simp), cells, ite_eq_right (by omega)]
    simp [roundColumns, InkDecimal.read]
  refine ⟨output, actions, allRun, ?_, margin⟩
  have nonempty : 0 < cols.length := by omega
  rw [width] at whole
  change outputValue output 0 cols.length = some (10^e *
    (inputValue Prod.fst ((cols.drop e).map fun p => (p.1, (0 : Digit))) +
     inputValue Prod.snd ((cols.drop e).map fun p => (p.1, (0 : Digit))) + (threshold last).val)) at whole
  rw [kept, neutral, Nat.add_zero] at whole
  simpa [readRound, readout, endpoint, nonempty, last] using whole


private theorem split_columns (n e : Nat) :
    (decimalColumns n (10^e)).drop e = decimalColumns (n / 10^e) 1 := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    have positive : 0 < 10^e := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, decimalColumns, ite_eq_right (show ¬ (n < 10 ∧ 10^e * 10 < 10) by omega)]
    simp only [List.drop_succ_cons]
    rw [show 10^e * 10 / 10 = 10^e by omega, ih, Nat.div_div_eq_div_mul, Nat.mul_comm 10]

private theorem prior_digit (n e : Nat) :
    ((decimalColumns n (10^(e+1)))[e]'(Nat.lt_trans (Nat.lt_succ_self _)
      (denominator_columns n (e+1)).1)).1 = units (n / 10^e) := by
  induction e generalizing n with
  | zero =>
    have cols : decimalColumns n 10 = (units n, 0) :: decimalColumns (n/10) 1 := by
      rw [decimalColumns]; simp [units]
    simp [cols]
  | succ e ih =>
    have positive : 0 < 10^(e+1) := Nat.pow_pos (by decide)
    have cols : decimalColumns n (10^(e+1+1)) =
        (units n, units (10^(e+1+1))) :: decimalColumns (n/10) (10^(e+1)) := by
      rw [Nat.pow_succ _ (e+1), decimalColumns,
        ite_eq_right (show ¬ (n < 10 ∧ 10^(e+1) * 10 < 10) by omega)]
      rw [show 10^(e+1) * 10 / 10 = 10^(e+1) by omega]
    simpa [cols, Nat.pow_succ _ e, Nat.div_div_eq_div_mul, Nat.mul_comm 10] using ih (n/10)

theorem rounding_keeps_margin (input : RoundToPlaceInput) :
    ∃ output actions answer, Runs roundProgram (displayRound input) (output,true) actions ∧
      readRound output = some answer ∧ roundToPlaceCorrect input answer ∧ read output (-1) (-1) = none := by
  obtain ⟨n, place⟩ := input
  let k : Nat := match place with | .tens => 0 | .hundreds => 1 | .thousands => 2
  have scale : place.value = 10^(k+1) := by cases place <;> rfl
  obtain ⟨fits, mark, zeros⟩ := denominator_columns n (k+1)
  obtain ⟨output, actions, ran, result, margin⟩ := round_runs _ (k+1) (by omega) fits mark zeros
  refine ⟨output, actions, _, by simpa [displayRound, scale] using ran, result, ?_, margin⟩
  rw [split_columns, (decimalColumns_values (n / 10^(k+1)) 1).1]
  have digit : (decimalColumns n (10^(k+1)))[k+1-1].1 = units (n / 10^k) := by
    simpa using prior_digit n k
  rw [digit]
  cases place
  · have same : 5 ≤ n % 10 ↔ 10 ≤ 2 * (n % 10) := by omega
    simp [k, roundToPlaceCorrect, RoundPlace.value, units, threshold, same]
    by_cases h : 10 ≤ 2 * (n % 10) <;> simp [h, Nat.mul_comm]
  · have same : 5 ≤ n/10 % 10 ↔ 100 ≤ 2 * (n % 100) := by omega
    simp [k, roundToPlaceCorrect, RoundPlace.value, units, threshold, same]
    by_cases h : 100 ≤ 2 * (n % 100) <;> simp [h, Nat.mul_comm]
  · have same : 5 ≤ n/100 % 10 ↔ 1000 ≤ 2 * (n % 1000) := by omega
    simp [k, roundToPlaceCorrect, RoundPlace.value, units, threshold, same]
    by_cases h : 1000 ≤ 2 * (n % 1000) <;> simp [h, Nat.mul_comm]

theorem solves_roundToPlace (input : RoundToPlaceInput) :
    ∃ output actions answer, Runs roundProgram (displayRound input) (output,true) actions ∧
      readRound output = some answer ∧ roundToPlaceCorrect input answer := by
  obtain ⟨output, actions, answer, ran, read, correct, _⟩ := rounding_keeps_margin input
  exact ⟨output, actions, answer, ran, read, correct⟩

theorem round_cold {mastered : Code limits → Prop} :
    Achievable weights mastered roundProgram 218 105 :=
  ⟨roundProgram, Equivalent.refl _, .sweep (.lookup (.move .stop))
    (.lookup (.sweep (.lookup finish_cold) .stop))⟩


private theorem suffix_invoked :
    ∃ board input,
      (SweepHead (Completed roundProgram) below clear input ∧ sees input below = false) ∧
      fill thresholdTable input = some board := by
  have printed : decimalColumns 0 10 = [(0,0),(0,1)] := by
    rw [decimalColumns]
    change (units 0, units 10) :: decimalColumns 0 1 = _
    rw [decimalColumns]
    rfl
  let original := roundColumns [(0,0),(0,1)]
  let lower := moveBy east (write original digitPort (digitGlyph 0))
  let seeded := write lower carryPort (carryGlyph 0)
  obtain ⟨output, actions, _, ran, _, _⟩ := solves_roundToPlace (0,.tens)
  have entry : Completed roundProgram original := ⟨(output,true), actions, by
    change Runs roundProgram (roundColumns (decimalColumns 0 10)) (output,true) actions at ran
    simpa [printed] using ran⟩
  obtain ⟨clearActions, cleared⟩ := clear_runs original 0 rfl rfl
  exact ⟨seeded, lower, ⟨.advance (.entry entry) (by decide) cleared, by decide⟩, rfl⟩

/-- A mastered addition sweep handles the retained digits as a single reused segment. -/
theorem round_after_addition {mastered : Code limits → Prop} (known : Available mastered program) :
    Achievable weights mastered roundProgram 39 12 := by
  have reuse : Derives weights mastered (fun board => ∃ input,
      (SweepHead (Completed roundProgram) below clear input ∧ sees input below = false) ∧
        fill thresholdTable input = some board) program 18 4 :=
    Derives.reuse (rest := .stop) suffix_invoked known .stop
  exact ⟨roundProgram, Equivalent.refl _, .sweep (.lookup (.move .stop))
    (.lookup reuse)⟩

end Grade4.InkRound
