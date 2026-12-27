import InkGcdHandoff
import InkDivideFrame

/-! Unbounded correctness of the visible Euclidean loop and its displayed operands. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkGcd
open Ink Ink.Procedure Ink.Preparation InkDecimal InkDivide InkBand

private abbrev guardDivisor : Sensor limits := .occupied (offset 0 (-2))
private abbrev loop : Code limits := .sweep guardDivisor iteration .stop

private theorem digitBound (digits : List Digit) : digitValue digits < 10 ^ digits.length := by
  induction digits with
  | nil => simp [digitValue]
  | cons d ds ih =>
    simp only [digitValue, List.length_cons, Nat.pow_succ]
    have small := d.isLt
    omega

private theorem value_zero_columns (right : List Digit) :
    inputValue Prod.fst (right.map (fun d => (0,d))) = 0 := by
  induction right with
  | nil => rfl
  | cons d ds ih => simp [inputValue, ih]

private theorem new_divisor_value (columns : Columns) :
    inputValue Prod.snd (columns.map (fun p => (0,p.1))) = inputValue Prod.fst columns := by
  rw [inputValue_map, inputValue_map]
  simp [List.map_map, Function.comp_def]

private theorem finished_readout (board : Board limits) (y : Int) (digits : List Digit)
    (nonempty : 0 < digits.length) (cursor : board.pos = ((digits.length : Int),y))
    (track : LeftTrack board y digits) :
    readDigitsResult board = some (digitValue digits.reverse) := by
  have cell (i : Nat) (inside : i < digits.reverse.length) :
      board.ink (-((digits.length : Nat) : Int)-1+(i : Int),y) =
        digits.reverse[i]?.map digitGlyph := by
    let j := digits.length-1-i
    have addr : -((digits.length : Nat) : Int)-1+(i : Int) = -2-(j : Int) := by
      simp at inside
      dsimp [j]
      omega
    have bounds : j < digits.length := by simp at inside; dsimp [j]; omega
    rw [addr]
    have observed := track j
    rw [List.getElem?_eq_getElem bounds] at observed
    rw [List.getElem?_eq_getElem inside, List.getElem_reverse]
    exact observed
  have noTail := track digits.length
  have blank : InkDecimal.read board (-(digits.length : Int)-2) y = none := by
    simpa [show -2-(digits.length : Int) = -(digits.length : Int)-2 by omega] using noTail
  simpa [readDigitsResult, cursor, guard, bind, Option.bind, nonempty, blank] using
    readDigits_eq board (-(digits.length : Int)-1) y digits.reverse cell

/-- A live gcd result as contiguous big-endian digits. The cursor's column is the
track width, and its row is the row containing the result. -/
def ResultTrack (output : Board limits) (width value : Nat) : Prop :=
  ∃ digits : List Digit, digits.length = width ∧ output.pos.1 = (width : Int) ∧
    LeftTrack output output.pos.2 digits ∧ digitValue digits.reverse = value

/-- Shape of the finished gcd shelf, including the clear row below the answer. -/
def TerminalRows (board : Board limits) (width : Nat) : Prop :=
  board.ink (-1,board.pos.2) = none ∧
    (∀ u, u ≤ -1 → board.ink (u,board.pos.2-1) = none) ∧
    ∀ u : Int, 0 ≤ u → u ≤ (width : Int) →
      (board.ink (u,board.pos.2)).isSome = decide (u < (width : Int))

/-- The divisor decreases on every committing loop body. The final live dividend
is the gcd of the original pair. -/
private theorem loop_runs (board checked : Board limits) (y : Int) (columns : Columns)
    (digits : List Digit) (b i : Nat)
    (loaded : Band board y columns digits [] false)
    (fullWidth : digits.length = columns.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0) (bValue : inputValue Prod.snd columns = b)
    (fits : 10*b ≤ 10^columns.length)
    (sameInk : checked.ink = board.ink) (face : checked.pos = ((i : Int),y))
    (inside : i ≤ columns.length) (sense : sees checked guardDivisor = decide (b ≠ 0))
    (ended : b = 0 → i = columns.length) :
    ∃ output actions, Runs loop checked (output,true) actions ∧
      readDigitsResult output = some ((digitValue digits.reverse).gcd b) ∧
      output.pos.2 ≤ y ∧ (0 < b → output.pos.2 < y) ∧
      ResultTrack output digits.length ((digitValue digits.reverse).gcd b) ∧
      Covered output ((columns.length : Int)-1) output.pos.2 y ∧
      TerminalRows output columns.length ∧
      (∀ u v, (columns.length : Int) < u ∨ y+4 < v → output.ink (u,v) = checked.ink (u,v)) := by
  by_cases halt : b = 0
  · obtain ⟨actions, ran⟩ := repeat_stop guardDivisor iteration checked (by simp [sense, halt])
    have track : LeftTrack checked y digits := by
      intro k
      change checked.ink _ = _
      rw [sameInk]
      exact loaded.unreadTrack k
    have here : checked.pos = ((digits.length : Int),y) := by rw [face, ended halt, fullWidth]
    refine ⟨checked, actions, ran, by simpa [halt] using finished_readout checked y digits nonempty here track,
      by rw [here]; omega, by omega,
      ⟨digits, rfl, by rw [here], by simpa [here] using track, by simp [halt]⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · intro v low high
      have equals : v = y := by rw [here] at low; simp at low; omega
      subst v
      refine ⟨y, by omega, by omega, ?_⟩
      let i := columns.length-1
      have cell := loaded.remainder i
      have positive : 0 < columns.length := by omega
      have address : (i : Int) = (columns.length : Int)-1 := by dsimp [i]; omega
      have filled : board.ink ((columns.length : Int)-1,y) =
          (columns[i]?.map (digitGlyph ∘ Prod.fst)) := by simpa [InkDecimal.read, address] using cell
      rw [sameInk, filled, List.getElem?_eq_getElem (show i < columns.length by dsimp [i]; omega)]
      rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [face, sameInk]
        exact loaded.flagMark
      · intro u neg
        rw [face, sameInk]
        exact loaded.blank _ _ (by omega) (by unfold BandSlots; omega)
      · intro u lo hi
        rw [face, sameInk]
        let i := u.toNat
        have coordinate : (i : Int) = u := by dsimp [i]; omega
        have row := loaded.remainder i
        change board.ink ((i : Int),y) = _ at row
        rw [coordinate] at row
        rw [row]
        by_cases h : i < columns.length
        · rw [List.getElem?_eq_getElem h]
          simp [← coordinate,h]
        · rw [List.getElem?_eq_none (by omega)]
          simp [← coordinate,h]
  · have rewindRow := (bandDivisorRow loaded).congr (fun u => congrFun sameInk _)
    obtain ⟨head, h, rewound, headInk, headPos⟩ :=
      rewind_row_runs checked 0 y (-2) (columns.map Prod.snd) (offset (-1) (-2))
        rfl i (by simpa using inside) (by simpa using face) (by simpa [Int.sub_eq_add_neg] using rewindRow)
    have sameBoard : head = board := Board.mk.injEq .. |>.mpr
      ⟨headInk.trans sameInk, headPos.trans loaded.cursor.symm⟩
    subst head
    obtain ⟨divided, a, level, newCols, quotient, ran, ready, below, _, width, _, divisorEq, arithmetic, small, rungs, upper, _, _, safe, _⟩ :=
      accumulate_confined_runs board y columns digits [] 0 loaded (by omega) (by rwa [bValue])
        (by omega) (by simp [digitValue,zero])
    obtain ⟨scanned, s, scanRun, cursor, ink⟩ := ready.scanRight_runs
    obtain ⟨next, c, level', routed, routeBelow, nextBand, handoffGuide, handoffFrame⟩ :=
      handoff_frame_runs divided scanned level newCols quotient ready cursor ink
    obtain ⟨divisionActions, divisionRun⟩ := runs_then ⟨a, ran⟩ ⟨s, scanRun⟩
    let nextCols : Columns := newCols.map (fun p => (0,p.1))
    let nextDigits := (newCols.map Prod.snd).reverse
    let rem := inputValue Prod.fst newCols
    have remLt : rem < b := by dsimp [rem]; omega
    have nextB : inputValue Prod.snd nextCols = rem := new_divisor_value newCols
    have nextA : digitValue nextDigits.reverse = b := by
      simpa [nextDigits, ← inputValue_map] using divisorEq.trans bValue
    have remEq : digitValue digits.reverse % b = rem := by
      rw [fold_big_endian, Nat.mul_zero, Nat.add_zero, divisorEq, bValue] at arithmetic
      rw [arithmetic, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt remLt]
    have nextFit : 10 * rem ≤ 10 ^ nextCols.length := by
      simp only [nextCols, List.length_map, width]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt remLt)) fits
    obtain ⟨checked', d, i', reread, ink', face', bound', sense', ended'⟩ :=
      scanDivisor_runs next level' (nextCols.map Prod.snd) nextBand.cursor (bandDivisorRow nextBand)
    have value' : digitValue (nextCols.map Prod.snd) = rem := by rwa [← inputValue_map]
    obtain ⟨output, tail, later, answer, finalBelow, _, resultTrack, lastGuide, terminal, tailFrame⟩ :=
      loop_runs next checked' level' nextCols nextDigits rem i' nextBand (by simp [nextDigits, nextCols])
        (by simpa [nextDigits, width, ← fullWidth] using nonempty)
        (by simpa [nextCols, List.map_map, Function.comp_def] using
          value_zero_columns (newCols.map Prod.fst)) nextB nextFit ink' face' (by simpa using bound')
        (by simpa only [value'] using sense')
        (by simpa only [value', List.length_map] using ended')
    have step := runs_then ⟨h, rewound⟩ (runs_then ⟨divisionActions, divisionRun⟩ (runs_then ⟨c,routed⟩ ⟨d,reread⟩))
    obtain ⟨actions, across⟩ := repeat_step guardDivisor iteration (by simp [sense, halt]) step ⟨tail, later⟩
    have gcdEq : (digitValue digits.reverse).gcd b = b.gcd rem := by
      rw [Nat.gcd_comm (digitValue digits.reverse) b, Nat.gcd_rec b, remEq, Nat.gcd_comm]
    have widthEq : nextDigits.length = digits.length := by simp [nextDigits, width, fullWidth]
    refine ⟨output, actions, across, by simpa only [gcdEq, nextA] using answer, by omega, by omega,
      by simpa only [gcdEq, nextA, widthEq] using resultTrack, ?_, ?_, ?_⟩
    · have stays (site : Site) (occupied : (next.ink site).isSome) : (output.ink site).isSome :=
        runs_keeps later _ (by simpa [ink'] using occupied)
      have nearDivide := (divisionRungs_covered rungs (by omega)).keep
        (fun site occupied => stays _ (runs_keeps routed _ (by simpa [ink] using occupied)))
      have nearHandoff := (handoffGuide (by omega)).keep stays
      exact (by simpa [nextCols,width] using lastGuide :
        Covered output ((columns.length : Int)-1) output.pos.2 level').join
        ((by simpa [width] using nearHandoff :
           Covered output ((columns.length : Int)-1) level' level).join nearDivide)
    · simpa [nextCols,width] using terminal
    · intro u v preserved
      have lastOutside : (nextCols.length : Int) < u ∨ level'+4 < v := by
        simp [nextCols,width]
        omega
      have routeOutside : (newCols.length : Int) ≤ u ∨ level-2 ≤ v := by
        rw [width]
        omega
      have divideKeeps : divided.ink (u,v) = board.ink (u,v) := by
        rcases preserved with right | upperClear
        · let reg := DivisionRegion (digits.length+([] : List Digit).length) columns.length y
          letI : DecidablePred reg := fun p => by unfold reg DivisionRegion; infer_instance
          exact Ink.Procedure.confines_frame reg ran safe (u,v) (by
            unfold reg DivisionRegion
            omega)
        · exact upper.above _ _ (Or.inl upperClear)
      rw [tailFrame u v lastOutside, ink', handoffFrame u v routeOutside, ink, divideKeeps, sameInk]
termination_by b

/-- Start Euclid on a fully loaded band, including a zero starting divisor. -/
theorem program_frame_runs (board : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (loaded : Band board y columns digits [] false)
    (fullWidth : digits.length = columns.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0)
    (fits : 10*inputValue Prod.snd columns ≤ 10^columns.length) :
    ∃ output actions, Runs program board (output,true) actions ∧
      readDigitsResult output = some ((digitValue digits.reverse).gcd (inputValue Prod.snd columns)) ∧
      output.pos.2 ≤ y ∧ (0 < inputValue Prod.snd columns → output.pos.2 < y) ∧
      ResultTrack output digits.length ((digitValue digits.reverse).gcd (inputValue Prod.snd columns)) ∧
      Covered output ((columns.length : Int)-1) output.pos.2 y ∧
      TerminalRows output columns.length ∧
      (∀ u v, (columns.length : Int) < u ∨ y+4 < v → output.ink (u,v) = board.ink (u,v)) := by
  obtain ⟨checked, first, i, scanned, ink, face, inside, sense, ended⟩ :=
    scanDivisor_runs board y (columns.map Prod.snd) loaded.cursor (bandDivisorRow loaded)
  obtain ⟨output, tail, ran, result, yBound, below, track, covered, terminal, frame⟩ :=
    loop_runs board checked y columns digits (inputValue Prod.snd columns) i loaded fullWidth nonempty
      zero rfl fits ink face (by simpa using inside)
      (by simpa only [← inputValue_map] using sense)
      (by simpa only [← inputValue_map, List.length_map] using ended)
  obtain ⟨actions, ran⟩ := runs_then ⟨first, scanned⟩ ⟨tail, ran⟩
  exact ⟨output, actions, ran, result, yBound, below, track, covered, terminal, fun u v outside => (frame u v outside).trans (congrFun ink _)⟩


theorem program_tracks_runs (board : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (loaded : Band board y columns digits [] false)
    (fullWidth : digits.length = columns.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0)
    (fits : 10*inputValue Prod.snd columns ≤ 10^columns.length) :
    ∃ output actions, Runs program board (output,true) actions ∧
      readDigitsResult output = some ((digitValue digits.reverse).gcd (inputValue Prod.snd columns)) ∧
      (0 < inputValue Prod.snd columns → output.pos.2 < y) ∧
      ResultTrack output digits.length ((digitValue digits.reverse).gcd (inputValue Prod.snd columns)) ∧
      Covered output ((columns.length : Int)-1) output.pos.2 y := by
  obtain ⟨out,actions,ran,value,_,lower,track,covered,_,_⟩ :=
    program_frame_runs board y columns digits loaded fullWidth nonempty zero fits
  exact ⟨out,actions,ran,value,lower,track,covered⟩

theorem program_runs (board : Board limits) (y : Int) (columns : Columns) (digits : List Digit)
    (loaded : Band board y columns digits [] false)
    (fullWidth : digits.length = columns.length) (nonempty : 0 < digits.length)
    (zero : inputValue Prod.fst columns = 0)
    (fits : 10*inputValue Prod.snd columns ≤ 10^columns.length) :
    ∃ output actions, Runs program board (output,true) actions ∧
      readDigitsResult output = some ((digitValue digits.reverse).gcd (inputValue Prod.snd columns)) ∧
      (0 < inputValue Prod.snd columns → output.pos.2 < y) := by
  obtain ⟨out, actions, ran, result, below, _, _⟩ :=
    program_tracks_runs board y columns digits loaded fullWidth nonempty zero fits
  exact ⟨out, actions, ran, result, below⟩

private theorem padZero (columns : Columns) (select : Digit × Digit → Digit)
    (zero : select (0,0) = 0) : inputValue select (columns ++ [(0,0)]) = inputValue select columns := by
  induction columns with
  | nil => simp [inputValue, zero]
  | cons head tail ih => simp [inputValue, ih]

/-- The displayed operands produce their gcd for every pair of natural numbers. -/
theorem displayOperands_runs_on_worksheet (a b : Nat) (original : Board limits)
    (cursor : original.pos = (0,0))
    (workspace : ∀ u v : Int, v ≤ 4 →
      InkDecimal.read original u v = InkDecimal.read (displayOperands a b) u v) :
    ∃ output actions, Runs program original (output,true) actions ∧
      readDigitsResult output = some (a.gcd b) ∧ (0 < b → output.pos.2 < 0) := by
  let base := decimalColumns a b
  let padded := base ++ [(0,0)]
  let columns : Columns := padded.map (fun pair => (0,pair.2))
  let digits := (padded.map Prod.fst).reverse
  have loaded : Band (displayOperands a b) 0 columns digits [] false := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change (displayOperands a b).ink ((i : Int),0) = _
      have negative : ¬ (i : Int) ≤ -2 := by omega
      simp only [displayOperands, columns, padded, base, negative, false_and, ite_false,
        Int.natCast_nonneg, Int.toNat_natCast, ite_true, List.getElem?_map, Option.map_map,
        Function.comp_def]

    · intro i
      change (displayOperands a b).ink ((i : Int),-2) = _
      simp only [displayOperands, columns, padded, base, show ¬ (-2 : Int) = 0 by decide,
        and_false, ite_false, Int.natCast_nonneg, Int.toNat_natCast, ite_true, List.getElem?_map,
        Option.map_map, Function.comp_def]
    · intro i
      have left : -2-(i : Int) ≤ -2 := by omega
      have addr : (-(-2-(i : Int))-2).toNat = i := by omega
      change (displayOperands a b).ink (-2-(i : Int),0) = _
      simp [displayOperands, digits, padded, base, left, addr]
    · intro i
      change (displayOperands a b).ink (-2-(i : Int),1) = none
      simp [displayOperands]
    · rfl
    · intro u v _ outside
      simp only [BandSlots, columns, List.length_map] at outside
      change (displayOperands a b).ink (u,v) = none
      by_cases nonnegative : 0 ≤ u
      · by_cases rem : v = 0
        · subst v
          have past : padded.length ≤ u.toNat := by omega
          simp [displayOperands, padded, base, nonnegative,
            show ¬ u ≤ -2 by omega, List.getElem?_eq_none past]
        · by_cases div : v = -2
          · subst v
            have past : padded.length ≤ u.toNat := by omega
            simp [displayOperands, padded, base, nonnegative, List.getElem?_eq_none past]
          · simp [displayOperands, nonnegative, rem, div]
      · simp [displayOperands, nonnegative, show ¬ (u ≤ -2 ∧ v = 0) by omega]
  have zero : inputValue Prod.fst columns = 0 := by
    simpa [columns, List.map_map, Function.comp_def] using value_zero_columns (padded.map Prod.snd)
  have width : digits.length = columns.length := by simp [digits, columns]
  have nonempty : 0 < digits.length := by simp [digits, padded]
  have leftValue : digitValue digits.reverse = a := by
    rw [show digits.reverse = padded.map Prod.fst by simp [digits], ← inputValue_map, padZero _ _ rfl]
    exact (decimalColumns_values a b).1
  have rightValue : inputValue Prod.snd columns = b := by
    rw [inputValue_map, show columns.map Prod.snd = padded.map Prod.snd by
      simp [columns, List.map_map, Function.comp_def], ← inputValue_map, padZero _ _ rfl]
    exact (decimalColumns_values a b).2
  have fits : 10 * inputValue Prod.snd columns ≤ 10 ^ columns.length := by
    have small := digitBound (base.map Prod.snd)
    have baseValue : digitValue (base.map Prod.snd) = b := by
      rw [← inputValue_map]
      exact (decimalColumns_values a b).2
    rw [baseValue, List.length_map] at small
    rw [rightValue, show columns.length = base.length+1 by simp [columns,padded], Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt small)
  obtain ⟨output, actions, ran, answer, below⟩ := program_runs original 0 columns digits
    (loaded.on_worksheet cursor (by simpa using workspace)) width nonempty zero fits
  exact ⟨output, actions, ran, by simpa only [leftValue, rightValue] using answer, by simpa [rightValue] using below⟩

theorem displayOperands_runs (a b : Nat) :
    ∃ output actions, Runs program (displayOperands a b) (output,true) actions ∧
      readDigitsResult output = some (a.gcd b) ∧ (0 < b → output.pos.2 < 0) := by
  exact displayOperands_runs_on_worksheet a b (displayOperands a b) rfl (fun _ _ _ => rfl)

/-- The positive-input task uses the same program and readout. -/
theorem gcd_runs_on_worksheet (input : GcdLcmInput) (original : Board limits)
    (cursor : original.pos = (0,0))
    (workspace : ∀ u v : Int, v ≤ 4 →
      InkDecimal.read original u v = InkDecimal.read (display input) u v) :
    ∃ output actions result, Runs program original (output,true) actions ∧
      readout output = some result ∧ gcdCorrect input result := by
  obtain ⟨output, actions, ran, answer, below⟩ := displayOperands_runs_on_worksheet input.1.val input.2.val original cursor workspace
  refine ⟨output, actions, _, ran, ?_, rfl⟩
  simpa [readout, guard, bind, Option.bind, below input.2.property] using answer

theorem gcd_runs (input : GcdLcmInput) :
    ∃ output actions result, Runs program (display input) (output,true) actions ∧
      readout output = some result ∧ gcdCorrect input result := by
  exact gcd_runs_on_worksheet input (display input) rfl (fun _ _ _ => rfl)

end Grade4.InkGcd
