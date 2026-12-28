import InkSubtract

/-! Compare decimal operands by inspecting their written complement difference. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Grade4.InkCompare
open Ink Ink.Procedure InkDecimal SkillModel Ink.Preparation

private abbrev Sign := Fin 3
private abbrev orderPort := offset 0 (-3)
private abbrev previousOrder := offset (-1) (-3)
private abbrev previousDigit := offset (-1) (-1)
private abbrev carryCue := offset 0 2
private abbrev back : UnitStep := ⟨(-1,0), by decide +kernel⟩

private def start (carry : Carry) : Sign := ⟨carry.val, by omega⟩

private def inspect (order : Sign) (digit : Digit) : Sign :=
  if order = 1 ∧ digit.val ≠ 0 then 2 else order

private def initialTable : Recollection limits :=
  ⟨orderPort, [carryCue], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) start, by decide +kernel⟩

private def inspectTable : Recollection limits :=
  ⟨previousOrder, [previousDigit, orderPort], by decide, by decide, by decide,
    binaryRows (by decide) (by decide) (by decide) (fun digit order => inspect order digit), by decide +kernel⟩

private def inspectColumn : Code limits := .inferAt inspectTable (.move back .stop)
private def scan : Code limits := .sweep (.occupied previousDigit) inspectColumn .stop
private def classify : Code limits := .inferAt initialTable scan

/-- Write the complement difference and scan its digits back toward the units column. -/
def program : Code limits := append InkSubtract.program classify

def display := InkSubtract.displayOperands

private def decode : Sign → Ordering
  | 0 => .lt
  | 1 => .eq
  | _ => .gt

/-- Read the one order glyph designated as the output at the units column. -/
def readout (board : Board limits) : Option Ordering := do
  let mark ← InkDecimal.read board 0 (-3)
  if valid : mark.val < 3 then some (decode ⟨mark.val, valid⟩) else none

/-- The mark behind a verdict. -/
theorem readout_mark {board : Board limits} {order : Ordering} (found : readout board = some order) :
    InkDecimal.read board 0 (-3) = some (glyph (by decide) (match order with
      | .lt => (0 : Fin 3)
      | .eq => 1
      | .gt => 2)) := by
  unfold readout at found
  simp only [bind, Option.bind_eq_some_iff] at found
  obtain ⟨⟨value, bound⟩, seen, found⟩ := found
  split at found
  case isFalse => cases found
  next valid =>
  rw [seen]
  have cases : value = 0 ∨ value = 1 ∨ value = 2 := by simp only at valid; omega
  rcases cases with rfl | rfl | rfl <;> cases found <;> rfl

private theorem scan_runs (digits : List Digit) (board : Board limits) (x : Int) (order : Sign)
    (cursor : board.pos = (x,0))
    (state : InkDecimal.read board x (-3) = some (glyph (by decide) order))
    (fresh : ∀ z : Int, z < x → InkDecimal.read board z (-3) = none)
    (written : ∀ i : Nat, InkDecimal.read board (x - (i + 1 : Nat)) (-1) =
      (digits[i]?).map digitGlyph) :
    ∃ output trace, eval (digits.length + 5) scan board = some ((output,true),trace) ∧
      InkDecimal.read output (x - digits.length) (-3) =
        some (glyph (by decide) (digits.foldl inspect order)) ∧
      ∀ z : Int, z < x - digits.length → InkDecimal.read output z (-3) = none := by
  induction digits generalizing board x order with
  | nil =>
    have absent : sample board previousDigit = none := by
      simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using written 0
    refine ⟨board, [test (.occupied previousDigit) inspectColumn], ?_, by simpa using state,
      fun z before => fresh z (by simpa using before)⟩
    simp [scan, eval, sees, absent, bind, Option.bind, pure]
  | cons digit rest ih =>
    let changed := write board previousOrder (glyph (by decide) (inspect order digit))
    let moved : Board limits := { changed with pos := (x - 1, 0) }
    have key : sample board previousDigit = some (digitGlyph digit) := by
      simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using written 0
    have nextFresh : sample board previousOrder = none := by
      simpa [sample, shift, cursor, InkDecimal.read, Int.sub_eq_add_neg] using fresh (x - 1) (by omega)
    have stateCue : sample board orderPort = some (glyph (by decide) order) := by
      simpa [sample, shift, cursor, InkDecimal.read] using state
    have filled : fill inspectTable board = some changed := by
      apply binary_fill (apply := fun d o => inspect o d) rfl nextFresh
      simp [inspectTable, List.mapM, List.mapM.loop, stateCue, key]
    have stepRan : eval (rest.length + 5) inspectColumn board =
        some ((moved,true), outline inspectColumn) := by
      simp [inspectColumn, eval, filled, bind, Option.bind, pure, moved, changed, write, shift,
        cursor, Int.sub_eq_add_neg, outline]
    have effect (z y : Int) : InkDecimal.read moved z y =
        if (z,y) = (x-1,-3) then some (glyph (by decide) (inspect order digit))
        else InkDecimal.read board z y := by
      simp [moved, changed, write, shift, cursor, Int.sub_eq_add_neg, InkDecimal.read]
    obtain ⟨output, trace, ran, answer, clear⟩ := ih moved (x-1) (inspect order digit) rfl
      (by simp [effect]) (fun z before => by simp [effect, show z ≠ x-1 by omega, fresh z (by omega)])
      (fun i => by
        rw [effect]
        have index : x - 1 - (i + 1 : Nat) = x - (i + 1 + 1 : Nat) := by omega
        rw [index]
        simpa using written (i+1))
    refine ⟨output, test (.occupied previousDigit) inspectColumn ::
      (inside (.occupied previousDigit) inspectColumn (outline inspectColumn) ++
      resumeAt (.occupied previousDigit) inspectColumn :: trace), ?_, ?_,
      fun z before => clear z (by simp at before; omega)⟩
    · change eval (rest.length + 5 + 1) scan board = _
      unfold scan at ran
      rw [scan, eval]
      simp [sees, key, stepRan, ran, bind, Option.bind, pure]
    · have index : x - ((digit :: rest).length : Int) = x - 1 - (rest.length : Int) := by simp; omega
      rw [index]
      exact answer

private theorem folded (digits : List Digit) (order : Sign) :
    digits.foldl inspect order =
      if order = 1 ∧ ¬ ∀ digit ∈ digits, digit.val = 0 then 2 else order := by
  induction digits generalizing order with
  | nil => simp
  | cons digit rest ih =>
    rw [List.foldl_cons, ih]
    by_cases equal : order = 1
    · by_cases zero : digit = 0
      · subst digit
        simp [inspect, equal]
      · have nonzero : digit.val ≠ 0 := fun h => zero (Fin.ext h)
        simp [inspect, equal, zero, nonzero]
    · simp [inspect, equal]

private theorem zero_iff (digits : List Digit) :
    InkBand.digitValue digits = 0 ↔ ∀ digit ∈ digits, digit.val = 0 := by
  induction digits with
  | nil => simp [InkBand.digitValue]
  | cons digit rest ih =>
    simp [InkBand.digitValue, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]

private theorem order_correct (input : Nat × Nat) (digits : List Digit) (carry : Carry)
    (equation : input.2 + InkBand.digitValue digits + 10 ^ digits.length * carry.val =
      input.1 + 10 ^ digits.length) :
    decode (digits.reverse.foldl inspect (start carry)) = compare input.1 input.2 := by
  rw [folded]
  simp only [List.mem_reverse, ← zero_iff]
  have bound := InkSubtract.digitValue_lt digits
  have carryBound := carry.isLt
  by_cases zero : carry.val = 0
  · have less : input.1 < input.2 := by
      simp [zero] at equation
      omega
    have startZero : start carry = 0 := Fin.ext zero
    simp [startZero, decode, Nat.compare_eq_lt.mpr less]
  · have one : carry.val = 1 := by omega
    simp [one] at equation
    have startOne : start carry = 1 := Fin.ext one
    by_cases noDifference : InkBand.digitValue digits = 0
    · have equal : input.1 = input.2 := by omega
      simp [startOne, noDifference, decode, Nat.compare_eq_eq.mpr equal]
    · have greater : input.2 < input.1 := by omega
      simp [startOne, noDifference, decode, Nat.compare_eq_gt.mpr greater]

/-- Compare any aligned rows on a board with fresh subtraction and inspection tracks. The cell to
the left of the verdict stays blank. -/
theorem compare_rows_margin (cols : Columns) (board : Board limits)
    (ready : InkSubtract.Unseeded board 0 cols)
    (west : ∀ z : Int, z < 0 → InkDecimal.read board z (-1) = none)
    (clear : ∀ z : Int, InkDecimal.read board z (-3) = none) :
    ∃ output actions, Runs program board (output,true) actions ∧
      readout output = some (compare (inputValue Prod.fst cols) (inputValue Prod.snd cols)) ∧
      InkDecimal.read output (-1) (-3) = none := by
  obtain ⟨middle, account, digits, carry, ran, cursor, width, written, finalCarry, equation, frame⟩ :=
    InkSubtract.program_runs cols board 0 ready
  simp only [Int.zero_add] at cursor written finalCarry
  have fresh (z : Int) : InkDecimal.read middle z (-3) = none := by
    rw [frame _ _ (by simp) (by simp [InkSubtract.SweepWrites]), clear]
  let seeded := write middle orderPort (glyph (by decide) (start carry))
  have here : middle.pos = ((digits.length : Int),0) := by simpa [width] using cursor
  have incoming : sample middle carryCue = some (carryGlyph carry) := by
    simpa [sample, shift, here, InkDecimal.read, width] using finalCarry
  have blank : sample middle orderPort = none := by
    simpa [sample, shift, here, InkDecimal.read] using fresh digits.length
  have initial : fill initialTable middle = some seeded := by
    apply unary_fill rfl blank
    simp [initialTable, List.mapM, List.mapM.loop, incoming]
  have seedEffect (z y : Int) : InkDecimal.read seeded z y =
      if (z,y) = ((digits.length : Int),-3) then some (glyph (by decide) (start carry))
      else InkDecimal.read middle z y := by
    simp [seeded, write, shift, here, InkDecimal.read]
  have reversed (i : Nat) : InkDecimal.read seeded ((digits.length : Int) - (i + 1 : Nat)) (-1) =
      (digits.reverse[i]?).map digitGlyph := by
    rw [seedEffect]
    simp only [Prod.mk.injEq, Int.reduceNeg, Int.reduceEq, and_false, ↓reduceIte]
    by_cases inside : i < digits.length
    · rw [List.getElem?_reverse inside]
      have atDigit : (digits.length : Int) - (i + 1 : Nat) =
          ((digits.length - 1 - i : Nat) : Int) := by omega
      rw [atDigit, written]
    · have negative : (digits.length : Int) - (i + 1 : Nat) < 0 := by omega
      rw [frame _ _ (by simp) (by simp [InkSubtract.SweepWrites]; omega), west _ negative, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)]
      rfl
  obtain ⟨output, trace, scanned, result, margin⟩ := scan_runs digits.reverse seeded digits.length
    (start carry) here (by simp [seedEffect])
    (fun z before => by simp [seedEffect, show z ≠ (digits.length : Int) by omega, fresh]) reversed
  have suffix : eval (digits.length + 6) classify middle =
      some ((output,true), lookup initialTable :: trace) := by
    simp only [List.length_reverse] at scanned
    simp [classify, eval, initial, scanned, bind, Option.bind, pure]
  obtain ⟨front, frontRun⟩ := eval_iff_exists_actions.mp ran
  obtain ⟨tail, tailRun⟩ := eval_iff_exists_actions.mp suffix
  obtain ⟨actions, complete⟩ := InkBand.runs_then ⟨front, _, account, frontRun⟩ ⟨tail, _, _, tailRun⟩
  have finalResult : InkDecimal.read output 0 (-3) =
      some (glyph (by decide) (digits.reverse.foldl inspect (start carry))) := by simpa using result
  have ordered := order_correct (inputValue Prod.fst cols, inputValue Prod.snd cols)
    digits carry (by simpa [width] using equation)
  exact ⟨output, actions, complete, by
    simpa [readout, finalResult, glyph] using congrArg some ordered, margin _ (by simp)⟩

theorem compare_rows (cols : Columns) (board : Board limits)
    (ready : InkSubtract.Unseeded board 0 cols)
    (west : ∀ z : Int, z < 0 → InkDecimal.read board z (-1) = none)
    (clear : ∀ z : Int, InkDecimal.read board z (-3) = none) :
    ∃ output actions, Runs program board (output,true) actions ∧
      readout output = some (compare (inputValue Prod.fst cols) (inputValue Prod.snd cols)) := by
  obtain ⟨output, actions, ran, answer, _⟩ := compare_rows_margin cols board ready west clear
  exact ⟨output, actions, ran, answer⟩

theorem solves_comparison (input : Nat × Nat) :
    ∃ fuel output trace, eval fuel program (display input) = some ((output,true),trace) ∧
      readout output = some (compare input.1 input.2) := by
  obtain ⟨ready, west, clear⟩ := InkSubtract.display_operands_ready input
  obtain ⟨output, actions, ran, answer⟩ := compare_rows _ _ ready west clear
  obtain ⟨fuel, trace, evaluated⟩ := ran
  have operands := decimalColumns_values input.1 input.2
  refine ⟨fuel, output, trace, ?_, ?_⟩
  · rw [← Procedure.evaluate_forget]
    simp [display, evaluated]
  · simpa [operands.1, operands.2] using answer

theorem comparison_after_subtraction {mastered : Code limits → Prop}
    (known : Available mastered InkSubtract.program) :
    Achievable weights mastered program 67 35 := by
  obtain ⟨_, _, _, ran, _⟩ := solves_comparison (0,0)
  have suffix : Derives weights mastered (After (Completed program) InkSubtract.program)
      classify 44 35 :=
    .lookup (.sweep (.lookup (.move .stop)) .stop)
  exact ⟨program, Procedure.Equivalent.refl _,
    .reuse ⟨display (0,0), completed_of_eval ran⟩ known suffix⟩

end Grade4.InkCompare
