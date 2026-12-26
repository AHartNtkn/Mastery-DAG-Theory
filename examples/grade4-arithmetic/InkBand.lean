import InkDecimal
import InkSequence

/-! Horizontal passes over rows of visible digits. -/

set_option autoImplicit false

namespace Grade4.InkBand
open Ink Ink.Procedure Ink.Preparation Grade4.InkDecimal

/-- Compose successive committing executions through Ink's sequencing operation. -/
theorem runs_then {bound : Limits} {first next : Code bound} {input middle output : Board bound}
    (before : ∃ a, Runs first input (middle, true) a)
    (after : ∃ a, Runs next middle (output, true) a) :
    ∃ a, Runs (append first next) input (output, true) a := by
  obtain ⟨front, before⟩ := before
  obtain ⟨tail, after⟩ := after
  exact ⟨front ++ tail, runs_append.mpr (.inr ⟨middle, front, tail, before, after, rfl⟩)⟩

/-- A terminating sweep transports an invariant through an arbitrary finite number of steps.
The invariant can track written cells, carry, and untouched regions of the input board. -/
theorem sweep_runs {bound : Limits} (sensor : Sensor bound) (body : Code bound)
    (invariant : Nat → Board bound → Prop) (width : Nat)
    (step : ∀ i < width, ∀ board, invariant i board →
      sees board sensor = true ∧
        ∃ next actions, Runs body board (next, true) actions ∧ invariant (i + 1) next)
    (halt : ∀ board, invariant width board → sees board sensor = false)
    (input : Board bound) (start : invariant 0 input) :
    ∃ output actions, Runs (.sweep sensor body .stop) input (output, true) actions ∧
      invariant width output := by
  have run (remaining : Nat) :
      ∀ i board, i + remaining = width → invariant i board →
      ∃ output fuel trace, eval fuel (.sweep sensor body .stop) board =
        some ((output, true), trace) ∧ invariant width output := by
    induction remaining with
    | zero =>
      intro i board index valid
      simp only [Nat.add_zero] at index
      subst i
      exact ⟨board, 2, [test sensor body], by simp [eval, halt board valid], valid⟩
    | succ remaining ih =>
      intro i board index valid
      obtain ⟨seen, next, actions, ran, validNext⟩ := step i (by omega) board valid
      obtain ⟨fuel, trace, ran⟩ := ran
      have ran := congrArg (Option.map (fun result : (Board bound × Bool) ×
        List (Action bound) × SkillModel.Trace (Code bound) => (result.1, result.2.2))) ran
      rw [evaluate_forget] at ran
      obtain ⟨out, restFuel, restTrace, rest, validOut⟩ :=
        ih (i + 1) next (by omega) validNext
      have bodyRan := eval_stable (Nat.le_max_left fuel restFuel)
        (show eval fuel body board = some ((next, true), trace) from ran)
      have restRan := eval_stable (Nat.le_max_right fuel restFuel) rest
      refine ⟨out, max fuel restFuel + 1,
        test sensor body :: (inside sensor body trace ++ resumeAt sensor body :: restTrace),
        ?_, validOut⟩
      simp [eval, seen, bodyRan, restRan]
  obtain ⟨out, fuel, trace, ran, valid⟩ := run width 0 input (by simp) start
  obtain ⟨actions, labelled⟩ := eval_iff_exists_actions.mp ran
  exact ⟨out, actions, ⟨fuel, trace, labelled⟩, valid⟩

/-- The positional value of little-endian decimal digits. -/
def digitValue : List Digit → Nat
  | [] => 0
  | digit :: rest => digit.val + 10 * digitValue rest

abbrev sourcePort := offset 0 (-4)
abbrev outputPort := offset 0 4
abbrev hasDigit : Sensor limits := .occupied sourcePort
abbrev previousDigit : Sensor limits := .occupied (offset (-1) (-4))

abbrev east : UnitStep := ⟨(1,0), by decide⟩
abbrev west : UnitStep := ⟨(-1,0), by decide⟩
abbrev north : UnitStep := ⟨(0,1), by decide⟩

def moveBy (step : UnitStep) (board : Board limits) : Board limits :=
  { board with pos := shift board.pos step.val }

/-- The original ink on the half-open interval of a digit row, with a blank at each end. -/
def DigitRow (board : Board limits) (x y : Int) (digits : List Digit) : Prop :=
  read board (x - 1) y = none ∧ read board (x + (digits.length : Int)) y = none ∧
    ∀ i : Nat, i < digits.length → read board (x + i) y = digits[i]?.map digitGlyph

/-- The footprints outside a horizontal half-open interval agree. -/
def Frame (input output : Board limits) (x y : Int) (width : Nat) : Prop :=
  ∀ u v : Int, v ≠ y ∨ u < x ∨ x + (width : Int) ≤ u →
    read output u v = read input u v

def digitTable (transform : Digit → Digit) : Table limits :=
  ⟨outputPort, [sourcePort], by decide, by decide, by decide,
    unaryRows (by decide) (by decide) transform, by
      have count : ∀ rows : List (Fin 10), (rows.flatMap fun output =>
          (List.finRange 10).filterMap fun x =>
            if transform x = output then some (digitGlyph output, [digitGlyph x]) else none).length
            ≤ rows.length * 10 := by
        intro rows
        induction rows with
        | nil => simp
        | cons head rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          have bound := List.length_filterMap_le
            (f := fun x => if transform x = head then some (digitGlyph head, [digitGlyph x]) else none)
            (l := List.finRange 10)
          simp at bound
          omega
      simpa [unaryRows] using count (List.finRange 10), by
      let atOutput (output : Digit) (input : Digit) : Option (Row limits) :=
        if transform input = output then some (digitGlyph output, [digitGlyph input]) else none
      have decode {output input : Digit} {row : Row limits}
          (h : atOutput output input = some row) :
          (digitGlyph output, [digitGlyph input]) = row := by
        unfold atOutput at h
        split at h
        · exact Option.some.inj h
        · contradiction
      change ((List.finRange 10).flatMap (fun d => (List.finRange 10).filterMap
        (atOutput d))).Pairwise _ ∧ _
      constructor
      · rw [List.pairwise_flatMap]
        constructor
        · intro d _
          apply (List.pairwise_lt_finRange 10).filterMap
          intro a b less first ha second hb
          rw [← decode ha, ← decode hb]
          apply List.Lex.cons
          apply List.Lex.rel
          exact less
        · apply (List.pairwise_lt_finRange 10).imp
          intro a b less first ha second hb
          obtain ⟨_, _, ha⟩ := List.mem_filterMap.mp ha
          obtain ⟨_, _, hb⟩ := List.mem_filterMap.mp hb
          rw [← decode ha, ← decode hb]
          exact List.Lex.rel less
      · intro row member
        obtain ⟨_, _, h⟩ := List.mem_flatMap.mp member
        obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
        rw [← decode h]
        rfl⟩

def digitStep (transform : Digit → Digit) : Code limits :=
  .inferAt (digitTable transform) (.move east .stop)

def digitPass (transform : Digit → Digit) : Code limits :=
  .sweep hasDigit (digitStep transform) .stop

def rewind : Code limits := .sweep previousDigit (.move west .stop) .stop

def climb : Nat → Code limits
  | 0 => .stop
  | n + 1 => .move north (climb n)

def nextBand : Code limits := append rewind (climb 8)


private theorem digit_present {board : Board limits} {x y : Int} {digits : List Digit}
    (row : DigitRow board x y digits) (i : Nat) (inside : i < digits.length) :
    read board (x + i) y = some (digitGlyph digits[i]) := by
  simpa [List.getElem?_eq_getElem inside] using row.2.2 i inside

private theorem pass_step (transform : Digit → Digit) (board : Board limits) (x y : Int)
    (digit : Digit) (cursor : board.pos = (x,y+4))
    (source : read board x y = some (digitGlyph digit))
    (fresh : read board x (y+8) = none) :
    ∃ next actions, Runs (digitStep transform) board (next, true) actions ∧
      next.pos = (x + 1, y + 4) ∧
      ∀ u v, read next u v =
        if (u,v) = (x,y+8) then some (digitGlyph (transform digit)) else read board u v := by
  let written := write board outputPort (digitGlyph (transform digit))
  have filled : fill (digitTable transform) board = some written := by
    apply unary_fill (apply := transform) rfl
    · simpa [digitTable, sample, shift, cursor, InkDecimal.read, show y + 4 + 4 = y + 8 by omega] using fresh
    · have sampleDigit : sample board sourcePort = some (digitGlyph digit) := by
        simpa [sample, shift, cursor, InkDecimal.read, show y + 4 + -4 = y by omega] using source
      change (do let value ← sample board sourcePort; some [value]) = _
      rw [sampleDigit]
      rfl
  refine ⟨moveBy east written, [.lookup outputPort [sourcePort] (sample written outputPort),
    .move east], ⟨3, [lookup (digitTable transform), walk], ?_⟩, ?_, ?_⟩
  · exact show evaluate 3 (digitStep transform) board = _ by
      simp only [digitStep, evaluate, filled, bind, Option.bind, pure]
      rfl
  · simp [moveBy, written, write, shift, cursor]
  · simp [moveBy, written, write, InkDecimal.read, shift, cursor, show y + 4 + 4 = y + 8 by omega]

/-- A row sweep reads the source row and writes its output row without changing other cells. -/
theorem rowPass_runs {Column : Type} (source result : Column → Digit) (body : Code limits) (input : Board limits) (x y : Int)
    (columns : List Column) (cursor : input.pos = (x,y+4)) (row : DigitRow input x y (columns.map source))
    (fresh : ∀ i : Nat, i < columns.length → read input (x + i) (y+8) = none)
    (leftBlank : read input (x - 1) (y+8) = none)
    (rightBlank : read input (x + (columns.length : Int)) (y+8) = none)
    (runStep : ∀ (i : Nat) (inside : i < columns.length) (board : Board limits),
      board.pos = (x + i,y+4) → Frame input board x (y+8) i →
      read board (x + i) y = some (digitGlyph (source columns[i])) →
      read board (x + i) (y+8) = none →
      ∃ next actions, Runs body board (next, true) actions ∧
        next.pos = (x + (i : Int) + 1, y+4) ∧
        ∀ u v, read next u v =
          if (u,v) = (x+(i : Int),y+8) then some (digitGlyph (result columns[i]))
          else read board u v) :
    ∃ output actions, Runs (.sweep hasDigit body .stop) input (output, true) actions ∧
      output.pos = (x + (columns.length : Int), y+4) ∧
      DigitRow output x (y+8) (columns.map result) ∧ Frame input output x (y+8) columns.length := by
  let invariant (i : Nat) (current : Board limits) :=
    current.pos = (x + (i : Int), y+4) ∧ Frame input current x (y+8) i ∧
    ∀ j : Nat, j < i → read current (x + j) (y+8) = (columns[j]?).map (digitGlyph ∘ result)
  have step (i : Nat) (inside : i < columns.length) (current : Board limits)
      (valid : invariant i current) :
      sees current hasDigit = true ∧ ∃ next actions,
        Runs body current (next, true) actions ∧ invariant (i+1) next := by
    have present : read current (x + i) y = some (digitGlyph (source columns[i])) := by
      rw [valid.2.1 _ _ (.inl (by omega))]
      rw [row.2.2 i (by simpa using inside)]
      simp [List.getElem?_map, List.getElem?_eq_getElem inside]
    have visible : sample current sourcePort = some (digitGlyph (source columns[i])) := by
      simpa [sample, shift, valid.1, InkDecimal.read, show y + 4 + -4 = y by omega] using present
    have available : read current (x + i) (y+8) = none := by
      rw [valid.2.1 _ _ (.inr (.inr (Int.le_refl _)))]
      exact fresh i inside
    obtain ⟨next, acts, ran, position, cells⟩ :=
      runStep i inside current valid.1 valid.2.1 present available
    refine ⟨by simp [sees, visible], next, acts, ran, by simpa [Int.add_assoc] using position, ?_, ?_⟩
    · intro u v outside
      have distinct : (u,v) ≠ (x + (i : Int),y+8) := by
        rcases outside with offRow | west | east <;>
          intro eq <;> obtain ⟨hx,hy⟩ := Prod.mk.inj eq <;> omega
      have outsidePrevious : v ≠ y+8 ∨ u < x ∨ x + (i : Int) ≤ u := by
        rcases outside with offRow | west | east
        · exact .inl offRow
        · exact .inr (.inl west)
        · exact .inr (.inr (by omega))
      simp [cells, distinct, valid.2.1 _ _ outsidePrevious]
    · intro j earlier
      by_cases same : j = i
      · subst j
        simp [cells, List.getElem?_eq_getElem inside]
      · have different : x + (j : Int) ≠ x + (i : Int) := by omega
        simp [cells, different, valid.2.2 j (by omega)]
  have halt (current : Board limits) (valid : invariant columns.length current) :
      sees current hasDigit = false := by
    have blank := (valid.2.1 (x + columns.length) y (.inl (by omega))).trans (by simpa using row.2.1)
    have visible : sample current sourcePort = none := by
      simpa [sample, shift, valid.1, InkDecimal.read, show y + 4 + -4 = y by omega] using blank
    simp [sees, visible]
  have start : invariant 0 input := ⟨by simpa using cursor, fun _ _ _ => rfl, by omega⟩
  obtain ⟨output, acts, ran, position, frame, written⟩ :=
    sweep_runs hasDigit body invariant columns.length step halt input start
  refine ⟨output, acts, ran, position, ⟨?_, ?_, ?_⟩, frame⟩
  · exact (frame _ _ (.inr (.inl (by omega)))).trans leftBlank
  · simpa using (frame (x + columns.length) (y+8) (.inr (.inr (Int.le_refl _)))).trans rightBlank
  · intro i inside
    simp only [List.length_map] at inside
    simpa [List.getElem?_map, Function.comp_def, Option.map_map] using written i inside


/-- A digit pass writes the transformed row and leaves all cells outside that interval intact. -/
theorem digitPass_runs (transform : Digit → Digit) (input : Board limits) (x y : Int)
    (digits : List Digit) (cursor : input.pos = (x,y+4)) (row : DigitRow input x y digits)
    (fresh : ∀ i : Nat, i < digits.length → read input (x + i) (y+8) = none)
    (leftBlank : read input (x - 1) (y+8) = none)
    (rightBlank : read input (x + (digits.length : Int)) (y+8) = none) :
    ∃ output actions, Runs (digitPass transform) input (output, true) actions ∧
      output.pos = (x + (digits.length : Int), y+4) ∧
      DigitRow output x (y+8) (digits.map transform) ∧ Frame input output x (y+8) digits.length := by
  apply rowPass_runs id transform _ input x y digits cursor (by simpa using row)
    fresh leftBlank rightBlank
  intro i inside board position _ readDigit blank
  exact pass_step transform board (x+i) y digits[i] position readDigit blank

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

/-- Return from the end of a row and take the cursor to the next band without writing. -/
theorem nextBand_runs (input : Board limits) (x y : Int) (digits : List Digit)
    (cursor : input.pos = (x + (digits.length : Int), y+4)) (row : DigitRow input x y digits) :
    ∃ output actions, Runs nextBand input (output, true) actions ∧
      output.ink = input.ink ∧ output.pos = (x,y+12) := by
  let invariant (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = (x + (digits.length : Int) - (i : Int), y+4)
  have step (i : Nat) (inside : i < digits.length) (board : Board limits)
      (valid : invariant i board) :
      sees board previousDigit = true ∧ ∃ next actions, Runs (.move west .stop) board
        (next, true) actions ∧ invariant (i+1) next := by
    let j := digits.length - (i + 1)
    have jBound : j < digits.length := by dsimp [j]; omega
    have column : x + (digits.length : Int) - (i : Int) + -1 = x + (j : Int) := by
      dsimp [j]
      omega
    have visible : sample board (offset (-1) (-4)) = some (digitGlyph digits[j]) := by
      simpa [sample, shift, valid.1, valid.2, column, InkDecimal.read,
        show y + 4 + -4 = y by omega] using digit_present row j jBound
    refine ⟨by simp [sees, visible], moveBy west board, [.move west], ⟨2, [walk], rfl⟩,
      valid.1, ?_⟩
    simp [moveBy, shift, valid.2]
    omega
  have halt (board : Board limits) (valid : invariant digits.length board) :
      sees board previousDigit = false := by
    have blank : sample board (offset (-1) (-4)) = none := by
      have westOfStart : x + (digits.length : Int) + -(digits.length : Int) + -1 = x + -1 := by omega
      simpa [sample, shift, valid.1, valid.2, InkDecimal.read,
        Int.sub_eq_add_neg, westOfStart,
        show y + 4 + -4 = y by omega] using row.1
    simp [sees, blank]
  obtain ⟨rewound, rewindActs, ran, ink, position⟩ := sweep_runs previousDigit (.move west .stop)
    invariant digits.length step halt input ⟨rfl, by simpa using cursor⟩
  obtain ⟨output, climbActs, climbed, same, endPosition⟩ := climb_runs 8 rewound
  obtain ⟨acts, composed⟩ := runs_then ⟨rewindActs, ran⟩ ⟨climbActs, climbed⟩
  exact ⟨output, acts, composed, same.trans ink,
    by simpa [position, Int.add_assoc] using endPosition⟩

end Grade4.InkBand
