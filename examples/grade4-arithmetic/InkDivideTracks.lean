import InkBand
import InkWorkspace
import InkSubtract

/-! Local copying and movement for the division work bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Grade4.InkDivide
open Ink Ink.Procedure InkDecimal InkBand

abbrev south : UnitStep := ⟨(0,-1), by decide⟩

/-- Copies one visible digit between distinct ports, optionally applying a digit fact. -/
def transferTable (source target : Offset limits) (separate : target ≠ source)
    (transform : Digit → Digit) : Table limits :=
  let table := digitTable transform
  ⟨target, [source], by simp, by simpa using separate, by simp [limits],
    table.rows, table.bounded, table.proper⟩

def transfer (source target : Offset limits) (separate : target ≠ source)
    (transform : Digit → Digit := id) : Code limits :=
  .inferAt (transferTable source target separate transform) .stop

theorem transfer_runs (source target : Offset limits) (separate : target ≠ source)
    (transform : Digit → Digit) (board : Board limits) (digit : Digit)
    (loaded : sample board source = some (digitGlyph digit))
    (fresh : sample board target = none) :
    ∃ actions, Runs (transfer source target separate transform) board
      (write board target (digitGlyph (transform digit)), true) actions := by
  have filled : fill (transferTable source target separate transform) board =
      some (write board target (digitGlyph (transform digit))) := by
    apply unary_fill rfl
    · exact fresh
    · simp [transferTable, List.mapM, List.mapM.loop, loaded]
  have executes : eval 2 (transfer source target separate transform) board =
      some ((write board target (digitGlyph (transform digit)), true),
        outline (transfer source target separate transform)) := by
    simp [transfer, eval, filled, bind, Option.bind, pure, outline]
  exact (eval_iff_exists_actions.mp executes).elim
    (fun actions h => ⟨actions, ⟨2, _, h⟩⟩)

def walkBy (step : UnitStep) : Nat → Code limits
  | 0 => .stop
  | n + 1 => .move step (walkBy step n)

theorem walkBy_confined_runs (region : Site → Prop) (step : UnitStep) (n : Nat) (board : Board limits) :
    ∃ out actions, Runs (walkBy step n) board (out,true) actions ∧
      confines region board.pos actions ∧ out.ink = board.ink ∧
      out.pos = shift board.pos ((n : Int) * step.val.1, (n : Int) * step.val.2) := by
  induction n generalizing board with
  | zero => exact ⟨board, [], ⟨1, [], rfl⟩, trivial, rfl, by simp [shift]⟩
  | succ n ih =>
    obtain ⟨out, actions, ⟨fuel, trace, ran⟩, safe, ink, position⟩ := ih (moveBy step board)
    refine ⟨out, Action.move step :: actions, ⟨fuel + 1, Ink.walk :: trace, ?_⟩, ⟨fun _ h => by simp [observedAt] at h,safe⟩, ink, ?_⟩
    · change (do
        let (result, acts, account) ← evaluate fuel (walkBy step n) (moveBy step board)
        some (result, Action.move step :: acts, Ink.walk :: account)) = _
      rw [ran]
      rfl
    · rw [position]
      simp [moveBy, shift, Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem walkBy_runs (step : UnitStep) (n : Nat) (board : Board limits) :
    ∃ out actions, Runs (walkBy step n) board (out,true) actions ∧
      out.ink = board.ink ∧
      out.pos = shift board.pos ((n : Int) * step.val.1, (n : Int) * step.val.2) := by
  obtain ⟨out, actions, ran, _, ink, position⟩ :=
    walkBy_confined_runs (fun _ => True) step n board
  exact ⟨out,actions,ran,ink,position⟩

/-- Copy or transform successive digits until the first blank. -/
def transferRow (source target : Offset limits) (separate : target ≠ source)
    (step : UnitStep) (transform : Digit → Digit := id) : Code limits :=
  .sweep (.occupied source)
    (.inferAt (transferTable source target separate transform) (.move step .stop)) .stop

/-- Cursor displacement after a fixed number of compass steps. -/
def along (start : Site) (step : UnitStep) (n : Nat) : Site :=
  shift start ((n : Int) * step.val.1, (n : Int) * step.val.2)

private theorem along_succ (start : Site) (step : UnitStep) (n : Nat) :
    along start step (n+1) = shift (along start step n) step.val := by
  simp [along, shift, Int.add_mul, Int.add_assoc]

/-- A transfer sweep writes exactly the requested cells, preserving all other ink.
The two tracks may start at different columns, on parallel rows. -/
theorem transferRow_confined_runs (source target : Offset limits) (separate : target ≠ source)
    (step : UnitStep) (horizontal : step.val.2 = 0)
    (differentRows : source.val.2 ≠ target.val.2)
    (transform : Digit → Digit) (input : Board limits) (digits : List Digit)
    (sourceDigits : ∀ i, input.ink (shift (along input.pos step i) source.val) =
      digits[i]?.map digitGlyph)
    (targetBlank : ∀ i < digits.length, input.ink (shift (along input.pos step i) target.val) = none)
    (region : Site → Prop)
    (sourceSafe : ∀ i ≤ digits.length, region (shift (along input.pos step i) source.val))
    (targetSafe : ∀ i < digits.length, region (shift (along input.pos step i) target.val)) :
    ∃ output actions, Runs (transferRow source target separate step transform) input
      (output, true) actions ∧ confines region input.pos actions ∧ output.pos = along input.pos step digits.length ∧
      (∀ i < digits.length, output.ink (shift (along input.pos step i) target.val) =
        digits[i]?.map (digitGlyph ∘ transform)) ∧
      (∀ site, (∀ i < digits.length, site ≠ shift (along input.pos step i) target.val) →
        output.ink site = input.ink site) := by
  let body : Code limits := .inferAt (transferTable source target separate transform) (.move step .stop)
  let fromSite (i : Nat) := shift (along input.pos step i) source.val
  let toSite (i : Nat) := shift (along input.pos step i) target.val
  let invariant (i : Nat) (board : Board limits) :=
    board.pos = along input.pos step i ∧
    (∀ j < i, board.ink (toSite j) = digits[j]?.map (digitGlyph ∘ transform)) ∧
    (∀ site, (∀ j < i, site ≠ toSite j) → board.ink site = input.ink site)
  have parallel (i j : Nat) : fromSite i ≠ toSite j := by
    intro eq
    have vertical := congrArg Prod.snd eq
    exact differentRows (by simpa [fromSite, toSite, along, shift, horizontal] using vertical)
  have distinct (i j : Nat) (indices : i ≠ j) : toSite i ≠ toSite j := by
    intro eq
    have columns := congrArg Prod.fst eq
    have length := step.property
    have direction : step.val.1 = 1 ∨ step.val.1 = -1 := by
      rw [horizontal] at length
      change step.val.1.natAbs + 0 = 1 at length
      omega
    rcases direction with direction | direction <;>
      simp [toSite, along, shift, direction] at columns <;> omega
  have advance (i : Nat) (inside : i < digits.length) (board : Board limits)
      (ready : invariant i board) :
      sees board (.occupied source) = true ∧
      ∃ output actions, Runs body board (output,true) actions ∧ confines region board.pos actions ∧ invariant (i+1) output := by
    let digit := digits[i]
    have seen : sample board source = some (digitGlyph digit) := by
      change board.ink (shift board.pos source.val) = _
      rw [ready.1, ready.2.2 (fromSite i) (fun j _ => parallel i j),
        sourceDigits i, List.getElem?_eq_getElem inside]
      rfl
    have fresh : sample board target = none := by
      change board.ink (shift board.pos target.val) = _
      rw [ready.1, ready.2.2 (toSite i) (fun j earlier => distinct i j (by omega))]
      exact targetBlank i inside
    let written := write board target (digitGlyph (transform digit))
    have filled : fill (transferTable source target separate transform) board = some written := by
      apply unary_fill rfl
      · exact fresh
      · simp [transferTable, List.mapM, List.mapM.loop, seen]
    let next := moveBy step written
    have trace : Runs body board (next,true) [.lookup target [source] (sample written target), .move step] := by
      refine ⟨3, [lookup (transferTable source target separate transform), Ink.walk], ?_⟩
      simp only [body, evaluate, filled, bind, Option.bind, pure]
      rfl
    have ink (site : Site) :
        next.ink site = if site = toSite i then some (digitGlyph (transform digit))
          else board.ink site := by
      simp [next, written, moveBy, write, ready.1, toSite]
    refine ⟨by simp [sees, seen], next, _, trace, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_,⟨fun _ h => by simp [observedAt] at h,trivial⟩⟩
      intro p addressed
      simp only [observedAt,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at addressed
      rcases addressed with equal | equal
      · rw [equal,ready.1]
        exact targetSafe i inside
      · rw [equal,ready.1]
        exact sourceSafe i (by omega)
    · simp [next, written, moveBy, write, ready.1, along_succ]
    · intro j earlier
      by_cases same : j = i
      · subst j
        simp [ink, digit, List.getElem?_eq_getElem inside]
      · rw [ink, ite_eq_right (distinct j i same)]
        exact ready.2.1 j (by omega)
    · intro site outside
      rw [ink, ite_eq_right (outside i (by omega))]
      exact ready.2.2 site (fun j before => outside j (by omega))
  have halt (board : Board limits) (ready : invariant digits.length board) :
      sees board (.occupied source) = false := by
    have blank : sample board source = none := by
      change board.ink (shift board.pos source.val) = _
      rw [ready.1, ready.2.2 (fromSite digits.length) (fun j _ => parallel _ j),
        sourceDigits _, List.getElem?_eq_none (by omega)]
      rfl
    simp [sees, blank]
  have initial : invariant 0 input :=
    ⟨by simp [along, shift], by omega, fun _ _ => rfl⟩
  exact confinedSweep region (.occupied source) body invariant digits.length
    (fun i hi board ready => by simpa [sensorPort,ready.1] using sourceSafe i hi)
    advance halt input initial

theorem transferRow_runs (source target : Offset limits) (separate : target ≠ source)
    (step : UnitStep) (horizontal : step.val.2 = 0)
    (differentRows : source.val.2 ≠ target.val.2)
    (transform : Digit → Digit) (input : Board limits) (digits : List Digit)
    (sourceDigits : ∀ i, input.ink (shift (along input.pos step i) source.val) =
      digits[i]?.map digitGlyph)
    (targetBlank : ∀ i < digits.length, input.ink (shift (along input.pos step i) target.val) = none) :
    ∃ output actions, Runs (transferRow source target separate step transform) input
      (output, true) actions ∧ output.pos = along input.pos step digits.length ∧
      (∀ i < digits.length, output.ink (shift (along input.pos step i) target.val) =
        digits[i]?.map (digitGlyph ∘ transform)) ∧
      (∀ site, (∀ i < digits.length, site ≠ shift (along input.pos step i) target.val) →
        output.ink site = input.ink site) := by
  obtain ⟨output, actions, ran, _, pos, cells, frame⟩ :=
    transferRow_confined_runs source target separate step horizontal differentRows transform input digits
      sourceDigits targetBlank (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
  exact ⟨output,actions,ran,pos,cells,frame⟩

/-- Following a visible track changes the cursor alone. The endpoint is the first
position where the supplied sensor fails. -/
theorem scan_confined_runs (sensor : Sensor limits) (step : UnitStep) (input : Board limits)
    (width : Nat)
    (track : ∀ i ≤ width,
      sees { input with pos := along input.pos step i } sensor = decide (i < width))
    (region : Site → Prop)
    (observations : ∀ i ≤ width, region (shift (along input.pos step i) (sensorPort sensor).val)) :
    ∃ output actions, Runs (.sweep sensor (.move step .stop) .stop) input (output,true) actions ∧
      confines region input.pos actions ∧ output.ink = input.ink ∧ output.pos = along input.pos step width := by
  let invariant (i : Nat) (board : Board limits) :=
    board.ink = input.ink ∧ board.pos = along input.pos step i
  have boardEq (i : Nat) (board : Board limits) (ready : invariant i board) :
      board = { input with pos := along input.pos step i } := by
    cases board
    exact Board.mk.injEq .. |>.mpr ⟨ready.1, ready.2⟩
  have stepProof (i : Nat) (before : i < width) (board : Board limits)
      (ready : invariant i board) :
      sees board sensor = true ∧
        ∃ next actions, Runs (.move step .stop) board (next,true) actions ∧ confines region board.pos actions ∧ invariant (i+1) next := by
    refine ⟨?_, moveBy step board, [.move step], ⟨2, [Ink.walk], rfl⟩, ⟨fun _ h => by simp [observedAt] at h,trivial⟩, ready.1, ?_⟩
    · rw [boardEq i board ready, track i (by omega)]
      simp [before]
    · simp [moveBy, ready.2, along_succ]
  have halt (board : Board limits) (ready : invariant width board) : sees board sensor = false := by
    rw [boardEq width board ready, track width (by omega)]
    simp
  exact confinedSweep region sensor (.move step .stop) invariant width
    (fun i hi board ready => by rw [ready.2]; exact observations i hi)
    stepProof halt input ⟨rfl, by simp [along, shift]⟩

theorem scan_runs (sensor : Sensor limits) (step : UnitStep) (input : Board limits)
    (width : Nat)
    (track : ∀ i ≤ width,
      sees { input with pos := along input.pos step i } sensor = decide (i < width)) :
    ∃ output actions, Runs (.sweep sensor (.move step .stop) .stop) input (output,true) actions ∧
      output.ink = input.ink ∧ output.pos = along input.pos step width := by
  obtain ⟨output, actions, ran, _, ink, pos⟩ :=
    scan_confined_runs sensor step input width track (fun _ => True) (fun _ _ => trivial)
  exact ⟨output,actions,ran,ink,pos⟩

end Grade4.InkDivide
