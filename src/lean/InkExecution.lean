import InkControl

/-! Paid execution and guarantees under every available recall choice. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel

variable {limits : Limits}

/-- A problem retains its board, current control value and stack of return destinations. -/
structure State (limits : Limits) where
  board : Board limits
  current : Consequence limits
  stack : List (Frame limits)

def State.start (term : Term limits) (board : Board limits) : State limits :=
  ⟨board, enter term, []⟩

def State.returned (board : Board limits) (accepted : Bool) : State limits :=
  ⟨board, .reply accepted, []⟩

/-- Branches and recalls enter the chosen control without retaining their observations. -/
def State.take (board : Board limits) (stack : List (Frame limits)) : Consequence limits → State limits
  | .iterate sensor body rest => ⟨board, enter body, .sweep sensor body rest :: stack⟩
  | selected => ⟨board, selected, stack⟩

/-- A state holds its active value plus one slot for each stored return. -/
def State.addresses (state : State limits) : List (Address limits) :=
  responseAddresses state.current ++ state.stack.map Address.suspended

/-- A response changes just the active control and any return destination it creates. -/
theorem State.addresses_take (board : Board limits) (stack : List (Frame limits))
    (response : Consequence limits) :
    (State.take board stack response).addresses = responseAddresses response ++ stack.map Address.suspended := by
  cases response with
  | iterate sensor body rest =>
    simp only [State.addresses, State.take, responseAddresses_enter, List.map_cons, List.singleton_append]
    rfl
  | _ => rfl

/-- A recalled transfer and its new return destination use only acquired addresses. -/
theorem Memory.OpenCases.take_addresses {memory : Memory limits} {field : Field limits} {board : Board limits}
    {response : Consequence limits} (recalled : memory.OpenCases field board response)
    (stack : List (Frame limits)) (held : ∀ frame ∈ stack, Address.suspended frame ∈ memory.addresses) :
    ∀ value ∈ (State.take board stack response).addresses, value ∈ memory.addresses := by
  intro value supported
  rw [State.addresses_take] at supported
  rcases List.mem_append.mp supported with chosen | suspended
  · exact recalled.addresses chosen
  · obtain ⟨frame, present, rfl⟩ := List.mem_map.mp suspended
    exact held frame present

/-- A paid interval has physical charges and, at a read, one overlap profile. -/
structure Interval where
  ticks : Nat
  slots : Nat
  marks : Nat
  recognition : Option Overlap.Profile

abbrev Trace := List Interval

/-- Suspended frames stay live throughout each interval. The fixed active register is separate. -/
def physical (stack : List (Frame limits)) (ticks slots marks : Nat) : Interval :=
  ⟨ticks, stack.length + slots, marks, none⟩

open Classical in
/-- Counts go to accounting and do not appear in the next state. -/
noncomputable def readMoment (memory : Memory limits) (facts : Observation limits)
    (selected : Consequence limits) (interval : Interval) : Interval :=
  { interval with recognition := some (Overlap.profile memory.associations facts selected) }

/-- Time and marks accumulate. Live load is the largest simultaneous slot charge.
The overlap law prices read interference. -/
def charge (prices : Weights) (law : Overlap.Law) (trace : Trace) : Effort :=
  ⟨(trace.map fun interval => prices.tick * interval.ticks +
      (interval.recognition.map law.price).getD 0).sum,
    trace.foldr (fun interval peak => max (prices.slot * interval.slots) peak) 0,
    (trace.map Interval.marks).sum⟩

/-- The observed sample determines a local arm. An omitted sample invokes the fixed decline. -/
def branchResponse (field : Field limits) (cases : Cases field)
    (arms : {sample // sample ∈ cases.samples} → Term limits) (board : Board limits) : Consequence limits :=
  if found : field.observe board ∈ cases.samples then
    enter (arms ⟨field.observe board, found⟩)
  else .reply false

/-- Sample the occupied instruction's one site and take its local response. -/
def occupiedResponse (offset : Offset limits) (rest : Term limits) (board : Board limits) :
    Consequence limits :=
  occupiedCase rest (sample board offset)

/-- The paid observation is a learned case exactly when it contains a glyph. -/
theorem occupied_observation_learned_iff (offset : Offset limits) (rest : Term limits)
    (board : Board limits) :
    (((sensorField (.occupied offset)).observe board).facts, occupiedResponse offset rest board) ∈
      casesAt (.occupied offset rest) ↔ sees board (.occupied offset) = true := by
  cases observed : sample board offset <;>
    simp [sensorField, sensorOffset, Field.observe, Sample.facts, casesAt, occupiedResponse,
      occupiedCase, sees, observed, List.mem_finRange]

/-- A mastered occupancy instruction can be recalled on its verified passing observation. -/
theorem Memory.openCases_occupied {memory : Memory limits} {offset : Offset limits}
    {rest : Term limits} {board : Board limits}
    (mastered : .occupied offset rest ∈ memory.procedures)
    (passes : sees board (.occupied offset) = true) :
    memory.OpenCases (sensorField (.occupied offset)) board (occupiedResponse offset rest board) := by
  refine ⟨_, mastered, _, (occupied_observation_learned_iff offset rest board).mpr passes, ?_⟩
  intro fact seen
  exact seen

/-- Use the same guard decision as Ink's original sweep. -/
def sweepResponse (sensor : Sensor limits) (body rest : Term limits) (board : Board limits) :
    Consequence limits :=
  sweepCase sensor body rest (sample board (sensorOffset sensor))

/-- The operands of a lookup are sampled at their actual sites. Its target is no cue. -/
def operandFacts (table : Table limits) (board : Board limits) : Observation limits :=
  table.inputs.map fun offset => (offset, sample board offset)

/-- A complete unanimous lookup resolves a deposit. Missing or contradictory support is stuck. -/
def lookupResponse (table : Table limits) (rest : Term limits) (board : Board limits) : Consequence limits :=
  match (table.inputs.mapM (sample board)).bind (answer table) with
  | some glyph => .deposit table.target glyph rest
  | none => .stuck

/-- The target check supplies no association. No glyph replaces existing ink. -/
def depositAt (target : Offset limits) (glyph : Glyph limits) (board : Board limits) :
    Option (Board limits) := do
  guard (sample board target).isNone
  let destination := Ink.shift board.pos target.val
  return { board with ink := fun site => if site = destination then some glyph else board.ink site }

/-- A resolved lookup with its mandatory freshness check has the original Ink board effect. -/
theorem fill_eq_resolved_deposit (table : Table limits) (board : Board limits) :
    fill table board =
      ((table.inputs.mapM (sample board)).bind (answer table)).bind
        (fun glyph => depositAt table.target glyph board) := by
  cases fresh : (sample board table.target).isNone <;>
    cases operands : table.inputs.mapM (sample board) with
    | none => simp [fill, fresh, operands, guard, bind, Option.bind, pure] <;> rfl
    | some values =>
      cases result : answer table values <;>
        simp [fill, depositAt, fresh, operands, guard, bind, Option.bind, pure, answer] at result ⊢ <;>
        simp [result] <;> rfl

/-- A successful write takes a target sample and a mark. An occupied target stops after its check. -/
def finishDeposit (board : Board limits) (stack : List (Frame limits))
    (target : Offset limits) (glyph : Glyph limits) (rest : Term limits)
    (readTicks readSlots : Nat) : Interval × State limits :=
  match depositAt target glyph board with
  | some updated => (physical stack (readTicks + 2) (readSlots + 1) 1, ⟨updated, enter rest, stack⟩)
  | none => (physical stack (readTicks + 1) (readSlots + 1) 0, ⟨board, .stuck, stack⟩)

/-- Recognizing a recalled deposit uses the paid sample, followed by only the target check and write. -/
noncomputable def recallResult (memory : Memory limits) (field : Field limits) (board : Board limits)
    (stack : List (Frame limits)) (selected : Consequence limits) : Interval × State limits :=
  let (interval, next) := match selected with
    | .deposit target glyph rest => finishDeposit board stack target glyph rest field.sites.length field.sites.length
    | _ => (physical stack (field.sites.length + 1) field.sites.length 0, State.take board stack selected)
  (readMoment memory (field.observe board).facts selected interval, next)

/-- A lookup pays for reading operands once and for the target check if it resolves a glyph. -/
noncomputable def lookupResult (memory : Memory limits) (table : Table limits) (rest : Term limits)
    (board : Board limits) (stack : List (Frame limits)) : Interval × State limits :=
  let selected := lookupResponse table rest board
  let (interval, next) := match selected with
    | .deposit target glyph tail => finishDeposit board stack target glyph tail table.inputs.length table.inputs.length
    | _ => (physical stack table.inputs.length table.inputs.length 0, State.take board stack selected)
  (if table.inputs.isEmpty then interval else readMoment memory (operandFacts table board) selected interval, next)

/-- A single paid transition. Recall choices are neither filtered by the board effect nor by future success. -/
inductive Step (memory : Memory limits) : State limits → Interval → State limits → Prop where
  | move (board stack step rest) : Step memory ⟨board, .enter (.move step rest), stack⟩
      (physical stack (walk (limits := limits)).ticks 0 0)
      ⟨{ board with pos := shift board.pos step.val }, enter rest, stack⟩
  | decline (board stack) : Step memory ⟨board, .enter .decline, stack⟩
      (physical stack 1 0 0) ⟨board, .reply false, stack⟩
  | lookup (board stack table rest) : Step memory ⟨board, .enter (.inferAt table rest), stack⟩
      (lookupResult memory table rest board stack).1 (lookupResult memory table rest board stack).2
  | deposit (board stack target glyph rest) : Step memory ⟨board, .deposit target glyph rest, stack⟩
      (finishDeposit board stack target glyph rest 0 0).1 (finishDeposit board stack target glyph rest 0 0).2
  | occupied (board stack offset rest) : Step memory ⟨board, .enter (.occupied offset rest), stack⟩
      (readMoment memory ((sensorField (.occupied offset)).observe board).facts (occupiedResponse offset rest board)
        (physical stack 2 1 0))
      (State.take board stack (occupiedResponse offset rest board))
  | branch (board stack field cases arms) : Step memory ⟨board, .enter (.branch field cases arms), stack⟩
      (readMoment memory (field.observe board).facts (branchResponse field cases arms board)
        (physical stack (field.sites.length + 1) field.sites.length 0))
      (State.take board stack (branchResponse field cases arms board))
  | sweep (board stack sensor body rest) : Step memory ⟨board, .enter (.sweep sensor body rest), stack⟩
      (readMoment memory ((sensorField sensor).observe board).facts (sweepResponse sensor body rest board)
        (physical stack 2 1 0))
      (State.take board stack (sweepResponse sensor body rest board))
  | call (board stack target onSuccess onDecline) (learned : target ∈ memory.procedures) :
      Step memory ⟨board, .enter (.call target onSuccess onDecline), stack⟩ (physical stack 1 1 0)
        ⟨board, enter target, .call onSuccess onDecline :: stack⟩
  | resumeCall (board stack onSuccess onDecline accepted) :
      Step memory ⟨board, .reply accepted, .call onSuccess onDecline :: stack⟩
        (physical (.call onSuccess onDecline :: stack) 1 0 0)
        ⟨board, enter (if accepted then onSuccess else onDecline), stack⟩
  | resumeSweep (board stack sensor body rest accepted) :
      Step memory ⟨board, .reply accepted, .sweep sensor body rest :: stack⟩
        (physical (.sweep sensor body rest :: stack) 1 0 0)
        ⟨board, if accepted then .enter (.sweep sensor body rest) else .reply false, stack⟩
  | recall (board stack field selected) (available : memory.OpenCases field board selected) :
      Step memory ⟨board, .enter (.recall field), stack⟩
        (recallResult memory field board stack selected).1 (recallResult memory field board stack selected).2
  | recallMiss (board stack field) (missing : ∀ selected, ¬ memory.OpenCases field board selected) :
      Step memory ⟨board, .enter (.recall field), stack⟩
        (recallResult memory field board stack .stuck).1 (recallResult memory field board stack .stuck).2

/-- A finite run retains its successive intervals. -/
inductive Run (memory : Memory limits) : State limits → Trace → State limits → Prop where
  | refl (state) : Run memory state [] state
  | step {state next output interval tail} (head : Step memory state interval next)
      (remaining : Run memory next tail output) : Run memory state (interval :: tail) output

/-- A completed execution of an individual term can reply successfully or decline. -/
def Runs (memory : Memory limits) (term : Term limits) (input output : Board limits) (accepted : Bool) : Prop :=
  ∃ trace, Run memory (State.start term input) trace (State.returned output accepted)

/-- A submission uses the one mastered standing entry and makes a successful reply. -/
def Submitted (memory : Memory limits) (input : Board limits) (trace : Trace) (output : Board limits) : Prop :=
  ∃ entry ∈ memory.procedures, memory.entry = some entry ∧
    Run memory (State.start entry input) trace (State.returned output true)

/-- All next steps must finish, and a non-submitting state must have at least one next step.
This inductive condition rules out unbounded execution on any possible path. -/
inductive Finishes (memory : Memory limits) : State limits → Prop where
  | submit (board) : Finishes memory (State.returned board true)
  | advance {state} (enabled : ∃ interval next, Step memory state interval next)
      (all : ∀ {interval next}, Step memory state interval next → Finishes memory next) : Finishes memory state

variable {memory : Memory limits} {state next : State limits} {interval : Interval}

/-- A completed top-level reply has no next instruction. -/
theorem Step.not_returned {board : Board limits} {accepted : Bool} :
    ¬ Step memory (State.returned board accepted) interval next := by
  intro stepped
  cases stepped

/-- A stuck state cannot be treated as a successful end. -/
theorem Finishes.not_stuck (board : Board limits) (stack : List (Frame limits)) :
    ¬ Finishes memory ⟨board, .stuck, stack⟩ := by
  intro finished
  cases finished with
  | advance enabled _ =>
    obtain ⟨_, _, head⟩ := enabled
    cases head

/-- Universal finishing follows every valid choice. -/
theorem Finishes.after_step (finished : Finishes memory state)
    (stepped : Step memory state interval next) : Finishes memory next := by
  cases finished with
  | submit board => exact (Step.not_returned stepped).elim
  | advance _ all => exact all stepped

/-- A fully matching recall of a write whose target is occupied defeats universal success. -/
theorem Finishes.not_blocked_recall {board : Board limits} {stack : List (Frame limits)} {field : Field limits}
    {target : Offset limits} {glyph : Glyph limits} {rest : Term limits}
    (available : memory.OpenCases field board (.deposit target glyph rest))
    (blocked : depositAt target glyph board = none) :
    ¬ Finishes memory ⟨board, .enter (.recall field), stack⟩ := by
  intro finished
  have failed := finished.after_step (Step.recall board stack field _ available)
  have output : (recallResult memory field board stack (.deposit target glyph rest)).2 = ⟨board, .stuck, stack⟩ := by
    simp [recallResult, finishDeposit, blocked]
  exact Finishes.not_stuck board stack (output ▸ failed)

/-- Every reachable state under a guarantee still has the same universal property. -/
theorem Finishes.after_run (finished : Finishes memory state) {trace : Trace}
    (ran : Run memory state trace next) : Finishes memory next := by
  induction ran with
  | refl => exact finished
  | step head _ tail => exact tail (finished.after_step head)

/-- Every finite maximal path reaches a successful submission. -/
theorem Finishes.maximal_submits (finished : Finishes memory state) {trace : Trace}
    (ran : Run memory state trace next) (maximal : ∀ interval output, ¬ Step memory next interval output) :
    ∃ board, next = State.returned board true := by
  cases finished.after_run ran with
  | submit board => exact ⟨board, rfl⟩
  | advance enabled _ =>
    obtain ⟨interval, output, stepped⟩ := enabled
    exact (maximal interval output stepped).elim

/-- Universal finishing contains an actual submission, even when no particular choice is prescribed. -/
theorem Finishes.some_submission (finished : Finishes memory state) :
    ∃ trace board, Run memory state trace (State.returned board true) := by
  induction finished with
  | submit board => exact ⟨[], board, .refl _⟩
  | advance enabled _ terminal =>
    obtain ⟨interval, next, head⟩ := enabled
    obtain ⟨trace, board, tail⟩ := terminal head
    exact ⟨interval :: trace, board, .step head tail⟩

/-- An infinite sequence of valid transitions is incompatible with universal finishing. -/
theorem Finishes.no_infinite (finished : Finishes memory state) :
    ¬ ∃ path : Nat → State limits, path 0 = state ∧
      ∀ index, ∃ interval, Step memory (path index) interval (path (index + 1)) := by
  induction finished with
  | submit board =>
    rintro ⟨path, start, infinite⟩
    obtain ⟨interval, head⟩ := infinite 0
    exact Step.not_returned (start ▸ head)
  | advance _ _ terminates =>
    rintro ⟨path, start, infinite⟩
    obtain ⟨interval, head⟩ := infinite 0
    exact terminates (start ▸ head) ⟨fun index => path (index + 1), rfl, fun index => infinite (index + 1)⟩

/-- A permitted self-loop suffices to defeat the guarantee, regardless of other choices. -/
theorem Finishes.not_loop (loops : Step memory state interval state) : ¬ Finishes memory state := by
  intro finished
  exact finished.no_infinite ⟨fun _ => state, rfl, fun _ => ⟨interval, loops⟩⟩

/-- All executions submit, and each complete board and actual charge must satisfy the check. -/
def Guarantees (prices : Weights) (law : Overlap.Law) (memory : Memory limits) (input : Board limits)
    (passed : Board limits → Effort → Prop) : Prop :=
  (∃ entry ∈ memory.procedures, memory.entry = some entry ∧ Finishes memory (State.start entry input)) ∧
  ∀ trace output, Submitted memory input trace output → passed output (charge prices law trace)

end Ink.Control
