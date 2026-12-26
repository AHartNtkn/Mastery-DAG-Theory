import InkDominance

/-!
Removing a repeated occupancy check from a mastered eastward scan.
The comparison begins at full mastery. The scan task permits occupied strips of any
finite length, and the local replacement preserves behavior on every terminating board.
-/

set_option autoImplicit false

namespace ShorterScan

open Ink SkillModel

/-- One glyph and an occupancy test at the cursor. -/
def limits : Limits := ⟨1, 0, 1, 1⟩
abbrev Program := Code limits
abbrev Display := Board limits

private def east : UnitStep := ⟨(1, 0), by decide⟩
private def occupied : Sensor limits := .occupied ⟨(0, 0), by decide⟩
private def advance (board : Display) : Display :=
  {board with pos := shift board.pos east.val}

private def body (recheck : Bool) : Program :=
  if recheck then .require occupied (.move east .stop) else .move east .stop

/-- Scan east to the first blank. The baseline retests occupancy before each move. -/
def scan (recheck : Bool) : Program := .sweep occupied (body recheck) .stop

private def bodyTrace (recheck : Bool) : Trace Program :=
  if recheck then [probe occupied, walk] else [walk]

private def trace (recheck : Bool) : Nat → Trace Program
  | 0 => [test occupied (body recheck)]
  | count + 1 => test occupied (body recheck) ::
    (inside occupied (body recheck) (bodyTrace recheck) ++
      resumeAt occupied (body recheck) :: trace recheck count)

private theorem body_run (recheck : Bool) (board : Display) (fuel : Nat)
    (filled : sees board occupied = true) :
    eval (fuel + 3) (body recheck) board =
      some ((advance board, true), bodyTrace recheck) := by
  cases recheck <;> simp [body, eval, filled, advance, bodyTrace]

/-- A finite initial occupied stretch, ending at the displayed blank. -/
private inductive Ends : Display → Nat → Display → Prop
  | blank {board} : sees board occupied = false → Ends board 0 board
  | occupied {board count output} : sees board occupied = true →
      Ends (advance board) count output → Ends board (count + 1) output

private theorem scans (recheck : Bool) {input count output} (ends : Ends input count output) :
    eval (count + 3) (scan recheck) input = some ((output, true), trace recheck count) := by
  induction ends with
  | blank blank => simp [scan, eval, blank, trace]
  | @occupied board count output filled rest ih =>
    unfold scan at ih ⊢
    rw [show count + 1 + 3 = count + 3 + 1 by omega]
    rw [eval, ite_eq_left filled, body_run _ _ _ filled]
    simp only [bind, Option.bind, ↓reduceIte, ih, pure, trace]

private theorem baseline_inversion (fuel : Nat) {input result events}
    (ran : eval fuel (scan true) input = some (result, events)) :
    ∃ count, result.2 = true ∧ Ends input count result.1 ∧ events = trace true count := by
  induction fuel generalizing input result events with
  | zero => cases ran
  | succ fuel earlier =>
    by_cases filled : sees input occupied = true
    · have enough : 3 ≤ fuel := by
        rcases fuel with _ | _ | _ | fuel
        all_goals first | omega | simp [scan, eval, body, filled] at ran
      have moved := eval_stable enough (body_run true input 0 filled)
      unfold scan at ran earlier
      rw [eval, ite_eq_left filled, moved] at ran
      simp only [bind, Option.bind, pure, ↓reduceIte] at ran
      cases next : eval fuel (.sweep occupied (body true) .stop) (advance input) with
      | none => simp [next] at ran
      | some answer =>
        obtain ⟨returned, tail⟩ := answer
        obtain ⟨count, commit, ends, rfl⟩ := earlier next
        simp only [next, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨count + 1, commit, .occupied filled ends, rfl⟩
    · have blank : sees input occupied = false := Bool.eq_false_iff.mpr filled
      cases fuel with
      | zero => simp [scan, eval, blank] at ran
      | succ fuel =>
        simp [scan, eval, blank] at ran
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ran
        exact ⟨0, rfl, .blank blank, rfl⟩

/-- Unit prices in all coordinates. -/
def weights : Weights := ⟨1, 1, 1, 1, 1, by decide⟩

/-- The only mastered lesson is the scan. -/
def dag (recheck : Bool) : MasteryDAG Program where
  vertices := [scan recheck]
  nodup := by simp
  before _ _ := False
  ends := by simp
  irrefl := by simp
  trans := by simp

private def ticks (events : Trace Program) := (events.map Moment.ticks).sum
private def slots (events : Trace Program) := events.foldr (fun event peak => max event.shared peak) 0

private theorem trace_cost (recheck : Bool) (count : Nat) :
    ticks (trace recheck count) = (if recheck then 6 else 4) * count + 2 ∧
    slots (trace recheck count) = (if recheck ∧ 0 < count then 2 else 1) ∧
    ((trace recheck count).map Moment.marks).sum = 0 := by
  induction count with
  | zero => cases recheck <;> decide
  | succ count ih =>
    cases recheck <;>
      simp [ticks, slots, trace, inside, suspend, test, probe, walk, resumeAt, bodyTrace]
        at ih ⊢ <;> (try split at ih) <;> omega

/-- The shorter scan replaces the baseline on every board where the baseline terminates. -/
def replacement : Replacement weights (dag true) (dag false) where
  entry _ := scan false
  member := by simp [dag]
  run := by
    intro program member input result events ran
    have same : program = scan true := by simpa [dag] using member
    subst program
    obtain ⟨fuel, ran⟩ := ran
    obtain ⟨count, commit, ends, rfl⟩ := baseline_inversion fuel ran
    refine ⟨trace false count, ⟨count + 3, ?_⟩, ?_⟩
    · obtain ⟨output, flag⟩ := result
      change flag = true at commit
      subst flag
      exact scans false ends
    obtain ⟨newTicks, newSlots, newMarks⟩ := trace_cost false count
    obtain ⟨oldTicks, oldSlots, oldMarks⟩ := trace_cost true count
    simp only [openCharge, dag, List.length_cons, List.length_nil, Nat.sub_self,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero, weights, Nat.one_mul]
    change 0 ≤ 0 ∧ 0 ≤ 0 ∧ ticks (trace false count) ≤ ticks (trace true count) ∧
      slots (trace false count) ≤ slots (trace true count) ∧
      ((trace false count).map Moment.marks).sum ≤ ((trace true count).map Moment.marks).sum
    simp [newTicks, oldTicks, newSlots, oldSlots, newMarks, oldMarks]
    split <;> omega

private def strip (length column : Nat) : Display where
  ink site := if 0 ≤ site.1 ∧ site.1 < (length : Int) ∧ site.2 = 0 then some ⟨0, by decide⟩ else none
  pos := (column, 0)

private theorem strip_occupied (length column : Nat) :
    sees (strip length column) occupied = true ↔ column < length := by
  simp [sees, sample, shift, strip, occupied]

private theorem advance_strip (length column : Nat) :
    advance (strip length column) = strip length (column + 1) := by
  simp [advance, strip, shift, east]

private theorem strip_ends (length column count : Nat) (remaining : length = column + count) :
    Ends (strip length column) count (strip length length) := by
  induction count generalizing column with
  | zero =>
    have equal : length = column := by omega
    subst column
    exact .blank (Bool.eq_false_iff.mpr fun filled => Nat.lt_irrefl _ ((strip_occupied _ _).mp filled))
  | succ count earlier =>
    apply Ends.occupied ((strip_occupied _ _).mpr (by omega))
    rw [advance_strip]
    exact earlier _ (by omega)

private theorem strip_fire (recheck : Bool) (length : Nat) :
    fire (machine limits) (scan recheck) (strip length 0) =
      some ((strip length length, true), trace recheck length) :=
  (fire_iff _ (lawful limits) _ _ _ _).mpr
    ⟨length + 3, scans recheck (strip_ends length 0 length (by simp))⟩

open Comparison Contracts

/-- Find the first unoccupied site on a strip of arbitrary finite length. -/
def task (_ : Unit) : Task Nat Site :=
  ⟨⟨0⟩, fun length answer => answer = ((length : Int), 0), fun _ => ⟨_, rfl⟩⟩

/-- Display the occupied strip and read the final cursor. -/
def ports (tag : Unit) : Port (task tag) Display Display := ⟨fun length => strip length 0, Board.pos⟩

/-- The single-lesson course assessed at full mastery. -/
noncomputable def candidate (recheck : Bool) := assessmentCandidate weights (dag recheck) ports
private noncomputable abbrev ops (recheck : Bool) := compile (candidate recheck)

private theorem checked_call (recheck : Bool) {state : MasteryState Program}
    {method : Method Program} {length : Nat} {charge : SkillCost} :
    (ops recheck).call state () method length = some charge ↔
      Licensed (openCurriculum (dag recheck)) () true state method ∧ ∃ output events visits,
      play (machine limits) method (strip length 0) = some (output, events, visits) ∧
      output.pos = ((length : Int), 0) ∧
      charge = assessCost (machine limits) weights (openCurriculum (dag recheck)) () state events visits :=
  exact_toPortCandidate_call (machine limits) weights (openCurriculum (dag recheck))
    (fun _ => ()) (fun _ => true) ports (fun _ => full (dag recheck))

private theorem shorter_call (length : Nat) :
    (ops false).call (full (dag false)) () [[scan false]] length =
      some ⟨0, 0, 4 * length + 2, 1, 0⟩ := by
  have available : Licensed (openCurriculum (dag false)) () true (full (dag false)) [[scan false]] :=
    ⟨full_is_ideal _, fun _ => rfl, by simp [Available, openCurriculum, full, dag]⟩
  have played : play (machine limits) [[scan false]] (strip length 0) =
      some (strip length length, trace false length, [scan false]) := by
    simp [play, attempt, strip_fire]
  refine (checked_call false).mpr ⟨available, _, _, _, played, rfl, ?_⟩
  have live := execution_live_eq_slots weights available played
  simp only [assessCost, weights, Nat.one_mul] at live
  change (measure _ weights _ (trace false length)).live = slots (trace false length) at live
  have count : rivalCount (openCurriculum (dag false)) () (full (dag false)) = 1 := by
    simp [rivalCount, rivals, openCurriculum, dag, full]
  obtain ⟨time, load, marks⟩ := trace_cost false length
  change (List.map Moment.ticks (trace false length)).sum = _ at time
  rw [assessCost, live]
  simp [count, weights, time, load, marks]

private theorem baseline_time {state : MasteryState Program} {method : Method Program} {charge : SkillCost}
    (called : (ops true).call state () method 1 = some charge) : 8 ≤ charge.time := by
  obtain ⟨licensed, output, events, visits, played, correct, rfl⟩ := (checked_call true).mp called
  cases method with
  | nil => exact (licensed.2.2.1 rfl).elim
  | cons queue rest =>
    obtain ⟨nonempty, options⟩ := licensed.2.2.2 queue List.mem_cons_self
    cases queue with
    | nil => exact (nonempty rfl).elim
    | cons first tail =>
      have equal : first = scan true := by
        simpa [openCurriculum, dag] using (options first List.mem_cons_self).2
      subst first
      rw [play] at played
      simp only [attempt, strip_fire, bind, Option.bind, pure, ↓reduceIte] at played
      obtain ⟨⟨finish, later, remaining⟩, _, same⟩ := Option.bind_eq_some_iff.mp played
      cases same
      have time := (trace_cost true 1).1
      change (List.map Moment.ticks (trace true 1)).sum = 8 at time
      simp [assessCost, weights, time]
      omega

private def exam : Demand Unit Unit := Demand.terminal ()

private def deadline : Limit SkillCost (fun _ => Nat) exam :=
  fun _ log charge => log = [⟨(), 1⟩] → charge.time ≤ 6

private theorem admitted : Admitted SkillCost.orderedCost (fun _ : Unit => True) exam deadline :=
  ⟨⟨(), trivial⟩, fun _ _ {_ _} below within equal => Nat.le_trans below.2.2.1 (within equal)⟩

private theorem shorter_pass :
    Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops false)
      (fun _ => True) exam deadline none := by
  rintro ⟨⟩ _
  refine ⟨([], fun _ _ => [[scan false]], fun _ _ _ impossible => impossible.elim), ?_⟩
  intro entry _
  refine ⟨?_, by simp⟩
  refine ⟨full (dag false), SkillCost.zero, rfl, ?_⟩
  rintro ⟨⟩ _ length
  refine ⟨_, shorter_call length, ⟨?_, by simp⟩, fun _ impossible => impossible.elim⟩
  intro equal
  have one : length = 1 := congrArg
    (fun item : Sigma (fun _ : Unit => Nat) => item.2) (List.cons.inj equal).1
  subst length
  decide

private theorem baseline_fails :
    ¬ Pass SkillCost.orderedCost SkillCost.peakBound (view := id) (ops true)
      (fun _ => True) exam deadline none := by
  intro passes
  obtain ⟨plan, works⟩ := passes () ⟨(), trivial, rfl⟩
  obtain ⟨state, paid, _, calls⟩ := (works ⟨(), trivial⟩ rfl).1
  obtain ⟨charge, called, accepted, _⟩ := calls () rfl 1
  have slow := baseline_time called
  have within : paid.time + charge.time ≤ 6 := accepted.1 rfl
  omega

/-- At full mastery, removing the second check is a strict improvement for the strip task. -/
theorem strictly_better :
    PortStrictDominates SkillCost.orderedCost SkillCost.peakBound (view := id)
      (candidate false) (candidate true)
      (Continuation := Unit) (fun cohort demand limit _ =>
        Admitted SkillCost.orderedCost cohort demand limit) :=
  ⟨replacement.portDominates ports (fun _ _ _ _ admittedTest => admittedTest.2),
    ⟨⟨fun _ => True, exam, deadline, none⟩, ⟨admitted, shorter_pass⟩,
      fun passed => baseline_fails passed.2⟩⟩

end ShorterScan
